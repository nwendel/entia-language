//! The stores of a command (SPEC.md §7.28): `FileDb`, kept
//! in `db.json` in the program's folder under an exclusive lock, and
//! `MemoryDb`, kept in memory; and the cursor through which the module
//! reads what a store gives.

use crate::json::Json;
use entia_check::dates::{is_date, is_decimal, is_instant, one_way};
use entia_check::run::to_int;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The aggregates of one type in a store (SPEC.md §7.28.6, §7.33.5).
#[derive(Clone)]
enum Kept {
    /// The aggregates as they are, each with its identity among its
    /// fields, in the order of their identities once the program has put
    /// one.
    Listed(Vec<Json>),
    /// A type the file has as an object: read as no aggregates when the
    /// object is empty, and otherwise not a store's (§7.36); kept as it
    /// is while the program does not use the type.
    Object(Vec<(String, Json)>),
}

/// The aggregates of one store: per type, in the order the types first got
/// an aggregate.
#[derive(Default, Clone)]
pub struct Data {
    types: Vec<(String, Kept)>,
    /// Per identity field (`Order/number`), the highest number it had
    /// among the aggregates a deletion took out, when that is above every
    /// one kept: so no number is given again (SPEC.md §7.34.5).
    given: Vec<(String, i64)>,
}

/// Why a type the file has as an object with aggregates in it is not used.
fn object(ty: &str) -> String {
    format!(
        "`{ty}` is an object in the file; a type is kept as a list of its aggregates, each \
         with its identity"
    )
}

/// The aggregates in the order of their identities, the member `field`
/// (SPEC.md §7.33.4).
fn sort(items: &mut [Json], field: &str) {
    let key = |item: &Json| item.get(field).cloned().unwrap_or(Json::Null);
    items.sort_by(|a, b| key(a).order(&key(b)));
}

/// Whether an aggregate whose identity is `have` is the one with the identity
/// `key`, which the module wrote: members that it does not know are ignored
/// (SPEC.md §7.28.6).
fn is(key: &Json, have: Option<&Json>) -> bool {
    match (key, have) {
        (Json::Object(members), Some(have @ Json::Object(_))) => {
            (members.iter()).all(|(name, value)| have.get(name) == Some(value))
        }
        (key, have) => have == Some(key),
    }
}

/// The first of some aggregates, in their order, whose identity `field` one after
/// it has too (SPEC.md §7.33.5). A member of an identity that only one of the two
/// has is none that the program knows, or the aggregate cannot be read.
fn twice<'j>(items: &'j [Json], field: &str) -> Option<&'j Json> {
    let null = &Json::Null;
    let keys: Vec<&Json> = (items.iter())
        .map(|item| item.get(field).unwrap_or(null))
        .collect();
    let alike = |a: &Json, b: &Json| match (a, b) {
        (Json::Object(members), Json::Object(_)) => {
            (members.iter()).all(|(name, value)| b.get(name).is_none_or(|other| other == value))
        }
        (a, b) => a == b,
    };
    let after = |(k, a): (usize, &&'j Json)| {
        let mut rest = keys[k + 1..].iter();
        match a {
            Json::Object(_) => rest.any(|b| alike(a, b)),
            // Those that are the same are side by side.
            _ => rest.next().is_some_and(|b| alike(a, b)),
        }
    };
    let at = keys.iter().enumerate().position(after)?;
    Some(keys[at])
}

/// Why a store gives none of some that have the identity `key`.
fn is_twice(ty: &str, key: &Json) -> String {
    format!("{ty}/{key} is there more than once")
}

impl Data {
    /// The aggregates of a type.
    fn listed(&self, ty: &str) -> Result<&[Json], String> {
        match self.types.iter().find(|(name, _)| name == ty) {
            None => Ok(&[]),
            Some((_, Kept::Listed(items))) => Ok(items),
            Some((_, Kept::Object(members))) if members.is_empty() => Ok(&[]),
            Some((_, Kept::Object(_))) => Err(object(ty)),
        }
    }

    /// The highest number the identity `field` has among the aggregates
    /// of the type, and 0 at least.
    fn highest_kept(&self, ty: &str, field: &str) -> Result<i64, String> {
        Ok(self
            .listed(ty)?
            .iter()
            .filter_map(|item| item.get(field)?.int())
            .max()
            .unwrap_or(0)
            .max(0))
    }

    /// The highest number a deletion took out of the identity `field`.
    fn highest_given(&self, ty: &str, field: &str) -> i64 {
        let name = format!("{ty}/{field}");
        self.given
            .iter()
            .find(|(n, _)| *n == name)
            .map_or(0, |(_, n)| *n)
    }

    /// One more than the highest number the identity `field` has had in
    /// the store, kept or taken out by a deletion, and 1 at least.
    fn next_identity(&self, ty: &str, field: &str) -> Result<i64, String> {
        let highest = self.highest_kept(ty, field)?;
        highest
            .max(self.highest_given(ty, field))
            .checked_add(1)
            .ok_or_else(|| format!("`{ty}` has no number left for a new `{field}`"))
    }

    /// Keeps an aggregate whose identity is its member `field`: in place
    /// of the one with that identity, or as a new one.
    fn put_listed(&mut self, ty: &str, field: &str, value: Json) -> Result<(), String> {
        let index = match self.types.iter().position(|(name, _)| name == ty) {
            Some(index) => index,
            None => {
                self.types.push((ty.to_string(), Kept::Listed(Vec::new())));
                self.types.len() - 1
            }
        };
        let kept = &mut self.types[index].1;
        if matches!(kept, Kept::Object(members) if members.is_empty()) {
            *kept = Kept::Listed(Vec::new());
        }
        let Kept::Listed(items) = kept else {
            return Err(object(ty));
        };
        let key = value.get(field).cloned().unwrap_or(Json::Null);
        match items.iter().position(|item| is(&key, item.get(field))) {
            Some(at) => items[at] = value,
            None => items.push(value),
        }
        sort(items, field);
        Ok(())
    }

    /// Takes the aggregate of the type whose member `field` is `key` out;
    /// whether there was one.
    fn take_listed(&mut self, ty: &str, field: &str, key: &Json) -> Result<bool, String> {
        let Some((_, kept)) = self.types.iter_mut().find(|(name, _)| name == ty) else {
            return Ok(false);
        };
        let highest = match kept {
            Kept::Listed(items) => {
                let before = items.len();
                let highest = items.iter().filter_map(|item| item.get(field)?.int()).max();
                items.retain(|item| !is(key, item.get(field)));
                if items.len() == before {
                    return Ok(false);
                }
                highest
            }
            Kept::Object(members) if members.is_empty() => return Ok(false),
            Kept::Object(_) => return Err(object(ty)),
        };
        // A number taken out stays given: the store remembers the highest
        // one it had, so it never gives it again (SPEC.md §7.34.5).
        if let Some(highest) = highest {
            let remembered = self.highest_given(ty, field).max(highest);
            if remembered > self.highest_kept(ty, field)? {
                let name = format!("{ty}/{field}");
                match self.given.iter_mut().find(|(n, _)| *n == name) {
                    Some((_, n)) => *n = remembered,
                    None => self.given.push((name, remembered)),
                }
            }
        }
        Ok(true)
    }

    /// The store as the file has it (SPEC.md §7.28.6, §7.33.5).
    fn to_json(&self) -> Json {
        let types = self.types.iter().map(|(ty, kept)| {
            let value = match kept {
                Kept::Listed(items) => Json::List(items.clone()),
                Kept::Object(members) => Json::Object(members.clone()),
            };
            (ty.clone(), value)
        });
        let given = self.given.iter().map(|(n, k)| (n.clone(), Json::Int(*k)));
        Json::Object(types.chain(given).collect())
    }

    /// Reads the file's JSON, or says why it is not a store.
    fn from_json(json: Json) -> Result<Data, String> {
        let Json::Object(types) = json else {
            return Err("the file is not a JSON object".to_string());
        };
        let mut data = Data::default();
        for (ty, aggregates) in types {
            // `"Order/number": 5`: the highest number given (§7.34.5).
            if ty.contains('/') {
                let (Some(highest), [_, _]) = (
                    aggregates.int(),
                    ty.split('/').collect::<Vec<_>>().as_slice(),
                ) else {
                    return Err(format!("`{ty}` is not the highest number given"));
                };
                data.given.push((ty, highest));
                continue;
            }
            let kept = match aggregates {
                Json::List(items) => {
                    if let Some(at) = items
                        .iter()
                        .position(|item| !matches!(item, Json::Object(_)))
                    {
                        return Err(format!("`{ty}[{at}]` is not an object"));
                    }
                    Kept::Listed(items)
                }
                Json::Object(members) => Kept::Object(members),
                _ => return Err(format!("`{ty}` is not a list of aggregates")),
            };
            data.types.push((ty, kept));
        }
        Ok(data)
    }
}

/// What the module names when it asks a store for aggregates (SPEC.md
/// §7.28.7, §7.33.6): `Order/number` for the aggregates of a type whose
/// identity is `number`, `Order/number/"A-1"` for one of them, the
/// identity written as JSON, and `Order/number/{...}` for one to keep.
struct Asked<'t> {
    ty: &'t str,
    /// The identity field.
    field: &'t str,
    /// The identity as JSON, when one aggregate is asked for, or the
    /// aggregate to keep.
    rest: Option<&'t str>,
}

fn asked(text: &str) -> Result<Asked<'_>, Trap> {
    let Some((ty, rest)) = text.split_once('/') else {
        return Err(Trap::msg(format!("`{text}` does not name an identity")));
    };
    Ok(match rest.split_once('/') {
        Some((field, rest)) => Asked {
            ty,
            field,
            rest: Some(rest),
        },
        None => Asked {
            ty,
            field: rest,
            rest: None,
        },
    })
}

/// A store as a run sees it: what was there when it started, and what the
/// run made of it, kept only when the run ends without failing (SPEC.md
/// §7.28.4).
#[derive(Default, Clone)]
pub struct Db {
    /// Shared with the marks of `try`: a change after one makes a copy.
    working: Arc<Data>,
    changed: bool,
    /// The aggregates that the run changed and has not saved, as they are now,
    /// each with its type and identity: what `get` and `all` give in the place
    /// of those in `working` (SPEC.md §7.28.2).
    now: Arc<Vec<(String, Json, Json)>>,
}

impl Db {
    /// The aggregate `item` of the type `ty` with the identity `key`, as the
    /// run has it.
    fn as_now(&self, ty: &str, key: &Json, item: &Json) -> Json {
        let changed = (self.now.iter()).find(|(t, k, _)| t == ty && is(k, Some(key)));
        changed.map_or(item, |(_, _, now)| now).clone()
    }

    /// What the store has with this identity is what the run made of it, or
    /// is gone.
    fn settled(&mut self, ty: &str, key: &Json) {
        if self.now.iter().any(|(t, k, _)| t == ty && k == key) {
            Arc::make_mut(&mut self.now).retain(|(t, k, _)| t != ty || k != key);
        }
    }
}

/// The `FileDb` of a run: the lock is held from the first use to the end
/// of the run (SPEC.md §7.28.5).
struct FileDb {
    path: PathBuf,
    db: Db,
    /// The store as it was read.
    read: Db,
    _lock: File,
}

/// Where the cursor is: the value and its path for a message; for what
/// `all` gave, the path of each item.
struct Frame {
    value: Json,
    path: String,
    paths: Option<Vec<String>>,
}

/// What the host keeps of the stores while a command runs.
pub struct Stores {
    dir: PathBuf,
    file: Option<FileDb>,
    pub memory: Db,
    cursor: Vec<Frame>,
    /// Whether the last name the module read is that of a case, and not of a
    /// state.
    of_case: bool,
    /// What the stores held at each `try` the run is in (SPEC.md §7.60.5):
    /// `FileDb` when it was open, `MemoryDb`, and how deep the cursor was.
    marks: Vec<(Option<Db>, Db, usize)>,
    /// Why the store could not be read: the run fails with
    /// `BrokenDatabase` (SPEC.md §7.28.6).
    pub broken: Option<String>,
}

/// A failure of the host that stops the run.
type Trap = wasmtime::Error;

/// A value that nests deeper than the run can follow or a store can hold: the
/// run fails with `TooDeep` (SPEC.md §12.8).
#[derive(Debug)]
pub struct TooDeep;

impl std::fmt::Display for TooDeep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("TooDeep")
    }
}

impl std::error::Error for TooDeep {}

impl TooDeep {
    /// Whether `error` stopped a run for that.
    pub fn is(error: &wasmtime::Error) -> bool {
        error.is::<TooDeep>()
            || error.downcast_ref::<wasmtime::Trap>() == Some(&wasmtime::Trap::StackOverflow)
    }
}

/// An aggregate the module wrote: it is JSON, so what cannot be read nests too
/// deep. In the file it is in the list of its type, in one object.
fn read(json: &[u8]) -> Result<Json, Trap> {
    Json::parse_inside(json, 2).map_err(|_| Trap::new(TooDeep))
}

impl Stores {
    pub fn new(dir: &Path) -> Stores {
        Stores {
            dir: dir.to_path_buf(),
            file: None,
            memory: Db::default(),
            cursor: Vec::new(),
            of_case: false,
            marks: Vec::new(),
            broken: None,
        }
    }

    /// Stops the run: the store is broken.
    pub fn broken(&mut self, reason: String) -> Trap {
        self.broken = Some(reason.clone());
        wasmtime::Error::msg(format!("BrokenDatabase: {reason}"))
    }

    /// The store `name`, opened on its first use.
    pub fn db(&mut self, name: &str) -> Result<&mut Db, Trap> {
        match name {
            "MemoryDb" => Ok(&mut self.memory),
            "FileDb" => {
                if self.file.is_none() {
                    let file = self.open().map_err(|reason| self.broken(reason))?;
                    self.file = Some(file);
                }
                Ok(&mut self.file.as_mut().expect("opened").db)
            }
            other => unreachable!("a store, not {other}"),
        }
    }

    /// Takes the lock and reads `db.json` (SPEC.md §7.28.5, §7.28.6).
    fn open(&self) -> Result<FileDb, String> {
        let path = self.dir.join("db.json");
        let lock = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(self.dir.join("db.json.lock"))
            .map_err(|e| format!("cannot open db.json.lock: {e}"))?;
        // Blocks until no other run holds it.
        lock.lock()
            .map_err(|e| format!("cannot lock db.json.lock: {e}"))?;
        let working = match std::fs::read(&path) {
            Ok(bytes) => {
                let json = Json::parse(&bytes).map_err(|e| format!("db.json is not JSON: {e}"))?;
                Data::from_json(json).map_err(|reason| format!("db.json: {reason}"))?
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Data::default(),
            Err(e) => return Err(format!("cannot read db.json: {e}")),
        };
        let db = Db {
            working: Arc::new(working),
            changed: false,
            now: Arc::default(),
        };
        Ok(FileDb {
            path,
            read: db.clone(),
            db,
            _lock: lock,
        })
    }

    /// The `commit` of the store `name`: keeps what the run did to it, as
    /// the command ended well (SPEC.md §7.28.4, §7.32.2). The file is
    /// replaced as a whole; the memory keeps what the run did as it is.
    pub fn commit(&mut self, name: &str) -> std::io::Result<()> {
        if name != "FileDb" {
            return Ok(());
        }
        if let Some(file) = &self.file
            && file.db.changed
        {
            let mut text = file.db.working.to_json().pretty();
            text.push('\n');
            let next = file.path.with_extension("json.next");
            std::fs::write(&next, text)?;
            std::fs::rename(&next, &file.path)?;
        }
        // The lock is released when the file is closed.
        self.file = None;
        Ok(())
    }

    /// Before a call after `try`: what the stores hold is kept in mind.
    pub fn mark(&mut self) {
        let file = self.file.as_ref().map(|file| file.db.clone());
        self.marks
            .push((file, self.memory.clone(), self.cursor.len()));
    }

    /// The call ended well: what it did to the stores stays.
    pub fn keep(&mut self) {
        self.marks.pop();
    }

    /// The call failed and the failure is caught: the stores hold what
    /// they held before it.
    pub fn undo(&mut self) {
        let Some((db, memory, depth)) = self.marks.pop() else {
            return;
        };
        if let Some(file) = &mut self.file {
            file.db = db.unwrap_or_else(|| file.read.clone());
        }
        self.memory = memory;
        self.cursor.truncate(depth);
    }

    // ---- the operations (SPEC.md §7.28.7) ---------------------------------

    /// The next number of the identity field named after the type
    /// (`Order/number`), for an aggregate without one (SPEC.md §7.34.5).
    pub fn insert(&mut self, store: &str, ty: &str) -> Result<i64, Trap> {
        let asked = asked(ty)?;
        let next = self.db(store)?.working.next_identity(asked.ty, asked.field);
        next.map_err(|reason| self.broken(reason))
    }

    /// Keeps the aggregate named after its type and identity field
    /// (`Order/number/{...}`, SPEC.md §7.33.6).
    pub fn save(&mut self, store: &str, text: &str) -> Result<(), Trap> {
        let asked = asked(text)?;
        let value = read(asked.rest.unwrap_or("null").as_bytes())?;
        let db = self.db(store)?;
        db.changed = true;
        db.settled(asked.ty, value.get(asked.field).unwrap_or(&Json::Null));
        let put = Arc::make_mut(&mut db.working).put_listed(asked.ty, asked.field, value);
        put.map_err(|reason| self.broken(reason))
    }

    /// The run changed the aggregate named as for `save`, and has not saved it:
    /// who gets it again gets this (SPEC.md §7.28.2). Nothing where the store has
    /// none with its identity.
    pub fn change(&mut self, store: &str, text: &str) -> Result<(), Trap> {
        let asked = asked(text)?;
        let value = read(asked.rest.unwrap_or("null").as_bytes())?;
        let key = value.get(asked.field).cloned().unwrap_or(Json::Null);
        let db = self.db(store)?;
        let has = (db.working.listed(asked.ty))
            .map(|items| items.iter().any(|item| is(&key, item.get(asked.field))));
        if has.map_err(|reason| self.broken(reason))? {
            let db = self.db(store)?;
            db.settled(asked.ty, &key);
            Arc::make_mut(&mut db.now).push((asked.ty.to_string(), key, value));
        }
        Ok(())
    }

    /// 1 and the cursor on the aggregate with this identity, as the run has it,
    /// or 0.
    pub fn get(&mut self, store: &str, id: &str) -> Result<i32, Trap> {
        let asked = asked(id)?;
        let key_text = asked.rest.unwrap_or("null");
        let key = read(key_text.as_bytes())?;
        let db = self.db(store)?;
        let found = db.working.listed(asked.ty).and_then(|items| {
            let mut found = (items.iter()).filter(|item| is(&key, item.get(asked.field)));
            let Some(item) = found.next() else {
                return Ok(None);
            };
            match found.next() {
                Some(_) => Err(is_twice(asked.ty, item.get(asked.field).unwrap_or(&key))),
                None => Ok(Some(db.as_now(asked.ty, &key, item))),
            }
        });
        Ok(match found.map_err(|reason| self.broken(reason))? {
            Some(value) => {
                self.cursor.push(Frame {
                    value,
                    path: format!("{}/{key_text}", asked.ty),
                    paths: None,
                });
                1
            }
            None => 0,
        })
    }

    /// Takes the aggregate with this identity out of the store: 1, or 0
    /// when it has none (SPEC.md §7.28.3).
    pub fn delete(&mut self, store: &str, id: &str) -> Result<i32, Trap> {
        let asked = asked(id)?;
        let key = read(asked.rest.unwrap_or("null").as_bytes())?;
        let db = self.db(store)?;
        let taken = Arc::make_mut(&mut db.working).take_listed(asked.ty, asked.field, &key);
        match taken {
            Ok(taken) => {
                db.changed |= taken;
                db.settled(asked.ty, &key);
                Ok(i32::from(taken))
            }
            Err(reason) => Err(self.broken(reason)),
        }
    }

    /// The cursor on the type's aggregates, as the run has them; their count.
    pub fn all(&mut self, store: &str, ty: &str) -> Result<i32, Trap> {
        let asked = asked(ty)?;
        let field = asked.field;
        let db = self.db(store)?;
        let items = db.working.listed(asked.ty).and_then(|items| {
            let mut items = items.to_vec();
            sort(&mut items, field);
            if let Some(key) = twice(&items, field) {
                return Err(is_twice(asked.ty, key));
            }
            let as_now = |item: Json| match item.get(field) {
                Some(key) => db.as_now(asked.ty, key, &item),
                None => item,
            };
            Ok(items.into_iter().map(as_now).collect::<Vec<_>>())
        });
        let items = items.map_err(|reason| self.broken(reason))?;
        let count = i32::try_from(items.len())?;
        let frame = Frame {
            paths: Some(
                items
                    .iter()
                    .map(|item| format!("{}/{}", asked.ty, item.get(field).unwrap_or(&Json::Null)))
                    .collect(),
            ),
            value: Json::List(items),
            path: asked.ty.to_string(),
        };
        self.cursor.push(frame);
        Ok(count)
    }

    // ---- the arguments (SPEC.md §7.26.6) -----------------------------------

    /// 1 and the cursor on the word typed for an argument, as the JSON a
    /// store keeps of the type `ty`, or 0 when it is no value of that type.
    pub fn argument(&mut self, word: &str, ty: &str) -> i32 {
        let value = match ty {
            "Int" => to_int(word).map(Json::Int),
            "Bool" => match word {
                "true" => Some(Json::Bool(true)),
                "false" => Some(Json::Bool(false)),
                _ => None,
            },
            _ => Some(Json::Text(word.to_string())),
        };
        let Some(value) = value else {
            return 0;
        };
        self.cursor.push(Frame {
            value,
            path: "the argument".to_string(),
            paths: None,
        });
        let read = match ty {
            "Decimal" => self.decimal().is_ok(),
            "Date" => self.date().is_ok(),
            "Instant" => self.instant().is_ok(),
            _ => true,
        };
        if !read {
            // No store is broken.
            self.broken = None;
            self.leave();
        }
        i32::from(read)
    }

    // ---- the cursor -------------------------------------------------------

    fn here(&self) -> &Frame {
        self.cursor
            .last()
            .expect("the module reads within a store's answer")
    }

    /// Stops the run: what the cursor is on is not `what`.
    fn not(&mut self, what: &str) -> Trap {
        let frame = self.here();
        let reason = format!("{} is not {what}", frame.path);
        self.broken(reason)
    }

    pub fn enter(&mut self, name: &str) -> Result<(), Trap> {
        let frame = self.here();
        let path = format!("{}.{name}", frame.path);
        if !matches!(frame.value, Json::Object(_)) {
            return Err(self.not("an object"));
        }
        let Some(value) = frame.value.get(name).cloned() else {
            return Err(self.broken(format!("{path} is missing")));
        };
        self.cursor.push(Frame {
            value,
            path,
            paths: None,
        });
        Ok(())
    }

    pub fn item(&mut self, index: i32) -> Result<(), Trap> {
        let index = usize::try_from(index)?;
        let frame = self.here();
        let value = match &frame.value {
            Json::List(items) => items.get(index).cloned(),
            _ => None,
        };
        let path = match &frame.paths {
            Some(paths) => paths[index].clone(),
            None => format!("{}[{index}]", frame.path),
        };
        let Some(value) = value else {
            return Err(self.not("a list"));
        };
        self.cursor.push(Frame {
            value,
            path,
            paths: None,
        });
        Ok(())
    }

    pub fn leave(&mut self) {
        self.cursor.pop();
    }

    pub fn int(&mut self) -> Result<i64, Trap> {
        match self.here().value.int() {
            Some(n) => Ok(n),
            None => Err(self.not("an `Int`")),
        }
    }

    pub fn boolean(&mut self) -> Result<i32, Trap> {
        match self.here().value {
            Json::Bool(b) => Ok(i32::from(b)),
            _ => Err(self.not("a `Bool`")),
        }
    }

    pub fn is_null(&self) -> i32 {
        i32::from(matches!(self.here().value, Json::Null))
    }

    pub fn text(&mut self) -> Result<String, Trap> {
        self.of_case = false;
        match self.here().value.text() {
            Some(text) => Ok(text.to_string()),
            None => Err(self.not("a text")),
        }
    }

    /// The text of a value of a type that not every text is of.
    fn text_of(&mut self, what: &str, one: fn(&str) -> Option<String>) -> Result<String, Trap> {
        let text = self.here().value.text().and_then(one);
        text.ok_or_else(|| self.not(what))
    }

    pub fn decimal(&mut self) -> Result<String, Trap> {
        self.text_of("a `Decimal`", |text| {
            is_decimal(text).then(|| text.to_string())
        })
    }

    pub fn date(&mut self) -> Result<String, Trap> {
        self.text_of("a `Date`", |text| is_date(text).then(|| text.to_string()))
    }

    /// An instant as the one text of its moment (SPEC.md §7.17.7).
    pub fn instant(&mut self) -> Result<String, Trap> {
        self.text_of("an `Instant`", |text| {
            is_instant(text).then(|| one_way(text))
        })
    }

    pub fn count(&mut self) -> Result<i32, Trap> {
        match &self.here().value {
            Json::List(items) => Ok(i32::try_from(items.len())?),
            _ => Err(self.not("a list")),
        }
    }

    /// The name of the one member of what the cursor is on.
    pub fn case(&mut self) -> Result<String, Trap> {
        self.of_case = true;
        match &self.here().value {
            Json::Object(members) if members.len() == 1 => Ok(members[0].0.clone()),
            _ => Err(self.not("a case of a choice")),
        }
    }

    /// The state or the case the cursor is on is none of those declared.
    pub fn undeclared(&mut self) -> Trap {
        let frame = self.here();
        let what = if self.of_case { "case" } else { "state" };
        let reason = format!("{} is a {what} that is not declared", frame.path);
        self.broken(reason)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        Json::parse(text.as_bytes()).unwrap()
    }

    fn read_data(text: &str) -> Result<Data, String> {
        Data::from_json(json(text))
    }

    #[test]
    fn an_identity_keys_a_list_in_the_order_of_the_identities() {
        let mut data = Data::default();
        for (number, n) in [("B", 1), ("A", 2), ("B", 3)] {
            data.put_listed(
                "Order",
                "number",
                json(&format!(r#"{{"number": "{number}", "n": {n}}}"#)),
            )
            .unwrap();
        }
        assert_eq!(
            data.to_json(),
            json(r#"{"Order": [{"number": "A", "n": 2}, {"number": "B", "n": 3}]}"#)
        );
        // Numbers are in the order of their size, not of their text.
        let mut data = Data::default();
        for n in [10, 9, -1] {
            data.put_listed("Item", "id", json(&format!(r#"{{"id": {n}}}"#)))
                .unwrap();
        }
        assert_eq!(
            data.to_json(),
            json(r#"{"Item": [{"id": -1}, {"id": 9}, {"id": 10}]}"#)
        );
        assert_eq!(data.next_identity("Item", "id"), Ok(11));
        assert_eq!(data.next_identity("Line", "id"), Ok(1));
        // What is no number of the program's comes after them.
        let mut data =
            read_data(r#"{"Item": [{"id": 9223372036854775808}, {}, {"id": 3}]}"#).unwrap();
        data.put_listed("Item", "id", json(r#"{"id": 5}"#)).unwrap();
        assert_eq!(
            data.to_json(),
            json(r#"{"Item": [{"id": 3}, {"id": 5}, {"id": 9223372036854775808}, {}]}"#)
        );
        // A type is kept as a list; an empty object is read as one.
        let read =
            read_data(r#"{"Order": {"Order/1": {}}, "Item": [{"id": 1}], "Note": {}}"#).unwrap();
        assert!(read.listed("Order").is_err());
        assert_eq!(read.listed("Item").unwrap().len(), 1);
        assert_eq!(read.listed("Note").unwrap().len(), 0);
    }

    #[test]
    fn a_number_taken_out_is_not_given_again() {
        let mut data = read_data(r#"{"Item": [{"id": 1}, {"id": 2}]}"#).unwrap();
        // Taking out one below the highest remembers nothing.
        assert_eq!(data.take_listed("Item", "id", &json(r#"1"#)), Ok(true));
        assert_eq!(data.to_json(), json(r#"{"Item": [{"id": 2}]}"#));
        // Taking out the highest remembers it beside the data.
        assert_eq!(data.take_listed("Item", "id", &json(r#"2"#)), Ok(true));
        assert_eq!(data.next_identity("Item", "id"), Ok(3));
        assert_eq!(data.to_json(), json(r#"{"Item": [], "Item/id": 2}"#));
        let read = Data::from_json(data.to_json()).unwrap();
        assert_eq!(read.next_identity("Item", "id"), Ok(3));
        // A higher one kept counts as well.
        data.put_listed("Item", "id", json(r#"{"id": 7}"#)).unwrap();
        assert_eq!(data.next_identity("Item", "id"), Ok(8));
        assert!(read_data(r#"{"Item/id": "two"}"#).is_err());
        assert!(read_data(r#"{"Item/id/x": 2}"#).is_err());
    }

    #[test]
    fn what_the_module_asks_for() {
        assert!(asked("Order").is_err());
        let a = asked("Order/number").unwrap();
        assert_eq!((a.ty, a.field, a.rest), ("Order", "number", None));
        let a = asked("Order/number/\"A/1\"").unwrap();
        assert_eq!(
            (a.ty, a.field, a.rest),
            ("Order", "number", Some("\"A/1\""))
        );
    }

    fn folder(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("entia-stores-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn the_file_is_pretty_json_in_order_and_written_only_on_commit() {
        let dir = folder("commit");
        let mut stores = Stores::new(&dir);
        assert_eq!(stores.insert("FileDb", "Order/id").unwrap(), 1);
        stores
            .save("FileDb", r#"Order/id/{"id":1,"number":"A-1","quantity":3}"#)
            .unwrap();
        assert!(!dir.join("db.json").exists());
        stores.commit("FileDb").unwrap();
        let text = std::fs::read_to_string(dir.join("db.json")).unwrap();
        assert_eq!(
            text,
            "{\n  \"Order\": [\n    {\n      \"id\": 1,\n      \"number\": \"A-1\",\n      \"quantity\": 3\n    }\n  ]\n}\n"
        );
        // A run that fails does not commit: the file stays.
        let mut stores = Stores::new(&dir);
        assert_eq!(stores.insert("FileDb", "Order/id").unwrap(), 2);
        stores
            .save("FileDb", r#"Order/id/{"id":2,"number":"B"}"#)
            .unwrap();
        drop(stores);
        assert_eq!(std::fs::read_to_string(dir.join("db.json")).unwrap(), text);
    }

    #[test]
    fn what_a_caught_call_stored_is_undone() {
        let dir = folder("undo");
        let mut stores = Stores::new(&dir);
        let order = |n: i64| format!(r#"Order/id/{{"id":{n}}}"#);
        let has = |stores: &mut Stores, store: &str, n: i64| {
            let found = stores.get(store, &format!("Order/id/{n}")).unwrap() == 1;
            found.then(|| stores.leave()).is_some()
        };
        // The file is first opened in the call.
        stores.save("MemoryDb", &order(1)).unwrap();
        stores.mark();
        stores.save("FileDb", &order(1)).unwrap();
        // One call in another: the inner one stays when it ended well, and
        // goes with the outer one.
        stores.mark();
        stores.save("MemoryDb", &order(2)).unwrap();
        stores.keep();
        assert!(has(&mut stores, "MemoryDb", 2));
        assert!(stores.get("FileDb", "Order/id/1").unwrap() == 1);
        stores.undo();
        assert!(!has(&mut stores, "FileDb", 1));
        assert!(has(&mut stores, "MemoryDb", 1));
        assert!(!has(&mut stores, "MemoryDb", 2));
        assert!(stores.cursor.is_empty());
        stores.commit("FileDb").unwrap();
        assert!(!dir.join("db.json").exists());
    }

    #[test]
    fn an_argument_is_read_as_what_a_store_keeps() {
        let mut stores = Stores::new(Path::new("."));
        let mut read = |ty: &str, word: &str| {
            let read = stores.argument(word, ty) == 1;
            assert!(stores.broken.is_none());
            let value = read.then(|| stores.here().value.clone());
            stores.leave();
            assert!(stores.cursor.is_empty());
            value
        };
        let text = |word: &str| Some(Json::Text(word.to_string()));
        assert_eq!(read("Int", " -7 "), Some(Json::Int(-7)));
        assert_eq!(read("Bool", "true"), Some(Json::Bool(true)));
        assert_eq!(read("String", " 7 "), text(" 7 "));
        assert_eq!(read("Decimal", "99.50"), text("99.50"));
        assert_eq!(read("Date", "2024-02-29"), text("2024-02-29"));
        assert_eq!(
            read("Instant", "2026-12-25T10:00:00Z"),
            text("2026-12-25T10:00:00Z")
        );
        for (ty, word) in [
            ("Int", "7.0"),
            ("Int", "9223372036854775808"),
            ("Bool", "True"),
            ("Decimal", "099"),
            ("Decimal", "1,5"),
            ("Date", "2026-02-29"),
            ("Date", "2026-12-25T10:00:00Z"),
            ("Instant", "2026-12-25"),
        ] {
            assert_eq!(read(ty, word), None, "{ty} {word}");
        }
    }

    #[test]
    fn a_second_run_waits_for_the_first() {
        use std::time::{Duration, Instant};
        let dir = folder("lock");
        let mut first = Stores::new(&dir);
        first.insert("FileDb", "Order/id").unwrap();
        let other = dir.clone();
        let started = Instant::now();
        let second = std::thread::spawn(move || {
            let mut second = Stores::new(&other);
            second.insert("FileDb", "Order/id").unwrap();
            started.elapsed()
        });
        std::thread::sleep(Duration::from_millis(300));
        first.commit("FileDb").unwrap();
        let waited = second.join().unwrap();
        assert!(waited >= Duration::from_millis(250), "waited {waited:?}");
    }
}
