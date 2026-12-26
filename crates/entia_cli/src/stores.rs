//! The stores of a command (SPEC.md §7.28): `FileDb`, kept
//! in `db.json` in the program's folder under an exclusive lock, and
//! `MemoryDb`, kept in memory; and the cursor through which the module
//! reads what a store gives.

use entia_check::dates::{is_date, is_decimal, is_instant, one_way};
use serde_json::{Map, Value};
use std::fs::File;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The aggregates of one type in a store (SPEC.md §7.28.6, §7.33.5).
#[derive(Clone)]
enum Kept {
    /// The aggregates as they are, each with its identity among its
    /// fields, in the order of their identities once the program has put
    /// one.
    Listed(Vec<Value>),
    /// A type the file has as an object: read as no aggregates when the
    /// object is empty, and otherwise not a store's (§7.36); kept as it
    /// is while the program does not use the type.
    Object(Map<String, Value>),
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

/// The order of two identities: numbers by size, texts by their bytes. What a
/// file has that no program wrote comes after the numbers, by its JSON.
fn key_order(a: &Value, b: &Value) -> std::cmp::Ordering {
    match (a.as_i64(), b.as_i64()) {
        (Some(x), Some(y)) => return x.cmp(&y),
        (Some(_), None) => return std::cmp::Ordering::Less,
        (None, Some(_)) => return std::cmp::Ordering::Greater,
        (None, None) => {}
    }
    match (a, b) {
        (Value::String(x), Value::String(y)) => x.as_bytes().cmp(y.as_bytes()),
        // A value of several fields: by its fields, in the order declared
        // (SPEC.md §7.35.3).
        (Value::Object(x), Value::Object(y)) => x
            .values()
            .zip(y.values())
            .map(|(x, y)| key_order(x, y))
            .find(|order| order.is_ne())
            .unwrap_or_else(|| x.len().cmp(&y.len())),
        _ => a.to_string().cmp(&b.to_string()),
    }
}

/// Why a type the file has as an object with aggregates in it is not used.
fn object(ty: &str) -> String {
    format!(
        "`{ty}` is an object in the file; a type is kept as a list of its aggregates, each \
         with its identity"
    )
}

impl Data {
    /// The aggregates of a type.
    fn listed(&self, ty: &str) -> Result<&[Value], String> {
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
            .filter_map(|item| item.get(field)?.as_i64())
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
    fn put_listed(&mut self, ty: &str, field: &str, value: Value) -> Result<(), String> {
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
        let key = value.get(field).cloned().unwrap_or(Value::Null);
        match items.iter().position(|item| item.get(field) == Some(&key)) {
            Some(at) => items[at] = value,
            None => items.push(value),
        }
        let null = Value::Null;
        items.sort_by(|a, b| {
            key_order(a.get(field).unwrap_or(&null), b.get(field).unwrap_or(&null))
        });
        Ok(())
    }

    /// Takes the aggregate of the type whose member `field` is `key` out;
    /// whether there was one.
    fn take_listed(&mut self, ty: &str, field: &str, key: &Value) -> Result<bool, String> {
        let Some((_, kept)) = self.types.iter_mut().find(|(name, _)| name == ty) else {
            return Ok(false);
        };
        let highest = match kept {
            Kept::Listed(items) => {
                let before = items.len();
                let highest = items
                    .iter()
                    .filter_map(|item| item.get(field)?.as_i64())
                    .max();
                items.retain(|item| item.get(field) != Some(key));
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
    fn to_json(&self) -> Value {
        let mut out = Map::new();
        for (ty, kept) in &self.types {
            let value = match kept {
                Kept::Listed(items) => Value::Array(items.clone()),
                Kept::Object(members) => Value::Object(members.clone()),
            };
            out.insert(ty.clone(), value);
        }
        for (name, highest) in &self.given {
            out.insert(name.clone(), Value::from(*highest));
        }
        Value::Object(out)
    }

    /// Reads the file's JSON, or says why it is not a store.
    fn from_json(json: &Value) -> Result<Data, String> {
        let Value::Object(types) = json else {
            return Err("the file is not a JSON object".to_string());
        };
        let mut data = Data::default();
        for (ty, aggregates) in types {
            // `"Order/number": 5`: the highest number given (§7.34.5).
            if ty.contains('/') {
                let (Some(highest), [_, _]) = (
                    aggregates.as_i64(),
                    ty.split('/').collect::<Vec<_>>().as_slice(),
                ) else {
                    return Err(format!("`{ty}` is not the highest number given"));
                };
                data.given.push((ty.clone(), highest));
                continue;
            }
            let kept = match aggregates {
                Value::Array(items) => {
                    if let Some(at) = items.iter().position(|item| !item.is_object()) {
                        return Err(format!("`{ty}[{at}]` is not an object"));
                    }
                    Kept::Listed(items.clone())
                }
                Value::Object(members) => Kept::Object(members.clone()),
                _ => return Err(format!("`{ty}` is not a list of aggregates")),
            };
            data.types.push((ty.clone(), kept));
        }
        Ok(data)
    }
}

/// What the module names when it asks a store for aggregates (SPEC.md
/// §7.28.7, §7.33.6): `Order/number` for the aggregates of a type whose
/// identity is `number`, `Order/number/"A-1"` for one of them, the
/// identity written as JSON.
struct Asked<'t> {
    ty: &'t str,
    /// The identity field.
    field: &'t str,
    /// The identity as JSON, when one aggregate is asked for.
    key: Option<&'t str>,
}

fn asked(text: &str) -> Result<Asked<'_>, Trap> {
    let Some((ty, rest)) = text.split_once('/') else {
        return Err(Trap::msg(format!("`{text}` does not name an identity")));
    };
    Ok(match rest.split_once('/') {
        Some((field, key)) => Asked {
            ty,
            field,
            key: Some(key),
        },
        None => Asked {
            ty,
            field: rest,
            key: None,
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
    value: Value,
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
                let json: Value = serde_json::from_slice(&bytes)
                    .map_err(|e| format!("db.json is not JSON: {e}"))?;
                Data::from_json(&json).map_err(|reason| format!("db.json: {reason}"))?
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Data::default(),
            Err(e) => return Err(format!("cannot read db.json: {e}")),
        };
        let db = Db {
            working: Arc::new(working),
            changed: false,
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
            let mut text = serde_json::to_string_pretty(&file.db.working.to_json())?;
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
    /// (`Order/number`), for a `generated` identity (SPEC.md §7.34.5).
    pub fn insert(&mut self, store: &str, ty: &str) -> Result<i64, Trap> {
        let asked = asked(ty)?;
        let next = self.db(store)?.working.next_identity(asked.ty, asked.field);
        next.map_err(|reason| self.broken(reason))
    }

    /// Keeps an aggregate written as §12.4 writes it, with its identity's
    /// field named as `identity` (SPEC.md §7.33.6).
    pub fn save(&mut self, store: &str, json: &[u8]) -> Result<(), Trap> {
        let value: Value = serde_json::from_slice(json)?;
        let Value::Object(mut members) = value else {
            return Err(Trap::msg("an aggregate is a JSON object"));
        };
        let ty = match members.shift_remove("aggregate") {
            Some(Value::String(ty)) => ty,
            _ => return Err(Trap::msg("an aggregate names its type")),
        };
        let Some(Value::String(field)) = members.shift_remove("identity") else {
            return Err(Trap::msg("an aggregate names its identity"));
        };
        let db = self.db(store)?;
        db.changed = true;
        let put = Arc::make_mut(&mut db.working).put_listed(&ty, &field, Value::Object(members));
        put.map_err(|reason| self.broken(reason))
    }

    /// 1 and the cursor on the aggregate with this identity, or 0.
    pub fn get(&mut self, store: &str, id: &str) -> Result<i32, Trap> {
        let asked = asked(id)?;
        let key_text = asked.key.unwrap_or("null");
        let key: Value = serde_json::from_str(key_text)?;
        let found = self.db(store)?.working.listed(asked.ty).map(|items| {
            items
                .iter()
                .find(|item| item.get(asked.field) == Some(&key))
                .cloned()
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
        let key: Value = serde_json::from_str(asked.key.unwrap_or("null"))?;
        let db = self.db(store)?;
        let taken = Arc::make_mut(&mut db.working).take_listed(asked.ty, asked.field, &key);
        match taken {
            Ok(taken) => {
                db.changed |= taken;
                Ok(i32::from(taken))
            }
            Err(reason) => Err(self.broken(reason)),
        }
    }

    /// The cursor on the type's aggregates; their count.
    pub fn all(&mut self, store: &str, ty: &str) -> Result<i32, Trap> {
        let asked = asked(ty)?;
        let field = asked.field;
        let items = self.db(store)?.working.listed(asked.ty).map(<[_]>::to_vec);
        let mut items = items.map_err(|reason| self.broken(reason))?;
        let null = Value::Null;
        items.sort_by(|a, b| {
            key_order(a.get(field).unwrap_or(&null), b.get(field).unwrap_or(&null))
        });
        let frame = Frame {
            paths: Some(
                items
                    .iter()
                    .map(|item| format!("{}/{}", asked.ty, item.get(field).unwrap_or(&null)))
                    .collect(),
            ),
            value: Value::Array(items),
            path: asked.ty.to_string(),
        };
        let count = i32::try_from(frame.value.as_array().map_or(0, Vec::len))?;
        self.cursor.push(frame);
        Ok(count)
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
        let Some(value) = frame.value.as_object().map(|m| m.get(name).cloned()) else {
            return Err(self.not("an object"));
        };
        let Some(value) = value else {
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
        let value = frame.value.as_array().and_then(|a| a.get(index)).cloned();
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
        match self.here().value.as_i64() {
            Some(n) => Ok(n),
            None => Err(self.not("an `Int`")),
        }
    }

    pub fn boolean(&mut self) -> Result<i32, Trap> {
        match self.here().value.as_bool() {
            Some(b) => Ok(i32::from(b)),
            None => Err(self.not("a `Bool`")),
        }
    }

    pub fn is_null(&self) -> i32 {
        i32::from(self.here().value.is_null())
    }

    pub fn text(&mut self) -> Result<String, Trap> {
        self.of_case = false;
        match self.here().value.as_str() {
            Some(text) => Ok(text.to_string()),
            None => Err(self.not("a text")),
        }
    }

    /// The text of a value of a type that not every text is of.
    fn text_of(&mut self, what: &str, one: fn(&str) -> Option<String>) -> Result<String, Trap> {
        let text = self.here().value.as_str().and_then(one);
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
        match self.here().value.as_array().map(Vec::len) {
            Some(n) => Ok(i32::try_from(n)?),
            None => Err(self.not("a list")),
        }
    }

    /// The name of the one member of what the cursor is on.
    pub fn case(&mut self) -> Result<String, Trap> {
        self.of_case = true;
        let members = self.here().value.as_object();
        match members.map(|m| m.keys().collect::<Vec<_>>()).as_deref() {
            Some([name]) => Ok(name.to_string()),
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

    #[test]
    fn an_identity_keys_a_list_in_the_order_of_the_identities() {
        use serde_json::json;
        let mut data = Data::default();
        for (number, n) in [("B", 1), ("A", 2), ("B", 3)] {
            data.put_listed("Order", "number", json!({"number": number, "n": n}))
                .unwrap();
        }
        assert_eq!(
            data.to_json(),
            json!({"Order": [{"number": "A", "n": 2}, {"number": "B", "n": 3}]})
        );
        // Numbers are in the order of their size, not of their text.
        let mut data = Data::default();
        for n in [10, 9, -1] {
            data.put_listed("Item", "id", json!({"id": n})).unwrap();
        }
        assert_eq!(
            data.to_json(),
            json!({"Item": [{"id": -1}, {"id": 9}, {"id": 10}]})
        );
        // What is no number of the program's comes after them.
        let mut data =
            Data::from_json(&json!({"Item": [{"id": 9223372036854775808u64}, {}, {"id": 3}]}))
                .unwrap();
        data.put_listed("Item", "id", json!({"id": 5})).unwrap();
        assert_eq!(
            data.to_json(),
            json!({"Item": [{"id": 3}, {"id": 5}, {"id": 9223372036854775808u64}, {}]})
        );
        assert_eq!(data.next_identity("Item", "id"), Ok(11));
        assert_eq!(data.next_identity("Line", "id"), Ok(1));
        // A type is kept as a list; an empty object is read as one.
        let read =
            Data::from_json(&json!({"Order": {"Order/1": {}}, "Item": [{"id": 1}], "Note": {}}))
                .unwrap();
        assert!(read.listed("Order").is_err());
        assert_eq!(read.listed("Item").unwrap().len(), 1);
        assert_eq!(read.listed("Note").unwrap().len(), 0);
    }

    #[test]
    fn a_number_taken_out_is_not_given_again() {
        use serde_json::json;
        let mut data = Data::from_json(&json!({"Item": [{"id": 1}, {"id": 2}]})).unwrap();
        // Taking out one below the highest remembers nothing.
        assert_eq!(data.take_listed("Item", "id", &json!(1)), Ok(true));
        assert_eq!(data.to_json(), json!({"Item": [{"id": 2}]}));
        // Taking out the highest remembers it beside the data.
        assert_eq!(data.take_listed("Item", "id", &json!(2)), Ok(true));
        assert_eq!(data.next_identity("Item", "id"), Ok(3));
        assert_eq!(data.to_json(), json!({"Item": [], "Item/id": 2}));
        let read = Data::from_json(&data.to_json()).unwrap();
        assert_eq!(read.next_identity("Item", "id"), Ok(3));
        // A higher one kept counts as well.
        data.put_listed("Item", "id", json!({"id": 7})).unwrap();
        assert_eq!(data.next_identity("Item", "id"), Ok(8));
        assert!(Data::from_json(&json!({"Item/id": "two"})).is_err());
        assert!(Data::from_json(&json!({"Item/id/x": 2})).is_err());
    }

    #[test]
    fn what_the_module_asks_for() {
        assert!(asked("Order").is_err());
        let a = asked("Order/number").unwrap();
        assert_eq!((a.ty, a.field, a.key), ("Order", "number", None));
        let a = asked("Order/number/\"A/1\"").unwrap();
        assert_eq!((a.ty, a.field, a.key), ("Order", "number", Some("\"A/1\"")));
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
            .save(
                "FileDb",
                br#"{"aggregate":"Order","identity":"id","id":1,"number":"A-1","quantity":3}"#,
            )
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
            .save(
                "FileDb",
                br#"{"aggregate":"Order","identity":"id","id":2,"number":"B"}"#,
            )
            .unwrap();
        drop(stores);
        assert_eq!(std::fs::read_to_string(dir.join("db.json")).unwrap(), text);
    }

    #[test]
    fn what_a_caught_call_stored_is_undone() {
        let dir = folder("undo");
        let mut stores = Stores::new(&dir);
        let order = |n: i64| format!(r#"{{"aggregate":"Order","identity":"id","id":{n}}}"#);
        let has = |stores: &mut Stores, store: &str, n: i64| {
            let found = stores.get(store, &format!("Order/id/{n}")).unwrap() == 1;
            found.then(|| stores.leave()).is_some()
        };
        // The file is first opened in the call.
        stores.save("MemoryDb", order(1).as_bytes()).unwrap();
        stores.mark();
        stores.save("FileDb", order(1).as_bytes()).unwrap();
        // One call in another: the inner one stays when it ended well, and
        // goes with the outer one.
        stores.mark();
        stores.save("MemoryDb", order(2).as_bytes()).unwrap();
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
