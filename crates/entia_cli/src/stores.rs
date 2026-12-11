//! The stores of a command with effects (SPEC.md §7.28): `FileDb`, kept
//! in `db.json` in the program's folder under an exclusive lock, and
//! `MemoryDb`, kept in memory; and the cursor through which the module
//! reads what a store gives.

use serde_json::{Map, Value};
use std::fs::File;
use std::path::{Path, PathBuf};

/// The aggregates of one store: per type, in the order the types first got
/// an aggregate, the aggregates by number, in the order of their numbers.
#[derive(Default, Clone)]
pub struct Data {
    types: Vec<(String, Vec<(i64, Value)>)>,
}

impl Data {
    fn of(&self, ty: &str) -> Option<&[(i64, Value)]> {
        self.types
            .iter()
            .find(|(name, _)| name == ty)
            .map(|(_, items)| items.as_slice())
    }

    fn next(&self, ty: &str) -> i64 {
        self.of(ty)
            .and_then(|items| items.iter().map(|(n, _)| *n).max())
            .unwrap_or(0)
            + 1
    }

    fn put(&mut self, ty: &str, number: i64, value: Value) {
        let index = match self.types.iter().position(|(name, _)| name == ty) {
            Some(index) => index,
            None => {
                self.types.push((ty.to_string(), Vec::new()));
                self.types.len() - 1
            }
        };
        let items = &mut self.types[index].1;
        match items.binary_search_by_key(&number, |(n, _)| *n) {
            Ok(at) => items[at].1 = value,
            Err(at) => items.insert(at, (number, value)),
        }
    }

    /// The store as the file has it (SPEC.md §7.28.6).
    fn to_json(&self) -> Value {
        let mut out = Map::new();
        for (ty, items) in &self.types {
            let mut aggregates = Map::new();
            for (number, value) in items {
                aggregates.insert(format!("{ty}/{number}"), value.clone());
            }
            out.insert(ty.clone(), Value::Object(aggregates));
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
            let Value::Object(aggregates) = aggregates else {
                return Err(format!("`{ty}` is not an object of aggregates"));
            };
            for (id, value) in aggregates {
                let number =
                    number_of(id, ty).ok_or_else(|| format!("`{id}` is not an id of `{ty}`"))?;
                if !value.is_object() {
                    return Err(format!("`{id}` is not an object"));
                }
                data.put(ty, number, value.clone());
            }
        }
        Ok(data)
    }
}

/// The number of an id `Order/7` of the type `ty`: a number from 1 on.
fn number_of(id: &str, ty: &str) -> Option<i64> {
    let digits = id.strip_prefix(ty)?.strip_prefix('/')?;
    let first = digits.bytes().next()?;
    if !(b'1'..=b'9').contains(&first) || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse().ok()
}

/// A store as a run sees it: what was there when it started, and what the
/// run made of it, kept only when the run ends without failing (SPEC.md
/// §7.28.4).
#[derive(Default)]
pub struct Db {
    working: Data,
    changed: bool,
}

/// The `FileDb` of a run: the lock is held from the first use to the end
/// of the run (SPEC.md §7.28.5).
struct FileDb {
    path: PathBuf,
    db: Db,
    _lock: File,
}

/// Where the cursor is: the value, its path for a message, and for an
/// aggregate its number; for what `all` gave, the numbers of its items.
struct Frame {
    value: Value,
    path: String,
    id: Option<i64>,
    ids: Option<Vec<i64>>,
}

/// What the host keeps of the stores while a command runs.
pub struct Stores {
    dir: PathBuf,
    file: Option<FileDb>,
    pub memory: Db,
    cursor: Vec<Frame>,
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
        Ok(FileDb {
            path,
            db: Db {
                working,
                changed: false,
            },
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

    // ---- the operations (SPEC.md §7.28.7) ---------------------------------

    pub fn insert(&mut self, store: &str, ty: &str) -> Result<i64, Trap> {
        Ok(self.db(store)?.working.next(ty))
    }

    /// Keeps an aggregate written as §12.4 writes it.
    pub fn save(&mut self, store: &str, json: &[u8]) -> Result<(), Trap> {
        let value: Value = serde_json::from_slice(json)?;
        let Value::Object(mut members) = value else {
            return Err(Trap::msg("an aggregate is a JSON object"));
        };
        let ty = match members.shift_remove("aggregate") {
            Some(Value::String(ty)) => ty,
            _ => return Err(Trap::msg("an aggregate names its type")),
        };
        let number = match members.shift_remove("id") {
            Some(Value::String(id)) => number_of(&id, &ty),
            _ => None,
        }
        .ok_or_else(|| Trap::msg("an aggregate has an id"))?;
        let db = self.db(store)?;
        db.working.put(&ty, number, Value::Object(members));
        db.changed = true;
        Ok(())
    }

    /// 1 and the cursor on the aggregate with this id, or 0.
    pub fn get(&mut self, store: &str, id: &str) -> Result<i32, Trap> {
        let (ty, _) = id.split_once('/').unwrap_or((id, ""));
        let ty = ty.to_string();
        let Some(number) = number_of(id, &ty) else {
            return Ok(0);
        };
        let found = self
            .db(store)?
            .working
            .of(&ty)
            .and_then(|items| items.iter().find(|(n, _)| *n == number))
            .map(|(_, value)| value.clone());
        Ok(match found {
            Some(value) => {
                self.cursor.push(Frame {
                    value,
                    path: id.to_string(),
                    id: Some(number),
                    ids: None,
                });
                1
            }
            None => 0,
        })
    }

    /// The cursor on the type's aggregates; their count.
    pub fn all(&mut self, store: &str, ty: &str) -> Result<i32, Trap> {
        let items: Vec<(i64, Value)> = self.db(store)?.working.of(ty).unwrap_or(&[]).to_vec();
        let count = i32::try_from(items.len())?;
        self.cursor.push(Frame {
            ids: Some(items.iter().map(|(n, _)| *n).collect()),
            value: Value::Array(items.into_iter().map(|(_, v)| v).collect()),
            path: ty.to_string(),
            id: None,
        });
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
            id: None,
            ids: None,
        });
        Ok(())
    }

    pub fn item(&mut self, index: i32) -> Result<(), Trap> {
        let index = usize::try_from(index)?;
        let frame = self.here();
        let value = frame.value.as_array().and_then(|a| a.get(index)).cloned();
        let id = frame.ids.as_ref().map(|ids| ids[index]);
        let path = match id {
            Some(number) => format!("{}/{number}", frame.path),
            None => format!("{}[{index}]", frame.path),
        };
        let Some(value) = value else {
            return Err(self.not("a list"));
        };
        self.cursor.push(Frame {
            value,
            path,
            id,
            ids: None,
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
        match self.here().value.as_str() {
            Some(text) => Ok(text.to_string()),
            None => Err(self.not("a text")),
        }
    }

    pub fn count(&mut self) -> Result<i32, Trap> {
        match self.here().value.as_array().map(Vec::len) {
            Some(n) => Ok(i32::try_from(n)?),
            None => Err(self.not("a list")),
        }
    }

    pub fn id(&self) -> i64 {
        self.here().id.expect("the cursor is on an aggregate")
    }

    /// The number of the id of a `ty` the cursor is on.
    pub fn reference(&mut self, ty: &str) -> Result<i64, Trap> {
        match self.here().value.as_str().and_then(|id| number_of(id, ty)) {
            Some(n) => Ok(n),
            None => Err(self.not(&format!("an id of `{ty}`"))),
        }
    }

    pub fn undeclared_state(&mut self) -> Trap {
        let frame = self.here();
        let reason = format!("{} is a state that is not declared", frame.path);
        self.broken(reason)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_are_numbers_from_one() {
        assert_eq!(number_of("Order/7", "Order"), Some(7));
        assert_eq!(number_of("Order/0", "Order"), None);
        assert_eq!(number_of("Order/07", "Order"), None);
        assert_eq!(number_of("Order/-1", "Order"), None);
        assert_eq!(number_of("Orders/1", "Order"), None);
        assert_eq!(number_of("Order/", "Order"), None);
    }

    #[test]
    fn aggregates_are_kept_in_the_order_of_their_numbers() {
        let mut data = Data::default();
        data.put("Order", 2, Value::Null);
        data.put("Item", 1, Value::Null);
        data.put("Order", 1, Value::Bool(true));
        assert_eq!(data.next("Order"), 3);
        assert_eq!(data.next("Line"), 1);
        let numbers: Vec<i64> = data.of("Order").unwrap().iter().map(|(n, _)| *n).collect();
        assert_eq!(numbers, [1, 2]);
        assert_eq!(data.types[0].0, "Order");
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
        assert_eq!(stores.insert("FileDb", "Order").unwrap(), 1);
        stores
            .save(
                "FileDb",
                br#"{"aggregate":"Order","id":"Order/1","number":"A-1","quantity":3}"#,
            )
            .unwrap();
        assert!(!dir.join("db.json").exists());
        stores.commit("FileDb").unwrap();
        let text = std::fs::read_to_string(dir.join("db.json")).unwrap();
        assert_eq!(
            text,
            "{\n  \"Order\": {\n    \"Order/1\": {\n      \"number\": \"A-1\",\n      \"quantity\": 3\n    }\n  }\n}\n"
        );
        // A run that fails does not commit: the file stays.
        let mut stores = Stores::new(&dir);
        assert_eq!(stores.insert("FileDb", "Order").unwrap(), 2);
        stores
            .save(
                "FileDb",
                br#"{"aggregate":"Order","id":"Order/2","number":"B"}"#,
            )
            .unwrap();
        drop(stores);
        assert_eq!(std::fs::read_to_string(dir.join("db.json")).unwrap(), text);
    }

    #[test]
    fn a_second_run_waits_for_the_first() {
        use std::time::{Duration, Instant};
        let dir = folder("lock");
        let mut first = Stores::new(&dir);
        first.insert("FileDb", "Order").unwrap();
        let other = dir.clone();
        let started = Instant::now();
        let second = std::thread::spawn(move || {
            let mut second = Stores::new(&other);
            second.insert("FileDb", "Order").unwrap();
            started.elapsed()
        });
        std::thread::sleep(Duration::from_millis(300));
        first.commit("FileDb").unwrap();
        let waited = second.join().unwrap();
        assert!(waited >= Duration::from_millis(250), "waited {waited:?}");
    }
}
