//! Differential test of stores (SPEC.md §7.28, §7.37): every accepted
//! conformance case whose commands use a store is run with a `db.json` that
//! was changed at random (values, members, types, order, repeated
//! identities), on WebAssembly (`entia run`) and, when `ENTIA_REF` names the
//! Lean reference program, by the Lean executor; what they print, the exit
//! codes and the bytes of `db.json` afterwards must be identical. A run that
//! failed leaves the file as it was.
//!
//! `ENTIA_STORE_ROUNDS` sets how many changed files each case gets
//! (default 3).

use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[path = "common/parallel.rs"]
mod parallel;

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
    }

    fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T {
        &from[self.below(from.len())]
    }
}

/// What a file edited by hand may hold in any place.
fn anything() -> Vec<Value> {
    vec![
        json!(null),
        json!(true),
        json!(0),
        json!(-1),
        json!(7),
        json!(i64::MAX),
        json!(9_223_372_036_854_775_808_u64),
        json!(1.5),
        json!(""),
        json!(" "),
        json!("A-1"),
        json!("x\ny \"é😀\u{1}\\"),
        json!("2026-02-30"),
        json!("2026-02-28"),
        json!("2026-01-01T00:00:00.50Z"),
        json!("12.50"),
        json!("Open"),
        json!([]),
        json!({}),
        json!([1]),
        json!({"state": "Open"}),
        json!({"state": 3}),
        json!({"A": 1, "B": 2}),
    ]
}

/// The JSON pointers of everything in `value` but itself.
fn places(value: &Value, at: &str, into: &mut Vec<String>) {
    let mut inside = |key: String, item: &Value| {
        let key = key.replace('~', "~0").replace('/', "~1");
        let place = format!("{at}/{key}");
        places(item, &place, into);
        into.push(place);
    };
    match value {
        Value::Array(items) => {
            for (k, item) in items.iter().enumerate() {
                inside(k.to_string(), item);
            }
        }
        Value::Object(members) => {
            for (key, item) in members {
                inside(key.clone(), item);
            }
        }
        _ => {}
    }
}

/// Changes one place of the file.
fn change(rng: &mut Rng, file: &mut Value) {
    let mut all = Vec::new();
    places(file, "", &mut all);
    if all.is_empty() {
        *file = json!({"Order": [rng.pick(&anything()).clone()]});
        return;
    }
    let place = rng.pick(&all).clone();
    let (outer, key) = place.rsplit_once('/').expect("a place in something");
    let key = key.replace("~1", "/").replace("~0", "~");
    let other = file.pointer(rng.pick(&all)).expect("a place").clone();
    let old = file.pointer(&place).expect("a place").clone();
    let kind = rng.below(10);
    if kind < 4 {
        // Another value, often of the same form.
        let mut junk = anything();
        let form = std::mem::discriminant(&old);
        if rng.below(2) == 0 && junk.iter().any(|j| std::mem::discriminant(j) == form) {
            junk.retain(|j| std::mem::discriminant(j) == form);
        }
        *file.pointer_mut(&place).expect("a place") = rng.pick(&junk).clone();
        return;
    }
    if kind < 6 {
        *file.pointer_mut(&place).expect("a place") = other;
        return;
    }
    match file.pointer_mut(outer).expect("a place") {
        Value::Array(items) => {
            let at: usize = key.parse().expect("an index");
            match kind {
                6 => drop(items.remove(at)),
                7 | 8 => items.push(old),
                _ => items.reverse(),
            }
        }
        Value::Object(members) => match kind {
            6 | 7 => drop(members.remove(&key)),
            8 => {
                let names = ["more", "state", "Order/id", "Order/number", "a/b/c"];
                members.insert(rng.pick(&names).to_string(), other);
            }
            _ => {
                // The same members in another order.
                let first = members.remove(&key).expect("a member");
                members.insert(key, first);
            }
        },
        _ => unreachable!("a place in something"),
    }
}

/// What a run did: the output, the exit code, what it wrote to stderr when it
/// did not run, and the file.
type Outcome = (String, i32, String, Option<Vec<u8>>);

fn run(before: &[&str], dir: &Path, run: &Value) -> Outcome {
    use std::io::Write;
    let given = run["arguments"].as_array().cloned().unwrap_or_default();
    let mut child = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(before)
        .arg("run")
        .arg(dir)
        .arg(run["command"].as_str().expect("a command"))
        .args(["--trace", "--compact"])
        .args(given.iter().map(|a| a.as_str().expect("a text")))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("runs");
    let mut input = child.stdin.take().expect("piped");
    // A command that reads less than this closes it early.
    let _ = input.write_all(run["stdin"].as_str().unwrap_or_default().as_bytes());
    drop(input);
    let output = child.wait_with_output().expect("runs");
    let code = output.status.code().unwrap_or(-1);
    let errors = String::from_utf8_lossy(&output.stderr).into_owned();
    (
        String::from_utf8_lossy(&output.stdout).into_owned(),
        code,
        if code > 1 { errors } else { String::new() },
        std::fs::read(dir.join("db.json")).ok(),
    )
}

/// The accepted cases below `dir` whose program uses a store, with their
/// runs.
fn cases(dir: &Path, into: &mut Vec<(PathBuf, Vec<Value>)>) {
    let Ok(text) = std::fs::read_to_string(dir.join("case.json")) else {
        let entries = std::fs::read_dir(dir).expect("a folder of cases");
        let mut below: Vec<PathBuf> = entries.map(|e| e.expect("readable").path()).collect();
        below.sort();
        for path in below.iter().filter(|p| p.is_dir()) {
            cases(path, into);
        }
        return;
    };
    let case: Value = serde_json::from_str(&text).expect("a case");
    let runs = case["run"].as_array().cloned().unwrap_or_default();
    let imports = std::fs::read_to_string(dir.join("src/imports.entia")).unwrap_or_default();
    let uses = imports.contains("effect FileDb");
    if case["verdict"] == "accepted" && !runs.is_empty() && uses {
        into.push((dir.to_path_buf(), runs));
    }
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a folder");
    for entry in std::fs::read_dir(from).expect("a folder") {
        let entry = entry.expect("readable").path();
        let target = to.join(entry.file_name().expect("a name"));
        if entry.is_dir() {
            copy(&entry, &target);
        } else {
            std::fs::copy(&entry, &target).expect("copies");
        }
    }
}

#[test]
fn stores_agree_on_any_file() {
    let rounds: usize = (std::env::var("ENTIA_STORE_ROUNDS").ok())
        .and_then(|n| n.parse().ok())
        .unwrap_or(3);
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean executor");
    }
    let mut found = Vec::new();
    let suite = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    cases(&suite, &mut found);
    assert!(found.len() > 20, "{} cases with a store", found.len());
    let found: Vec<_> = found.into_iter().enumerate().collect();
    let scratch = std::env::temp_dir().join(format!("entia-stores-{}", std::process::id()));
    let broken = parallel::in_parallel(&found, |(k, (case, runs))| {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ (*k as u64 + 1));
        let dir = scratch.join(k.to_string());
        copy(&case.join("src"), &dir);
        let file = dir.join("db.json");
        // The files the case itself starts with and ends with.
        let mut files: Vec<Value> = std::fs::read(&file)
            .ok()
            .and_then(|bytes| serde_json::from_slice(&bytes).ok())
            .into_iter()
            .collect();
        files.extend(runs.iter().filter_map(|run| run.get("db").cloned()));
        files.retain(Value::is_object);
        files.push(json!({"Order": [{}]}));
        let mut broken = 0;
        for _ in 0..rounds {
            let mut changed = rng.pick(&files).clone();
            for _ in 0..1 + rng.below(3) {
                change(&mut rng, &mut changed);
            }
            let given = changed.to_string();
            let this = rng.pick(runs);
            let with = |before: &[&str]| {
                std::fs::write(&file, &given).expect("writable");
                run(before, &dir, this)
            };
            let compiled = with(&[]);
            let what = format!("{}, {this}, on {given}", case.display());
            assert!(compiled.1 <= 1, "{what}: {compiled:?}");
            if compiled.1 == 1 {
                let kept = compiled.3.as_deref();
                assert_eq!(kept, Some(given.as_bytes()), "{what}: a failed run");
            }
            broken += usize::from(compiled.0.contains("\"Broken"));
            if let Some(reference) = &reference {
                let lean = with(&["--audit", "--executor", reference]);
                assert_eq!(compiled, lean, "{what}: WebAssembly, then Lean");
            }
        }
        broken
    });
    let _ = std::fs::remove_dir_all(&scratch);
    let broken: usize = broken.iter().sum();
    // Neither only files that no store has, nor only those that one does.
    assert!(broken * 10 > found.len() * rounds, "{broken} broken files");
    assert!(broken < found.len() * rounds, "{broken} broken files");
}
