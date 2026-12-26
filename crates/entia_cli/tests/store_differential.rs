//! Differential test of stores (SPEC.md §7.28, §7.37): every accepted
//! conformance case whose commands use a store is run with a `db.json` that
//! was changed at random (values, members, types, order, repeated
//! identities, and the text itself: digits, escapes, bytes, depth), on WebAssembly (`entia run`) and, when `ENTIA_REF` names the
//! Lean reference program, by the Lean executor; what they print, the exit
//! codes and the bytes of `db.json` afterwards must be identical. A run that
//! failed leaves the file as it was.
//!
//! `ENTIA_STORE_ROUNDS` sets how many changed files each case gets
//! (default 3).

use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

mod common;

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

/// `value` as a text that no JSON writer gives: other digits, escapes, blanks
/// and bytes, too deep, or no JSON at all.
fn text(rng: &mut Rng, value: &Value) -> Vec<u8> {
    let mut text = value.to_string().into_bytes();
    let at = rng.below(text.len() + 1);
    let digit = (0..text.len()).find(|&k| text[(at + k) % text.len()].is_ascii_digit());
    let letter = (0..text.len()).find(|&k| text[(at + k) % text.len()].is_ascii_lowercase());
    let numbers = [
        "1.50",
        "1E400",
        "1e+3",
        "-0",
        "01",
        "99999999999999999999999",
        "-9223372036854775808",
    ];
    let escapes = [
        "\\u0008",
        "\\b",
        "\\f",
        "\\/",
        "\\u00e9",
        "\\uD83D\\uDE00",
        "\\ud800",
        "\\x",
        "\u{7f}",
    ];
    let deep = |n: usize| "[".repeat(n) + &"]".repeat(n);
    let junk = [
        "{", "}", "[", "]", ",", ":", "\"", "\\", " ", "\n", "0", "-", "e", ".",
    ];
    let len = text.len();
    match rng.below(12) {
        0..5 => {
            // Over a digit.
            let new = match rng.below(8) {
                0 => deep(120 + rng.below(12)),
                _ => rng.pick(&numbers).to_string(),
            };
            if let Some(k) = digit {
                let k = (at + k) % len;
                text.splice(k..=k, new.into_bytes());
            }
        }
        5..8 => {
            if let Some(k) = letter {
                let k = (at + k) % len;
                text.splice(k..=k, rng.pick(&escapes).bytes());
            }
        }
        8 => drop(text.splice(at..at, rng.pick(&junk).bytes())),
        9 => text.truncate(at),
        10 => drop(text.splice(at..at, [0xff])),
        _ => drop(text.splice(0..0, "\u{feff}".bytes())),
    }
    text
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
    let broken = common::in_parallel(&found, |(k, (case, runs))| {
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
            if rng.below(3) == 0 {
                let other = r#"{"n": [1.50, 1E+30, -0, 9223372036854775808], "b": "\b"}"#;
                let other: Value = serde_json::from_str(other).expect("JSON");
                changed["Elsewhere"] = json!([other]);
            }
            let given = match rng.below(2) {
                0 => changed.to_string().into_bytes(),
                _ => text(&mut rng, &changed),
            };
            let this = rng.pick(runs);
            let with = |before: &[&str]| {
                std::fs::write(&file, &given).expect("writable");
                run(before, &dir, this)
            };
            let compiled = with(&[]);
            let shown = String::from_utf8_lossy(&given);
            let what = format!("{}, {this}, on {shown}", case.display());
            assert!(compiled.1 <= 1, "{what}: {compiled:?}");
            if compiled.1 == 1 {
                let kept = compiled.3.as_deref();
                assert_eq!(kept, Some(&given[..]), "{what}: a failed run");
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

/// A program in a folder of its own.
fn program(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("entia-stores-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a folder");
    for (file, text) in files {
        std::fs::write(dir.join(file), text).expect("writable");
    }
    common::add_imports(&dir);
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .arg("check")
        .arg(&dir)
        .output()
        .expect("runs");
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{said}");
    dir
}

const MEMO: (&str, &str) = (
    "Memo.aggregate.entia",
    r#"aggregate Memo {
    generated identity id: Int
    text: String

    invariants {
        some: text /= ""
    }
}
"#,
);

const WRITE: (&str, &str) = (
    "Memo.write.constructor.entia",
    r#"constructor Memo.write(id: Identity<Memo>, text: String) {
    requires {
        some: text /= ""
    }

    return Memo {
        id := id
        text := text
    }
}
"#,
);

/// SPEC.md §7.28.6, §7.33.5: a type the command does not use stays as it is
/// written, and what is new is written as §12.4 says.
#[test]
fn the_file_is_written_as_the_specification_says() {
    let add = r#"command add(id: Identity<Memo>, text: String) {
    uses {
        FileDb
    }

    if text /= "" {
        FileDb.insert(Memo.write(id, text))
    }
}
"#;
    let dir = program("written", &[MEMO, WRITE, ("add.command.entia", add)]);
    let given = r#"{"Order": [{"n": 99999999999999999999999, "b": [1.50, 1E+3, -0]}]}"#;
    let expected = r#"{
  "Order": [
    {
      "n": 99999999999999999999999,
      "b": [
        1.50,
        1E+3,
        -0
      ]
    }
  ],
  "Memo": [
    {
      "id": 1,
      "text": "\u0008\u000c\n\"é"
    }
  ]
}
"#;
    let this = json!({"command": "add", "arguments": ["1", "\u{8}\u{c}\n\"é"]});
    let reference = std::env::var("ENTIA_REF").ok();
    let lean = reference.as_deref().map(|r| ["--audit", "--executor", r]);
    let all = [Some(&[][..]), lean.as_ref().map(|l| &l[..])];
    for before in all.into_iter().flatten() {
        std::fs::write(dir.join("db.json"), given).expect("writable");
        let (_, code, errors, file) = run(before, &dir, &this);
        assert_eq!(code, 0, "{errors}");
        let file = file.expect("a file");
        assert_eq!(String::from_utf8_lossy(&file), expected, "{before:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// SPEC.md §12.7: the audit of the reference sees whatever a store is given
/// and `withIdentity` gives, also of an aggregate that no step made. No
/// accepted program breaks an invariant, so the run form here says one that
/// is false.
#[test]
fn the_audit_sees_what_a_store_is_given() {
    let Ok(reference) = std::env::var("ENTIA_REF") else {
        return eprintln!("ENTIA_REF not set: skipping the audit of the reference");
    };
    let draft = r#"constructor Memo.draft(text: String) {
    requires {
        some: text /= ""
    }

    return Unidentified<Memo> {
        text := text
    }
}
"#;
    let whole = "function memos(): List<Memo> {\n    return [Memo.write(1, \"a\")]\n}\n";
    let drafts =
        "function drafts(): List<Unidentified<Memo>> {\n    return [Memo.draft(\"a\")]\n}\n";
    let command = |name: &str, list: &str, body: &str| {
        format!(
            "command {name}() {{\n    uses {{\n        FileDb\n    }}\n\n    for each memo in \
             {list}() {{\n        {body}\n    }}\n}}\n"
        )
    };
    let dir = program(
        "audited",
        &[
            MEMO,
            WRITE,
            ("Memo.draft.constructor.entia", draft),
            ("memos.function.entia", whole),
            ("drafts.function.entia", drafts),
            (
                "whole.command.entia",
                &command("whole", "memos", "FileDb.insert(memo)"),
            ),
            (
                "numbered.command.entia",
                &command("numbered", "drafts", "let kept := FileDb.insert(memo)"),
            ),
            (
                "named.command.entia",
                &command("named", "drafts", "FileDb.insert(withIdentity(memo, 1))"),
            ),
        ],
    );
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .arg("core")
        .arg(&dir)
        .output()
        .expect("runs");
    let mut core: Value = serde_json::from_slice(&output.stdout).expect("the run form");
    let audit = |core: &Value, name: &str| {
        let _ = std::fs::remove_file(dir.join("db.json"));
        let mut child = Command::new(&reference)
            .args(["--audit", "run", name, "--folder"])
            .arg(&dir)
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("runs");
        use std::io::Write;
        let mut input = child.stdin.take().expect("piped");
        writeln!(input, "{core}").expect("reads the run form");
        drop(input);
        let output = child.wait_with_output().expect("runs");
        let said = String::from_utf8_lossy(&output.stderr).into_owned();
        (output.status.code(), said)
    };
    let names = ["whole", "numbered", "named"];
    for name in names {
        assert_eq!(audit(&core, name), (Some(0), String::new()), "{name}");
    }
    core["bodies"][0]["invariants"][0]["expr"] = json!({"bool": false});
    for name in names {
        let (code, said) = audit(&core, name);
        assert_eq!(code, Some(3), "{name}: {said}");
        assert!(said.contains("invariant some of Memo is broken"), "{said}");
    }
    // A command that uses a store its `uses` block does not name.
    core["bodies"][0]["invariants"][0]["expr"] = json!({"bool": true});
    core["commands"][0]["uses"] = json!([]);
    let (code, said) = audit(&core, "whole");
    assert_eq!(code, Some(3), "{said}");
    assert!(said.contains("`uses` block does not name"), "{said}");
    let _ = std::fs::remove_dir_all(&dir);
}
