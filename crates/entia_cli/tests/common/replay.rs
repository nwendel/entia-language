//! Replaying the runs that errors show (SPEC.md §7.47.1). The solver's
//! reading of a program is trusted, so a run that a test finds in an error is
//! written as a command and run by the Lean executor, whose audit must find
//! the rule broken after the run's last call, and only there.

use serde_json::Value;
use std::collections::BTreeSet;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

/// `entia` with these arguments: its exit code and what it writes.
pub fn entia(args: &[&str]) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .output()
        .expect("entia runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// The report of `entia check` on a program.
pub fn check(path: &str) -> Value {
    let (_, out, err) = entia(&["check", path, "--format", "json"]);
    serde_json::from_str(&out).unwrap_or_else(|e| panic!("{path}: {e}: {out}{err}"))
}

fn list(value: &Value) -> &[Value] {
    value.as_array().map(Vec::as_slice).unwrap_or_default()
}

/// The names of a program's files, in every folder but the libraries'.
fn files(dir: &Path, out: &mut Vec<String>) {
    for entry in std::fs::read_dir(dir).expect("readable") {
        let path = entry.expect("entry").path();
        let name = path.file_name().expect("a name").to_string_lossy();
        if !path.is_dir() {
            out.push(name.into_owned());
        } else if name != ".entia" {
            files(&path, out);
        }
    }
}

/// The names a run has for what no constructor makes: those of the
/// aggregates and entities without one, which no command can make.
fn unmade(files: &[String]) -> BTreeSet<String> {
    let owner = |f: &String| f.split('.').next().unwrap_or("").to_string();
    let of = |suffix: &str| -> BTreeSet<String> {
        (files.iter().filter(|f| f.ends_with(suffix)))
            .map(owner)
            .collect()
    };
    let made = of(".constructor.entia");
    let mut out = of(".aggregate.entia");
    out.extend(of(".entity.entia"));
    (out.difference(&made))
        .map(|name| name[..1].to_lowercase() + &name[1..])
        .collect()
}

/// Whether a call uses one of `names`, a number after it or not, outside its
/// texts.
fn uses(call: &str, names: &BTreeSet<String>) -> bool {
    (call.split('"').step_by(2))
        .flat_map(|code| code.split(|c: char| !c.is_alphanumeric()))
        .any(|word| names.contains(word.trim_end_matches(|c: char| c.is_ascii_digit())))
}

/// Runs every run that `report` shows of the program in `dir`: as a command
/// that the build must accept, and with `reference` by the Lean executor.
/// Gives how many there were; one that uses what no constructor makes, or a
/// value shown by its parts, cannot be written as a command and is not
/// counted.
pub fn replay(dir: &Path, report: &Value, reference: Option<&str>) -> usize {
    let path = dir.to_str().expect("utf-8 path");
    let mut names = Vec::new();
    files(dir, &mut names);
    let unmade = unmade(&names);
    let mut replayed = 0;
    for (k, d) in list(&report["diagnostics"]).iter().enumerate() {
        let calls: Vec<&str> = (list(&d["calls"]).iter())
            .map(|c| c["text"].as_str().expect("text"))
            .collect();
        let by_parts = (list(&d["calls"]).iter())
            .flat_map(|c| list(&c["arguments"]))
            .filter_map(|a| a["name"].as_str())
            .any(|name| name.contains('.') || name.starts_with("count("));
        if calls.is_empty() || by_parts || calls.iter().any(|c| uses(c, &unmade)) {
            continue;
        }
        let shown = format!("{path}: the run {calls:?} of {}", d["message"]);
        let command = format!("reproduce{k}");
        let file = format!("{command}.command.entia");
        let body: String = calls.iter().map(|c| format!("    {c}\n")).collect();
        std::fs::write(
            dir.join(&file),
            format!("command {command}() {{\n{body}}}\n"),
        )
        .expect("writable");
        replayed += 1;
        // What an entity's constructor makes is no step (SPEC.md §12.2).
        let entity = |call: &&&str| {
            let made = call.split(":= ").nth(1).and_then(|c| c.split('.').next());
            made.is_some_and(|e| names.contains(&format!("{e}.entity.entia")))
        };
        let steps = calls.len() - calls.iter().filter(entity).count();
        // The command is one a program can have: nothing but the rules is
        // wrong with it.
        let again = check(path);
        let other: Vec<&Value> = (list(&again["diagnostics"]).iter())
            .filter(|d| d["file"].as_str().is_some_and(|f| f.ends_with(&file)))
            .collect();
        assert!(
            other.is_empty(),
            "{shown} is not a command a program can have: {other:?}"
        );
        if let Some(reference) = reference {
            let rule = &d["rule"];
            let broken = format!(
                "invariant {} of {} is broken",
                rule["name"].as_str().expect("name"),
                rule["of"].as_str().expect("of")
            );
            let problems = problems(path, &command, reference);
            let at = format!("step {steps}: ");
            assert!(
                (problems.iter()).any(|p| p.contains(&at) && p.ends_with(&broken)),
                "{shown}: expected `{at}{broken}`, the Lean executor found {problems:?}"
            );
            // Every invariant held until the last call.
            assert!(
                problems.iter().all(|p| p.contains(&at)),
                "{shown}: something was wrong before the last call: {problems:?}"
            );
        }
        std::fs::remove_file(dir.join(&file)).expect("removable");
    }
    replayed
}

/// What the audit of the Lean executor finds wrong with a run of a command.
fn problems(path: &str, command: &str, reference: &str) -> Vec<String> {
    let (code, run_form, err) = entia(&["core", path]);
    assert_eq!(code, 0, "{path}: no run form: {err}");
    let mut child = Command::new(reference)
        .args(["--audit", "run", command])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("entia-ref runs");
    let line: String = run_form.split('\n').collect();
    let mut stdin = child.stdin.take().expect("stdin");
    stdin
        .write_all(format!("{line}\n").as_bytes())
        .expect("written");
    drop(stdin);
    let output = child.wait_with_output().expect("entia-ref ends");
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(3),
        "{path}: the Lean executor finds nothing wrong with `{command}`: {err}"
    );
    err.lines().map(str::to_string).collect()
}
