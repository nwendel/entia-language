//! Runs that break an invariant are re-run (SPEC.md §7.47.1): the proofs
//! find them by reading the actions the way they prove them, which is
//! trusted, so every run an `E0310` of a conformance case shows is written
//! as a command and run by the Lean executor, whose audit must find that
//! invariant broken after the run's last call, and only there.
//!
//! `scripts/check.sh` sets `ENTIA_REF` (the Lean reference program).
//! Without it, only the commands are checked to be ones a program can
//! have.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn cases() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
}

fn entia(args: &[&str]) -> (i32, String, String) {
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

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("scratch dir");
    for entry in std::fs::read_dir(from).expect("readable") {
        let entry = entry.expect("entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("type").is_dir() {
            copy(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).expect("copied");
        }
    }
}

/// Every case under `dir` (at any depth): the folders with a `case.json`.
fn case_dirs(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("readable") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            if path.join("case.json").is_file() {
                out.push(path);
            } else {
                case_dirs(&path, out);
            }
        }
    }
}

#[test]
fn runs_that_break_invariants_break_them_in_the_executor() {
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: the runs are not re-run by the Lean executor");
    }
    let mut dirs = Vec::new();
    case_dirs(&cases(), &mut dirs);
    dirs.sort();
    let mut checked = 0;
    for case in dirs {
        let text = std::fs::read_to_string(case.join("case.json")).expect("case.json");
        // Only cases with an E0310 can have a run; a quick filter first.
        if !text.contains("\"E0310\"") {
            continue;
        }
        let name = case
            .strip_prefix(cases())
            .expect("under conformance")
            .to_string_lossy()
            .replace(['/', '\\'], "-");
        let dir = std::env::temp_dir().join(format!("entia-reach-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        copy(&case.join("src"), &dir);
        let path = dir.to_str().expect("utf-8 path");
        if !dir.join(".entia").exists() {
            assert_eq!(entia(&["library", "add", "standard", path]).0, 0);
        }
        let (_, out, _) = entia(&["check", path, "--format", "json"]);
        let report: serde_json::Value = serde_json::from_str(&out).expect("JSON report");
        let runs: Vec<serde_json::Value> = report["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .filter(|d| d["code"] == "E0310" && d.get("calls").is_some())
            .cloned()
            .collect();
        for (k, d) in runs.iter().enumerate() {
            let calls: Vec<&str> = d["calls"]
                .as_array()
                .expect("calls")
                .iter()
                .map(|c| c["text"].as_str().expect("text"))
                .collect();
            // An argument without a literal (an entity no constructor
            // makes, a list) is shown by its parts: such a run cannot be
            // written as a command.
            let unwritten = d["calls"]
                .as_array()
                .expect("calls")
                .iter()
                .flat_map(|c| c["arguments"].as_array().expect("arguments"))
                .any(|a| {
                    let name = a["name"].as_str().expect("name");
                    // Nor has a number below 0 a literal.
                    let negative = a["value"].as_str().is_some_and(|v| v.starts_with('-'));
                    name.contains('.') || name.starts_with("count(") || negative
                });
            if unwritten {
                continue;
            }
            let command = format!("reproduce{k}");
            let body: String = calls.iter().map(|c| format!("    {c}\n")).collect();
            std::fs::write(
                dir.join(format!("{command}.command.entia")),
                format!("command {command}() {{\n{body}}}\n"),
            )
            .expect("writable");
            checked += 1;
            // What an entity's constructor makes is no step (SPEC.md §12.2).
            let entity = |call: &str| {
                let made = call.split(":= ").nth(1).and_then(|c| c.split('.').next());
                made.is_some_and(|e| dir.join(format!("{e}.entity.entia")).exists())
            };
            let steps = calls.iter().filter(|c| !entity(c)).count();
            let rule = &d["rule"];
            let broken = format!(
                "step {steps}: invariant {} of {} is broken",
                rule["name"].as_str().expect("name"),
                rule["of"].as_str().expect("of")
            );
            // The command is one a program can have: nothing but the
            // invariants is wrong with it.
            let (_, out, _) = entia(&["check", path, "--format", "json"]);
            let again: serde_json::Value = serde_json::from_str(&out).expect("JSON report");
            let other: Vec<&serde_json::Value> = again["diagnostics"]
                .as_array()
                .expect("diagnostics")
                .iter()
                .filter(|d| d["file"].as_str() == Some(&format!("{command}.command.entia")))
                .collect();
            assert!(
                other.is_empty(),
                "{}: the run of {} is not a command a program can have: {other:?}",
                case.display(),
                d["message"]
            );
            let Some(reference) = &reference else {
                continue;
            };
            let (code, run_form, err) = entia(&["core", path]);
            assert_eq!(code, 0, "{}: no run form: {err}", case.display());
            let mut child = Command::new(reference)
                .args(["--audit", "run", &command])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("entia-ref runs");
            {
                use std::io::Write as _;
                let mut stdin = child.stdin.take().expect("stdin");
                let line: String = run_form.split('\n').collect();
                stdin
                    .write_all(format!("{line}\n").as_bytes())
                    .expect("written");
            }
            let output = child.wait_with_output().expect("entia-ref ends");
            let err = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(3),
                "{}: the Lean executor finds nothing wrong with the run of {}: {err}",
                case.display(),
                d["message"]
            );
            let problems: Vec<&str> = err
                .lines()
                .filter(|l| l.contains("invariant") && l.contains("is broken"))
                .collect();
            assert!(
                problems.iter().any(|p| p.ends_with(&broken)),
                "{}: expected `{broken}`, the Lean executor found: {err}",
                case.display()
            );
            // Every invariant held until the last call.
            assert!(
                problems
                    .iter()
                    .all(|p| p.contains(&format!("step {steps}:"))),
                "{}: an invariant broke before the last call: {err}",
                case.display()
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
    eprintln!("{checked} runs re-run");
    assert!(checked >= 5, "only {checked} runs were checked");
}
