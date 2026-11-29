//! End-to-end checks of the `entia` command line (SPEC.md §8.1, §10.2).

use std::path::PathBuf;
use std::process::Command;

fn entia(args: &[&str]) -> (i32, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .output()
        .expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
    )
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("entia-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch dir");
    dir
}

#[test]
fn usage_errors_exit_2() {
    assert_eq!(entia(&[]).0, 2);
    assert_eq!(entia(&["build"]).0, 2);
    assert_eq!(entia(&["format"]).0, 2);
}

#[test]
fn check_reports_json_and_exit_code() {
    let dir = scratch("check");
    std::fs::write(
        dir.join("Money.entia"),
        "value Money {\n    amount: Decimel,\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["check", dir.to_str().unwrap(), "--format", "json"]);
    assert_eq!(code, 1);
    assert!(out.contains("\"code\": \"E0201\""), "{out}");
    assert!(out.contains("\"text\": \"Decimal\""), "{out}");
    std::fs::write(
        dir.join("Money.entia"),
        "value Money {\n    amount: Decimal,\n}\n",
    )
    .unwrap();
    assert_eq!(entia(&["check", dir.to_str().unwrap()]).0, 0);
}

#[test]
fn format_rewrites_and_check_mode_detects() {
    let dir = scratch("format");
    let file = dir.join("Money.entia");
    std::fs::write(&file, "value Money{amount:Decimal,}").unwrap();
    let path = dir.to_str().unwrap();
    assert_eq!(entia(&["format", "--check", path]).0, 1);
    assert_eq!(entia(&["format", path]).0, 0);
    assert_eq!(
        std::fs::read_to_string(&file).unwrap(),
        "value Money {\n    amount: Decimal,\n}\n"
    );
    assert_eq!(entia(&["format", "--check", path]).0, 0);
    std::fs::write(&file, "value Money { amount Decimal, }").unwrap();
    let (code, out) = entia(&["format", path]);
    assert_eq!(code, 1);
    assert!(out.contains("E0100"), "{out}");
}

#[test]
fn check_reports_counterexample_and_core_exports_ir() {
    let dir = scratch("states");
    std::fs::write(
        dir.join("Task.entia"),
        "entity Task {\n    lifecycle: state { Open {}, Done {}, },\n    transitions {\n        lifecycle: Open -> Done,\n    },\n    invariant staysOpen { lifecycle is Open, },\n}\n",
    )
    .unwrap();
    let path = dir.to_str().unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0300]"), "{out}");
    assert!(out.contains("    lifecycle: Open -> Done"), "{out}");
    let (code, out) = entia(&["core", path]);
    assert_eq!(code, 0);
    let ir: serde_json::Value = serde_json::from_str(&out).expect("Core IR is JSON");
    assert_eq!(ir["entities"][0]["transitions"][0]["guard"]["lit"], true);
    assert_eq!(ir["entities"][0]["invariants"][0]["expr"]["is"][1][0], 0);
    assert_eq!(entia(&["--model-checker"]).0, 2);
    let (code, _) = entia(&["--model-checker", "/nonexistent/checker", "check", path]);
    assert_eq!(code, 2);
}
