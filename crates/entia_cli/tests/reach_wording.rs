//! What the messages of SPEC.md §7.47.3 and §7.47.4 say: a run longer
//! than the search shows, no run of any length, and "the proofs found no
//! run" (never "no run") when a search was not complete.

use std::path::{Path, PathBuf};
use std::process::Command;

fn case(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance")
        .join(name)
        .join("src")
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

/// The messages of the diagnostics of a case, by file.
fn messages(name: &str) -> Vec<(String, String)> {
    let dir = std::env::temp_dir().join(format!(
        "entia-wording-{}-{}",
        name.replace('/', "-"),
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    copy(&case(name), &dir);
    let path = dir.to_str().expect("utf-8 path");
    let entia = env!("CARGO_BIN_EXE_entia");
    if !dir.join(".entia").exists() {
        let added = Command::new(entia)
            .args(["library", "add", "standard", path])
            .output()
            .expect("entia runs");
        assert!(added.status.success());
    }
    let output = Command::new(entia)
        .args(["check", path, "--format", "json"])
        .output()
        .expect("entia runs");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    let _ = std::fs::remove_dir_all(&dir);
    report["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .map(|d| {
            (
                d["file"].as_str().expect("file").to_string(),
                d["message"].as_str().expect("message").to_string(),
            )
        })
        .collect()
}

fn message(name: &str, file: &str) -> String {
    messages(name)
        .into_iter()
        .find(|(f, _)| f == file)
        .unwrap_or_else(|| panic!("{name}: no diagnostic in {file}"))
        .1
}

#[test]
fn a_run_longer_than_the_search_is_said_to_be_longer() {
    let m = message("invariants/reach-run-too-long", "Counter.bump.action.entia");
    assert!(
        m.contains("gets there, but it is longer than 14 calls"),
        "{m}"
    );
}

#[test]
fn no_run_of_any_length_is_said_when_the_solver_shows_it() {
    let m = message("invariants/reach-never", "Pair.finish.action.entia");
    assert!(m.contains("no run of any length"), "{m}");
}

#[test]
fn a_search_that_left_calls_out_never_says_no_run() {
    // A constructor given a list of entities is left out of the runs, of
    // an aggregate's invariant and of an entity's.
    for (name, file) in [
        ("invariants/reach-list-argument", "Order.ship.action.entia"),
        (
            "entities/data-invariants-broken",
            "Order.changeQuantity.action.entia",
        ),
        (
            "entities/data-invariants-broken",
            "Order.weighParcel.action.entia",
        ),
    ] {
        let m = message(name, file);
        assert!(m.contains("the proofs found no run"), "{name}: {m}");
        assert!(!m.contains("no run of any length"), "{name}: {m}");
        assert!(!m.contains("; no run"), "{name}: {m}");
    }
}
