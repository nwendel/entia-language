//! Every run that an `E0300` or an `E0310` of a conformance case shows is run
//! again by the Lean executor, which must find that rule broken after the
//! run's last call, and only there (SPEC.md §7.47.1).
//!
//! `scripts/check.sh` sets `ENTIA_REF` (the Lean reference program).
//! Without it, only the commands are checked to be ones a program can
//! have.

#[path = "common/parallel.rs"]
mod parallel;
#[path = "common/replay.rs"]
mod replay;

use std::path::{Path, PathBuf};

fn cases() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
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
fn runs_that_break_rules_break_them_in_the_executor() {
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: the runs are not re-run by the Lean executor");
    }
    let mut dirs = Vec::new();
    case_dirs(&cases(), &mut dirs);
    dirs.sort();
    // Only a rule that breaks has a run.
    dirs.retain(|case| {
        let text = std::fs::read_to_string(case.join("case.json")).expect("case.json");
        text.contains("\"E0310\"") || text.contains("\"E0300\"")
    });
    let replayed: usize = parallel::in_parallel(&dirs, |case| {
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
            assert_eq!(replay::entia(&["library", "add", "standard", path]).0, 0);
        }
        let replayed = replay::replay(&dir, &replay::check(path), reference.as_deref());
        let _ = std::fs::remove_dir_all(&dir);
        replayed
    })
    .into_iter()
    .sum();
    eprintln!("{replayed} runs re-run");
    assert!(replayed >= 50, "only {replayed} runs were checked");
}
