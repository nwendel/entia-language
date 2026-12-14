//! Shared by the differential tests: their generated programs get the
//! imports they need from the `fix` of `E0262 not-imported` and `E0263
//! unused-import` (SPEC.md §1.5.4, §10.1). The `entia` tool applies no
//! fixes itself.

use std::path::Path;
use std::process::Command;

/// A 1-based line and column.
type At = (u64, u64);

/// One edit of a fix: start, end and the new text.
type Edit = (At, At, String);

/// Byte offset of a 1-based line/column position (columns count scalar values).
fn offset(text: &str, line: u64, column: u64) -> usize {
    let (mut l, mut c) = (1, 1);
    for (i, ch) in text.char_indices() {
        if l == line && c == column {
            return i;
        }
        if ch == '\n' {
            l += 1;
            c = 1;
        } else {
            c += 1;
        }
    }
    text.len()
}

/// Runs `entia check --format json` on `dir` and applies the import fixes
/// it reports.
pub fn add_imports(dir: &Path) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args([
            "check",
            dir.to_str().expect("utf-8 path"),
            "--format",
            "json",
        ])
        .output()
        .expect("runs");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    let mut edits: std::collections::BTreeMap<String, Vec<Edit>> = Default::default();
    for d in report["diagnostics"].as_array().expect("diagnostics") {
        if !matches!(d["code"].as_str(), Some("E0262" | "E0263")) {
            continue;
        }
        let Some(fix) = d.get("fix") else { continue };
        let file = d["file"].as_str().expect("file").to_string();
        for e in fix["edits"].as_array().expect("edits") {
            let at = |p: &serde_json::Value| {
                (
                    p["line"].as_u64().expect("line"),
                    p["column"].as_u64().expect("column"),
                )
            };
            edits.entry(file.clone()).or_default().push((
                at(&e["span"]["start"]),
                at(&e["span"]["end"]),
                e["text"].as_str().expect("text").to_string(),
            ));
        }
    }
    for (file, mut list) in edits {
        let path = dir.join(&file);
        let mut text = std::fs::read_to_string(&path).expect("readable");
        // Later edits first, so earlier offsets stay valid.
        list.sort_by_key(|e| std::cmp::Reverse(e.0));
        for (start, end, new) in list {
            let s = offset(&text, start.0, start.1);
            let e = offset(&text, end.0, end.1);
            text.replace_range(s..e, &new);
        }
        std::fs::write(&path, text).expect("writable");
    }
}

/// `f` on every item, a few at a time (one per processor); the results come
/// back in the items' order, so a report does not depend on timing. Each
/// `entia` run is a separate process, so the runs cannot affect each other.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results: Vec<std::sync::Mutex<Option<R>>> =
        items.iter().map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs.min(items.len()) {
            scope.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(item) = items.get(k) else { break };
                    let result = f(item);
                    *results[k].lock().expect("not poisoned") = Some(result);
                }
            });
        }
    });
    results
        .into_iter()
        .map(|r| {
            r.into_inner()
                .expect("not poisoned")
                .expect("every item ran")
        })
        .collect()
}
