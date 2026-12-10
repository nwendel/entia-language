//! Formatter properties over every conformance source that has no lexical or
//! syntax diagnostics (SPEC.md §8.1, §8.4): formatting is idempotent, keeps the
//! declaration and its members (up to group reordering), and keeps comments.

use entia_syntax::{SyntaxKind, parse_source};
use std::path::{Path, PathBuf};

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("readable") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "entia") {
            out.push(path);
        }
    }
}

/// Debug text of the lowered AST with every `Span { .. }` and
/// `Position { .. }` removed: layout moves those (SPEC.md §8.2).
fn shape(text: &str) -> String {
    let debug = format!("{:?}", parse_source("T.entia", text.as_bytes()).lower());
    strip(&strip(&debug, "Span {"), "Position {")
}

fn strip(debug: &str, marker: &str) -> String {
    let mut out = String::new();
    let mut rest = debug;
    while let Some(i) = rest.find(marker) {
        out.push_str(&rest[..i]);
        let mut depth = 0;
        let mut end = i;
        for (j, c) in rest[i..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = i + j + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

fn comments(text: &str) -> Vec<String> {
    let mut list: Vec<String> = parse_source("T.entia", text.as_bytes())
        .syntax()
        .descendants_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| matches!(t.kind(), SyntaxKind::Comment | SyntaxKind::DocComment))
        .map(|t| t.text().trim_end().to_string())
        .collect();
    list.sort();
    list
}

#[test]
fn formatting_conformance_sources() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let mut files = Vec::new();
    sources(&root, &mut files);
    files.sort();
    let mut formatted_count = 0;
    for path in files {
        let bytes = std::fs::read(&path).expect("readable");
        let parsed = parse_source("T.entia", &bytes);
        let Some(once) = parsed.formatted() else {
            continue;
        };
        formatted_count += 1;
        let text = String::from_utf8(bytes).expect("utf-8 when it parses cleanly");
        // Formatted text has no diagnostics at all: missing commas are added.
        let reparsed = parse_source("T.entia", once.as_bytes());
        assert!(
            reparsed.diagnostics.is_empty(),
            "{} formats to text with errors:\n{once}",
            path.display()
        );
        let twice = reparsed.formatted().expect("clean");
        assert_eq!(once, twice, "not idempotent: {}", path.display());
        assert_eq!(
            shape(&text),
            shape(&once),
            "tree changed: {}",
            path.display()
        );
        assert_eq!(
            comments(&text),
            comments(&once),
            "comments changed: {}",
            path.display()
        );
    }
    assert!(
        formatted_count >= 30,
        "only {formatted_count} sources were formatted"
    );
}

#[test]
fn showcase_is_canonical() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/aggregates/order-showcase/src/Order.aggregate.entia");
    let text = std::fs::read_to_string(path).expect("readable");
    let formatted = parse_source("Order.aggregate.entia", text.as_bytes())
        .formatted()
        .expect("clean");
    assert_eq!(formatted, text);
}
