//! `entia check <dir> [--format json|text]` (SPEC.md §1.2, §10).
//!
//! E0: lexes every `.entia` file. A file that lexes cleanly gets the
//! placeholder `E0999 not-yet-implemented`, because the parser lands in E1.

use entia_diagnostics::{Code, Diagnostic, Position, Report, Span, Verdict};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: entia check <dir> [--format json|text]";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Json,
    Text,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(report) => {
            if report.verdict == Verdict::Accepted {
                ExitCode::from(0)
            } else {
                ExitCode::from(1)
            }
        }
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}

fn run(args: &[String]) -> Result<Report, String> {
    let (command, rest) = args.split_first().ok_or(USAGE)?;
    if command != "check" {
        return Err(format!("unknown command `{command}`\n{USAGE}"));
    }
    let mut dir = None;
    let mut format = Format::Text;
    let mut iter = rest.iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--format" => {
                format = match iter.next().map(String::as_str) {
                    Some("json") => Format::Json,
                    Some("text") => Format::Text,
                    _ => return Err(USAGE.to_string()),
                }
            }
            _ if dir.is_none() => dir = Some(PathBuf::from(arg)),
            _ => return Err(USAGE.to_string()),
        }
    }
    let dir = dir.ok_or(USAGE)?;
    let report = check(&dir)?;
    match format {
        Format::Json => println!("{}", report.to_json()),
        Format::Text => print_text(&report),
    }
    Ok(report)
}

fn check(dir: &Path) -> Result<Report, String> {
    let mut files = Vec::new();
    collect(dir, &mut files).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    files.sort();
    let mut diagnostics = Vec::new();
    for path in files {
        let bytes =
            std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let relative = path
            .strip_prefix(dir)
            .expect("collected under dir")
            .components()
            .map(|c| c.as_os_str().to_string_lossy())
            .collect::<Vec<_>>()
            .join("/");
        let (_, lexical) = entia_syntax::lex_bytes(&relative, &bytes);
        if lexical.is_empty() {
            let start = Position { line: 1, column: 1 };
            diagnostics.push(Diagnostic::new(
                Code::NotYetImplemented,
                relative,
                Span { start, end: start },
                "parsing and checking land in milestone E1",
            ));
        }
        diagnostics.extend(lexical);
    }
    Ok(Report::new(diagnostics))
}

fn collect(dir: &Path, files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect(&path, files)?;
        } else if path.extension().is_some_and(|e| e == "entia") {
            files.push(path);
        }
    }
    Ok(())
}

fn print_text(report: &Report) {
    for d in &report.diagnostics {
        let severity = serde_json::to_value(d.severity).expect("serializes");
        println!(
            "{}:{}:{}: {}[{}] {}",
            d.file,
            d.span.start.line,
            d.span.start.column,
            severity.as_str().unwrap_or("error"),
            d.code,
            d.message
        );
    }
    let verdict = match report.verdict {
        Verdict::Accepted => "accepted",
        Verdict::Rejected => "rejected",
    };
    println!("{verdict}: {} diagnostic(s)", report.diagnostics.len());
}
