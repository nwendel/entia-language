//! The `entia` command.
//!
//! - `entia check <dir> [--format json|text]` (SPEC.md §1.2, §10): lexes,
//!   parses and checks every `.entia` file under `<dir>`.
//! - `entia format [--check] <path>...` (SPEC.md §8.1): rewrites files into
//!   the canonical layout, or lists the files that are not canonical.

use entia_diagnostics::{Diagnostic, Report, Verdict};
use entia_syntax::{ParsedFile, parse_source};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str =
    "usage: entia check <dir> [--format json|text]\n       entia format [--check] <path>...";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Json,
    Text,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.split_first() {
        Some((command, rest)) if command == "check" => run_check(rest),
        Some((command, rest)) if command == "format" => run_format(rest),
        Some((command, _)) => Err(format!("unknown command `{command}`\n{USAGE}")),
        None => Err(USAGE.to_string()),
    };
    match result {
        Ok(true) => ExitCode::from(0),
        Ok(false) => ExitCode::from(1),
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}

// ---- check -------------------------------------------------------------

fn run_check(args: &[String]) -> Result<bool, String> {
    let mut dir = None;
    let mut format = Format::Text;
    let mut iter = args.iter();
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
    Ok(report.verdict == Verdict::Accepted)
}

/// The `.entia` files under `dir`, as (relative `/`-separated path, path),
/// in path order (SPEC.md §10.1).
fn source_files(dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let mut files = Vec::new();
    collect(dir, &mut files).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    let mut named: Vec<(String, PathBuf)> = files
        .into_iter()
        .map(|path| {
            let relative = path
                .strip_prefix(dir)
                .expect("collected under dir")
                .components()
                .map(|c| c.as_os_str().to_string_lossy())
                .collect::<Vec<_>>()
                .join("/");
            (relative, path)
        })
        .collect();
    named.sort();
    Ok(named)
}

fn check(dir: &Path) -> Result<Report, String> {
    let mut parsed: Vec<(String, ParsedFile)> = Vec::new();
    for (relative, path) in source_files(dir)? {
        let bytes =
            std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let file = parse_source(&relative, &bytes);
        parsed.push((relative, file));
    }
    let mut diagnostics: Vec<Diagnostic> = Vec::new();
    let lowered: Vec<_> = parsed
        .iter()
        .map(|(relative, file)| {
            diagnostics.extend(file.diagnostics.iter().cloned());
            (relative.as_str(), file.lower())
        })
        .collect();
    let files: Vec<entia_check::File<'_>> = lowered
        .iter()
        .map(|(path, syntax)| entia_check::File { path, syntax })
        .collect();
    diagnostics.extend(entia_check::check(&files));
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

fn print_diagnostic(d: &Diagnostic) {
    let severity = match d.severity {
        entia_diagnostics::Severity::Error => "error",
        entia_diagnostics::Severity::Warning => "warning",
    };
    println!(
        "{}:{}:{}: {severity}[{}] {}",
        d.file, d.span.start.line, d.span.start.column, d.code, d.message
    );
}

fn print_text(report: &Report) {
    for d in &report.diagnostics {
        print_diagnostic(d);
    }
    let verdict = match report.verdict {
        Verdict::Accepted => "accepted",
        Verdict::Rejected => "rejected",
    };
    println!("{verdict}: {} diagnostic(s)", report.diagnostics.len());
}

// ---- format ------------------------------------------------------------

fn run_format(args: &[String]) -> Result<bool, String> {
    let mut check_only = false;
    let mut paths = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--check" => check_only = true,
            _ if arg.starts_with("--") => return Err(USAGE.to_string()),
            _ => paths.push(PathBuf::from(arg)),
        }
    }
    if paths.is_empty() {
        return Err(USAGE.to_string());
    }
    let mut files = Vec::new();
    for path in &paths {
        if path.is_dir() {
            files.extend(source_files(path)?.into_iter().map(|(_, p)| p));
        } else {
            files.push(path.clone());
        }
    }
    let mut ok = true;
    for path in files {
        let shown = path.display().to_string();
        let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {shown}: {e}"))?;
        let parsed = parse_source(&shown, &bytes);
        let Some(formatted) = parsed.formatted() else {
            for d in &parsed.diagnostics {
                print_diagnostic(d);
            }
            println!("not formatted (fix the errors first): {shown}");
            ok = false;
            continue;
        };
        if formatted.as_bytes() == bytes.as_slice() {
            continue;
        }
        if check_only {
            println!("not canonical: {shown}");
            ok = false;
        } else {
            std::fs::write(&path, formatted).map_err(|e| format!("cannot write {shown}: {e}"))?;
            println!("formatted: {shown}");
        }
    }
    Ok(ok)
}
