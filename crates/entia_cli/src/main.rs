//! The `entia` command. Every `<dir>` is optional and defaults to the
//! current folder (SPEC.md §1.2).
//!
//! - `entia check [<dir>] [--format json|text]` (SPEC.md §1.2, §10): lexes,
//!   parses and checks every `.entia` file under `<dir>`.
//! - `entia format [--check] <path>...` (SPEC.md §8.1): rewrites files into
//!   the canonical layout, or lists the files that are not canonical.
//! - `entia fix <dir>` (SPEC.md §10.4): applies the `E0220` migration fixes
//!   that turn `transitions` blocks into action files.
//! - `entia core <dir>` (SPEC.md §11.1): prints the Core IR of an accepted
//!   program as JSON.
//! - `entia --model-checker "<command>" check ...` (SPEC.md §11.1): runs the
//!   state checks of §7.8–§7.9 with an external model checker instead of the
//!   built-in one (the conformance suite uses this to run the Lean reference).
//! - `entia build [<dir>]` and `entia run [<dir>] [<command>]` (SPEC.md
//!   §12.1): compile an accepted program to WebAssembly and run a command;
//!   `entia run` without a command lists the program's commands.
//! - `entia --executor "<command>" run ...` (SPEC.md §12.7): runs the command
//!   with an external executor of the run form instead of the compiled
//!   module (the conformance suite uses this to run the Lean reference).

use entia_diagnostics::{Diagnostic, Report, Verdict};
use entia_syntax::{ParsedFile, parse_source};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: entia check [<dir>] [--format json|text]\n       entia run [<dir>] [<command>] [--trace] [--compact]\n       entia build [<dir>] [-o <file.wasm>]\n       entia format [--check] [<path>...]\n       entia fix [<dir>]\n       entia new <folder>\n       entia library add|update standard [<dir>]\n       entia core [<dir>] [--run]\n       entia help | --version\n<dir> defaults to the current folder. Before the command: [--audit] [--model-checker \"<cmd>\"] [--executor \"<cmd>\"]";

const HELP: &str = "entia: the Entia developer tool\n\n  entia check            check the program in the current folder\n  entia run              list the commands you can run\n  entia run <command>    run a command and print the result as JSON\n  entia build            write <folder>.wasm, the WebAssembly module\n  entia format           put every .entia file in the canonical layout\n  entia new <folder>     start a program, with the standard library\n  entia library update standard   replace the standard library with this entia's\n\nEvery command also takes a folder: `entia run examples/orders shipOrder`.\n";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Json,
    Text,
}

/// Which implementation runs the state checks (SPEC.md §7.8–§7.9).
enum ModelChecker {
    BuiltIn,
    External(Vec<String>),
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut model_checker = ModelChecker::BuiltIn;
    let mut executor: Option<Vec<String>> = None;
    let mut audit = false;
    if args.first().is_some_and(|a| a == "--audit") {
        audit = true;
        args.remove(0);
    }
    while args
        .first()
        .is_some_and(|a| a == "--model-checker" || a == "--executor")
    {
        let command: Vec<String> = match args.get(1) {
            Some(command) => command.split_whitespace().map(String::from).collect(),
            None => Vec::new(),
        };
        if command.is_empty() {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
        if args[0] == "--executor" {
            executor = Some(command);
            if audit {
                // The executor also checks the run against the checker's
                // state graph (SPEC.md §12.7).
                executor.as_mut().expect("set").push("--audit".to_string());
            }
        } else {
            model_checker = ModelChecker::External(command);
        }
        args.drain(..2);
    }
    let result = match args.split_first() {
        Some((command, _)) if matches!(command.as_str(), "help" | "--help" | "-h") => {
            println!("{HELP}\n{USAGE}");
            return ExitCode::from(0);
        }
        Some((command, _)) if matches!(command.as_str(), "--version" | "-V" | "version") => {
            println!("entia {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::from(0);
        }
        Some((command, rest)) if command == "check" => run_check(rest, &model_checker),
        Some((command, rest)) if command == "format" => run_format(rest),
        Some((command, rest)) if command == "core" => run_core(rest),
        Some((command, rest)) if command == "fix" => run_fix(rest),
        Some((command, rest)) if command == "new" => run_new(rest),
        Some((command, rest)) if command == "library" => run_library(rest),
        Some((command, rest)) if command == "build" => run_build(rest, &model_checker),
        Some((command, rest)) if command == "run" => {
            run_run(rest, &model_checker, executor.as_deref())
        }
        Some((command, _)) => Err(format!("unknown command `{command}`\n{USAGE}")),
        None => Err(format!("{HELP}\n{USAGE}")),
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

fn run_check(args: &[String], model_checker: &ModelChecker) -> Result<bool, String> {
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
    let dir = dir.unwrap_or_else(|| PathBuf::from("."));
    let report = check(&dir, model_checker)?;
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

fn run_core(args: &[String]) -> Result<bool, String> {
    let (dir, run) = match args {
        [] => (".", false),
        [flag] if flag == "--run" => (".", true),
        [dir] => (dir.as_str(), false),
        [dir, flag] if flag == "--run" => (dir.as_str(), true),
        _ => return Err(USAGE.to_string()),
    };
    let front = front_end(Path::new(dir))?;
    if front.has_errors() {
        print_text(&Report::new(front.diagnostics));
        return Ok(false);
    }
    if run {
        // The run form (SPEC.md §11.3).
        let program = front.with_files(entia_check::run::elaborate);
        println!(
            "{}",
            serde_json::to_string_pretty(&program).expect("the run form serializes")
        );
        return Ok(true);
    }
    let program = front.with_files(|files| entia_check::core::elaborate(files).program);
    println!(
        "{}",
        serde_json::to_string_pretty(&program).expect("Core IR serializes")
    );
    Ok(true)
}

// ---- build and run (SPEC.md §12) -----------------------------------------

/// Checks the program like `entia check` and compiles it. `Ok(None)` when
/// it is rejected (the diagnostics are printed).
fn compile(
    dir: &Path,
    model_checker: &ModelChecker,
) -> Result<Option<(entia_check::run::Program, Vec<u8>)>, String> {
    if source_files(dir)?.is_empty() {
        let shown = if dir == Path::new(".") {
            "the current folder".to_string()
        } else {
            dir.display().to_string()
        };
        return Err(format!(
            "no .entia files in {shown}; give the program's folder, as in `entia run examples/orders`"
        ));
    }
    let report = check(dir, model_checker)?;
    if report.verdict != Verdict::Accepted {
        print_text(&report);
        return Ok(None);
    }
    let front = front_end(dir)?;
    let program = front.with_files(entia_check::run::elaborate);
    let module = entia_codegen::compile(&program);
    Ok(Some((program, module)))
}

fn run_build(args: &[String], model_checker: &ModelChecker) -> Result<bool, String> {
    let mut dir = None;
    let mut out = None;
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-o" => out = Some(iter.next().ok_or(USAGE)?.clone()),
            _ if arg.starts_with('-') => return Err(USAGE.to_string()),
            _ if dir.is_none() => dir = Some(arg.as_str()),
            _ => return Err(USAGE.to_string()),
        }
    }
    let dir = Path::new(dir.unwrap_or("."));
    let out = match out {
        Some(out) => out,
        None => format!("{}.wasm", folder_name(dir)),
    };
    let Some((program, module)) = compile(dir, model_checker)? else {
        return Ok(false);
    };
    std::fs::write(&out, &module).map_err(|e| format!("cannot write {out}: {e}"))?;
    let commands: Vec<&str> = program.commands.iter().map(|c| c.name.as_str()).collect();
    println!(
        "wrote {out}: {} bytes, {} command(s){}{}",
        module.len(),
        commands.len(),
        if commands.is_empty() { "" } else { ": " },
        commands.join(", ")
    );
    Ok(true)
}

fn run_run(
    args: &[String],
    model_checker: &ModelChecker,
    executor: Option<&[String]>,
) -> Result<bool, String> {
    let mut positional = Vec::new();
    let mut trace = false;
    let mut compact = false;
    for arg in args {
        match arg.as_str() {
            "--trace" => trace = true,
            "--compact" => compact = true,
            _ => positional.push(arg),
        }
    }
    // One argument is the folder when it names one, otherwise a command in
    // the current folder.
    let (dir, command) = match positional.as_slice() {
        [] => (".", None),
        [one] if Path::new(one.as_str()).is_dir() => (one.as_str(), None),
        [command] => (".", Some(command.as_str())),
        [dir, command] => (dir.as_str(), Some(command.as_str())),
        _ => return Err(USAGE.to_string()),
    };
    let Some((program, module)) = compile(Path::new(dir), model_checker)? else {
        return Ok(false);
    };
    // What can be run: the commands, then the functions without parameters
    // (SPEC.md §12.8).
    let runnable = || -> Vec<&str> {
        program
            .commands
            .iter()
            .map(|c| c.name.as_str())
            .chain(
                program
                    .functions
                    .iter()
                    .filter(|f| f.params.is_empty())
                    .map(|f| f.name.as_str()),
            )
            .collect()
    };
    let Some(command) = command else {
        let known = runnable();
        return Err(if known.is_empty() {
            "the program has no commands or functions without parameters to run".to_string()
        } else {
            let folder = if dir == "." {
                String::new()
            } else {
                format!("{dir} ")
            };
            format!(
                "name a command or a function to run: {}\nfor example: entia run {folder}{}",
                known.join(", "),
                known[0]
            )
        });
    };
    if let Some(function) = program.functions.iter().find(|f| f.name == command)
        && !function.params.is_empty()
    {
        return Err(format!(
            "the function `{command}` takes parameters; only a function without parameters \
             can be run (call it from one)"
        ));
    }
    if !runnable().contains(&command) {
        let known = runnable();
        return Err(if known.is_empty() {
            format!("no command or function `{command}`: the program has nothing to run")
        } else {
            format!(
                "no command or function `{command}`; the program has: {}",
                known.join(", ")
            )
        });
    }
    let output = match executor {
        Some(external) => {
            // The invariants are not part of the run form; an executor that
            // audits the run (SPEC.md §12.7) needs them.
            let front = front_end(Path::new(dir))?;
            let core = front.with_files(|files| entia_check::core::elaborate(files).program);
            let mut input = serde_json::to_value(&program).expect("the run form serializes");
            for (aggregate, checked) in input["aggregates"]
                .as_array_mut()
                .expect("aggregates")
                .iter_mut()
                .zip(&core.aggregates)
            {
                aggregate["invariants"] =
                    serde_json::to_value(&checked.invariants).expect("invariants serialize");
            }
            external_execute(external, &input, command, trace)?
        }
        None => execute(&module, command, trace).map_err(|e| format!("cannot run: {e:?}"))?,
    };
    let failed = output.contains("\"result\":\"failed\"");
    println!("{}", if compact { output } else { pretty(&output) });
    Ok(!failed)
}

/// Runs an exported command of a module in Wasmtime and returns the JSON
/// it leaves in memory (SPEC.md §12.5).
fn execute(module: &[u8], command: &str, trace: bool) -> wasmtime::Result<String> {
    use wasmtime::{Config, Engine, Instance, Module, Store};
    let mut config = Config::new();
    config.wasm_gc(true).wasm_function_references(true);
    let engine = Engine::new(&config)?;
    let module = Module::new(&engine, module)?;
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[])?;
    let run = instance.get_typed_func::<i32, i32>(&mut store, command)?;
    let length = run.call(&mut store, i32::from(trace))? as usize;
    let memory = instance
        .get_memory(&mut store, "memory")
        .expect("the module exports its memory");
    Ok(String::from_utf8_lossy(&memory.data(&store)[..length]).into_owned())
}

/// Runs a command with an external executor (SPEC.md §12.7): the run form
/// with every aggregate's invariants as JSON on stdin, `run <command> [--trace]` as arguments, the compact
/// JSON result on stdout.
fn external_execute(
    executor: &[String],
    program: &serde_json::Value,
    command: &str,
    trace: bool,
) -> Result<String, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut child = Command::new(&executor[0])
        .args(&executor[1..])
        .arg("run")
        .arg(command)
        .args(trace.then_some("--trace"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run executor `{}`: {e}", executor[0]))?;
    let input = serde_json::to_vec(program).expect("the run form serializes");
    if let Err(e) = child.stdin.take().expect("piped stdin").write_all(&input) {
        let _ = child.kill();
        let _ = child.wait();
        return Err(format!("cannot write to executor: {e}"));
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("executor failed: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "executor exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .trim_end()
        .to_string())
}

/// Indents compact JSON, keeping the order of its members.
fn pretty(json: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    let mut chars = json.chars().peekable();
    let newline = |out: &mut String, depth: usize| {
        out.push('\n');
        out.push_str(&"  ".repeat(depth));
    };
    while let Some(c) = chars.next() {
        if in_string {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            }
            continue;
        }
        match c {
            '"' => {
                in_string = true;
                out.push(c);
            }
            '{' | '[' => {
                out.push(c);
                let close = if c == '{' { '}' } else { ']' };
                if chars.peek() == Some(&close) {
                    out.push(close);
                    chars.next();
                } else {
                    depth += 1;
                    newline(&mut out, depth);
                }
            }
            '}' | ']' => {
                depth = depth.saturating_sub(1);
                newline(&mut out, depth);
                out.push(c);
            }
            ',' => {
                out.push(c);
                newline(&mut out, depth);
            }
            ':' => out.push_str(": "),
            _ => out.push(c),
        }
    }
    out
}

/// Parsed and front-end-checked files (SPEC.md §1–§7.3).
struct FrontEnd {
    lowered: Vec<(String, entia_syntax::ast::SourceFile)>,
    diagnostics: Vec<Diagnostic>,
}

impl FrontEnd {
    fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == entia_diagnostics::Severity::Error)
    }

    fn with_files<T>(&self, f: impl FnOnce(&[entia_check::File<'_>]) -> T) -> T {
        let files: Vec<entia_check::File<'_>> = self
            .lowered
            .iter()
            .map(|(path, syntax)| entia_check::File { path, syntax })
            .collect();
        f(&files)
    }
}

fn front_end(dir: &Path) -> Result<FrontEnd, String> {
    let mut parsed: Vec<(String, ParsedFile)> = Vec::new();
    for (relative, path) in source_files(dir)? {
        let bytes =
            std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let file = parse_source(&relative, &bytes);
        parsed.push((relative, file));
    }
    let mut diagnostics: Vec<Diagnostic> = Vec::new();
    let syntaxes = entia_syntax::lower_program(parsed.iter().map(|(_, file)| file));
    for (_, file) in &parsed {
        diagnostics.extend(file.diagnostics.iter().cloned());
    }
    let lowered: Vec<_> = parsed
        .iter()
        .zip(syntaxes)
        .map(|((relative, _), syntax)| (relative.clone(), syntax))
        .collect();
    let mut front = FrontEnd {
        lowered,
        diagnostics,
    };
    let (more, choices) = front.with_files(entia_check::check_with_choices);
    front.diagnostics.extend(more);
    // The imports (SPEC.md §1.5), with the libraries of `.entia/libraries`.
    let libraries = entia_check::imports::Libraries::read(dir);
    let unused = !front.has_errors();
    let sources: Vec<entia_check::imports::Source<'_>> = front
        .lowered
        .iter()
        .zip(&parsed)
        .map(|((path, syntax), (_, file))| entia_check::imports::Source {
            file: entia_check::File { path, syntax },
            tree: file.syntax(),
            text: &file.text,
        })
        .collect();
    let imports = entia_check::imports::check(&sources, &choices, &libraries, unused);
    drop(sources);
    front.diagnostics.extend(imports);
    Ok(front)
}

/// The front end, then — only for a program without errors — the state
/// checks of SPEC.md §7.8–§7.9.
fn check(dir: &Path, model_checker: &ModelChecker) -> Result<Report, String> {
    let mut front = front_end(dir)?;
    if !front.has_errors() {
        let elaborated = front.with_files(entia_check::core::elaborate);
        let results = match model_checker {
            ModelChecker::BuiltIn => elaborated
                .program
                .aggregates
                .iter()
                .map(entia_check::model::check_aggregate)
                .collect(),
            ModelChecker::External(command) => external_model_check(command, &elaborated.program)?,
        };
        front
            .diagnostics
            .extend(entia_check::model::diagnostics(&elaborated, &results)?);
    }
    // Then, still without errors, the proofs of SPEC.md §7.19.
    if !front.has_errors() {
        let program = front.with_files(entia_check::run::elaborate);
        front.diagnostics.extend(prove(&program)?);
    }
    Ok(Report::new(front.diagnostics))
}

#[cfg(feature = "prover")]
fn prove(program: &entia_check::run::Program) -> Result<Vec<Diagnostic>, String> {
    Ok(entia_prove::prove(program))
}

/// A tool built without the prover accepts only programs with nothing to
/// prove.
#[cfg(not(feature = "prover"))]
fn prove(program: &entia_check::run::Program) -> Result<Vec<Diagnostic>, String> {
    if program.invariants.is_empty() && program.functions.iter().all(|f| f.requires.is_empty()) {
        return Ok(Vec::new());
    }
    Err(
        "this program has invariants in values or `requires` on functions, and this `entia` \
         was built without the prover; install CMake, a C++ compiler and Python, then run the \
         install script again"
            .to_string(),
    )
}

/// Runs an external model checker: Core IR JSON on stdin, one result per
/// aggregate as a JSON array on stdout (SPEC.md §11.1).
fn external_model_check(
    command: &[String],
    program: &entia_check::core::Program,
) -> Result<Vec<entia_check::model::AggregateResult>, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut child = Command::new(&command[0])
        .args(&command[1..])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run model checker `{}`: {e}", command[0]))?;
    let input = serde_json::to_vec(program).expect("Core IR serializes");
    if let Err(e) = child.stdin.take().expect("piped stdin").write_all(&input) {
        let _ = child.kill();
        let _ = child.wait();
        return Err(format!("cannot write to model checker: {e}"));
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("model checker failed: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "model checker exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|e| format!("model checker printed no valid result ({e})"))
}

/// The name of a program's folder, for the default module name; `entia`
/// when it has none (a root).
fn folder_name(dir: &Path) -> String {
    std::fs::canonicalize(dir)
        .ok()
        .and_then(|d| d.file_name().map(|n| n.to_string_lossy().into_owned()))
        .unwrap_or_else(|| "entia".to_string())
}

fn collect(dir: &Path, files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            // `.entia/` holds the libraries and the tool's own files, not
            // files of the program (SPEC.md §1.5.5).
            if path
                .file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with('.'))
            {
                continue;
            }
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
    if let Some(path) = &d.path {
        for step in path {
            let moves: Vec<String> = step
                .moves
                .iter()
                .map(|m| {
                    let via = match m.via.last() {
                        Some(helper) => format!(" (via {helper})"),
                        None => String::new(),
                    };
                    let text = |part: &Option<String>| part.clone().unwrap_or_default();
                    let (dimension, to, entities) =
                        (text(&m.dimension), text(&m.to), text(&m.entities));
                    match (&m.list, m.edit.as_deref(), &m.from) {
                        (Some(list), Some("append"), _) => format!("{list}.append: {to}{via}"),
                        (Some(list), Some(_), from) => {
                            format!("{list}.remove: {}{via}", text(from))
                        }
                        (Some(list), None, Some(from)) => {
                            format!("{list} ({entities}).{dimension}: {from} -> {to}{via}")
                        }
                        (Some(list), None, None) => format!("{list}: {entities}"),
                        (None, _, Some(from)) => format!("{dimension}: {from} -> {to}{via}"),
                        (None, _, None) => format!("{dimension}: {to}"),
                    }
                })
                .collect();
            println!("    {} {{ {} }}", step.action, moves.join(", "));
        }
        if let Some(found) = &d.found {
            println!("    reaches {found}");
        }
        if d.approximate {
            println!(
                "    (approximate: entity counts are capped, so this path may need a history no real list has)"
            );
        }
    }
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

// ---- fix ---------------------------------------------------------------

/// Byte offset of a line/column position (columns count scalar values).
fn offset(text: &str, p: entia_diagnostics::Position) -> usize {
    let mut line = 1;
    let mut column = 1;
    for (i, c) in text.char_indices() {
        if line == p.line && column == p.column {
            return i;
        }
        if c == '\n' {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    text.len()
}

/// Applies the `E0220` fixes (SPEC.md §10.4): edits the aggregate files, creates
/// the action files, and formats every file it touched.
fn run_fix(args: &[String]) -> Result<bool, String> {
    let dir = match args {
        [] => Path::new("."),
        [dir] => Path::new(dir),
        _ => return Err(USAGE.to_string()),
    };
    let front = front_end(dir)?;
    let fixes: Vec<(&str, &entia_diagnostics::Fix)> = front
        .diagnostics
        .iter()
        .filter(|d| {
            d.code == entia_diagnostics::Code::TransitionsRemoved.id()
                || d.code == entia_diagnostics::Code::CommaAfterMember.id()
                || d.code == entia_diagnostics::Code::NotImported.id()
                || d.code == entia_diagnostics::Code::UnusedImport.id()
        })
        .filter_map(|d| Some((d.file.as_str(), d.fix.as_ref()?)))
        .collect();
    for (_, fix) in &fixes {
        for file in &fix.files {
            if dir.join(&file.file).exists() {
                return Err(format!(
                    "{} already exists; nothing was changed. Rename or move it, then run `entia fix` again",
                    file.file
                ));
            }
        }
    }
    let mut edits: std::collections::BTreeMap<&str, Vec<&entia_diagnostics::Edit>> =
        std::collections::BTreeMap::new();
    for (file, fix) in &fixes {
        edits.entry(file).or_default().extend(&fix.edits);
    }
    let mut touched = Vec::new();
    for (file, mut list) in edits {
        let path = dir.join(file);
        let mut text =
            std::fs::read_to_string(&path).map_err(|e| format!("cannot read {file}: {e}"))?;
        // Later edits first, so earlier offsets stay valid.
        list.sort_by_key(|e| std::cmp::Reverse(e.span.start));
        for edit in list {
            let start = offset(&text, edit.span.start);
            let end = offset(&text, edit.span.end);
            text.replace_range(start..end, &edit.text);
        }
        std::fs::write(&path, text).map_err(|e| format!("cannot write {file}: {e}"))?;
        touched.push((file.to_string(), path));
    }
    for (_, fix) in &fixes {
        for file in &fix.files {
            let path = dir.join(&file.file);
            std::fs::write(&path, &file.text)
                .map_err(|e| format!("cannot write {}: {e}", file.file))?;
            touched.push((file.file.clone(), path));
        }
    }
    for (shown, path) in touched {
        let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {shown}: {e}"))?;
        if let Some(formatted) = parse_source(&shown, &bytes).formatted() {
            std::fs::write(&path, formatted).map_err(|e| format!("cannot write {shown}: {e}"))?;
        }
        println!("migrated: {shown}");
    }
    Ok(true)
}

// ---- new and library (SPEC.md §1.5.5) -----------------------------------

/// Writes the standard library the tool carries into `dir`'s
/// `.entia/libraries/standard`, replacing what is there.
fn write_standard(dir: &Path) -> Result<(), String> {
    let folder = dir
        .join(".entia")
        .join("libraries")
        .join(entia_check::imports::STANDARD);
    if folder.exists() {
        std::fs::remove_dir_all(&folder)
            .map_err(|e| format!("cannot replace {}: {e}", folder.display()))?;
    }
    std::fs::create_dir_all(&folder)
        .map_err(|e| format!("cannot create {}: {e}", folder.display()))?;
    for (name, text) in entia_check::imports::standard_files() {
        let path = folder.join(name);
        std::fs::write(&path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    Ok(())
}

/// `entia new <folder>`: a new program, with the standard library.
fn run_new(args: &[String]) -> Result<bool, String> {
    let [name] = args else {
        return Err(USAGE.to_string());
    };
    let dir = Path::new(name);
    if dir.exists() {
        return Err(format!("{name} exists already; nothing was changed"));
    }
    write_standard(dir)?;
    println!(
        "created {name} with the standard library in {name}/.entia/libraries/standard; \
         write `use standard.Int` (and the other names you need) in a folder's uses.entia"
    );
    Ok(true)
}

/// `entia library add standard [<dir>]` and `entia library update
/// standard [<dir>]`.
fn run_library(args: &[String]) -> Result<bool, String> {
    let (action, name, dir) = match args {
        [action, name] => (action.as_str(), name.as_str(), Path::new(".")),
        [action, name, dir] => (action.as_str(), name.as_str(), Path::new(dir.as_str())),
        _ => return Err(USAGE.to_string()),
    };
    if name != entia_check::imports::STANDARD {
        return Err(format!(
            "`{name}`: the one library so far is `{}`",
            entia_check::imports::STANDARD
        ));
    }
    let folder = dir.join(".entia").join("libraries").join(name);
    match action {
        "add" if folder.exists() => Err(format!(
            "{} exists already; run `entia library update {name}` to replace it",
            folder.display()
        )),
        "add" | "update" => {
            write_standard(dir)?;
            println!("wrote {}", folder.display());
            Ok(true)
        }
        _ => Err(USAGE.to_string()),
    }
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
        paths.push(PathBuf::from("."));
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
