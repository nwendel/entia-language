//! The `entia` command. Every `<dir>` is optional and defaults to the
//! current folder (SPEC.md §1.2).
//!
//! - `entia check [<dir>] [--format json|text]` (SPEC.md §1.2, §10): lexes,
//!   parses and checks every `.entia` file under `<dir>`.
//! - `entia format [--check] <path>...` (SPEC.md §8.1): rewrites files into
//!   the canonical layout, or lists the files that are not canonical.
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

mod constants;
mod stores;
use entia_diagnostics::{Diagnostic, Report, Verdict};
use entia_syntax::{ParsedFile, parse_source};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: entia check [<dir>] [--format json|text] [--certify]\n       entia run [<dir>] [<command> [<argument>...]] [--trace] [--compact]\n       entia build [<dir>] [-o <file.wasm>] [--certify]\n       entia format [--check] [<path>...]\n       entia new <folder>\n       entia library add|update standard [<dir>]\n       entia core [<dir>] [--run]\n       entia help | --version\n<dir> defaults to the current folder. Before the command: [--audit] [--model-checker \"<cmd>\"] [--executor \"<cmd>\"]";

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
    let mut certify = false;
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--certify" => certify = true,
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
    let report = check(&dir, model_checker, certify)?;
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
    certify: bool,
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
    let (report, reached) = check_reaching(dir, model_checker, certify)?;
    if report.verdict != Verdict::Accepted {
        print_text(&report);
        return Ok(None);
    }
    let front = front_end(dir)?;
    let mut program = front.with_files(entia_check::run::elaborate);
    // The steps as they were proved, for the reference's audit.
    entia_check::steps::with_reachable(&mut program, &reached);
    // The constants were worked out by the check; again, for the code.
    let failed = fold_constants(&front, &mut program)?;
    if !failed.is_empty() {
        print_text(&Report::new(failed));
        return Ok(None);
    }
    let module = entia_codegen::compile(&program);
    Ok(Some((program, module)))
}

fn run_build(args: &[String], model_checker: &ModelChecker) -> Result<bool, String> {
    let mut dir = None;
    let mut out = None;
    let mut certify = false;
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-o" => out = Some(iter.next().ok_or(USAGE)?.clone()),
            "--certify" => certify = true,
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
    let Some((program, module)) = compile(dir, model_checker, certify)? else {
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
    // The first argument is the folder when it names one, otherwise a
    // command in the current folder; the arguments of a command with
    // effects follow it (SPEC.md §7.26.6).
    let (dir, command, arguments) = match positional.as_slice() {
        [] => (".", None, &[][..]),
        [one] if Path::new(one.as_str()).is_dir() => (one.as_str(), None, &[][..]),
        [dir, command, rest @ ..] if Path::new(dir.as_str()).is_dir() => {
            (dir.as_str(), Some(command.as_str()), rest)
        }
        [command, rest @ ..] => (".", Some(command.as_str()), rest),
    };
    let Some((program, module)) = compile(Path::new(dir), model_checker, false)? else {
        return Ok(false);
    };
    // What can be run: the commands, then the functions without parameters
    // (SPEC.md §12.8).
    let runnable = || -> Vec<&str> {
        program
            .commands
            .iter()
            .map(|c| c.name.as_str())
            .chain(program.effect_commands.iter().map(|c| c.name.as_str()))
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
    if let Some(effects) = program.effect_commands.iter().find(|c| c.name == command) {
        if trace {
            return Err(format!(
                "`--trace` is not supported for `{command}`, a command with effects"
            ));
        }
        if arguments.len() != effects.params.len() {
            let names: Vec<&str> = effects.params.iter().map(|p| p.name.as_str()).collect();
            return Err(format!(
                "`{command}` takes {} argument(s){}, found {}\n{USAGE}",
                names.len(),
                if names.is_empty() {
                    String::new()
                } else {
                    format!(" ({})", names.join(", "))
                },
                arguments.len()
            ));
        }
        if let Some(external) = executor {
            // Stores are not in the run form yet (SPEC.md §7.28.8).
            if !entia_check::run::carried(effects) {
                return Err(format!(
                    "`{command}` uses aggregates or stores, which the run form does not carry \
                     yet; an external executor cannot run it"
                ));
            }
            let input = serde_json::to_value(&program).expect("the run form serializes");
            return external_console(external, &input, command, arguments);
        }
        return console(&module, Path::new(dir), command, arguments)
            .map_err(|e| format!("cannot run: {e:?}"));
    }
    if !arguments.is_empty() {
        return Err(format!(
            "`{command}` takes no arguments; only a command with effects does\n{USAGE}"
        ));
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
    use wasmtime::{Config, Engine, Linker, Module, Store};
    let mut config = Config::new();
    config.wasm_gc(true).wasm_function_references(true);
    let engine = Engine::new(&config)?;
    let module = Module::new(&engine, module)?;
    let mut store = Store::new(&engine, ());
    // A program that also has commands with effects imports their host
    // functions; a command without effects never calls them.
    let mut linker = Linker::new(&engine);
    linker.define_unknown_imports_as_traps(&module)?;
    let instance = linker.instantiate(&mut store, &module)?;
    let run = instance.get_typed_func::<i32, i32>(&mut store, command)?;
    let length = run.call(&mut store, i32::from(trace))? as usize;
    let memory = instance
        .get_memory(&mut store, "memory")
        .expect("the module exports its memory");
    Ok(String::from_utf8_lossy(&memory.data(&store)[..length]).into_owned())
}

/// What the console host keeps while a command with effects runs.
struct Console {
    arguments: Vec<String>,
    /// The last text written ended with a line break, or nothing was
    /// written.
    at_line_start: bool,
    /// No line was read yet: a byte order mark before it is not part of
    /// it.
    first_line: bool,
    /// The stores the command uses (SPEC.md §7.28).
    stores: stores::Stores,
}

/// The text in memory from address 0.
fn read_memory(
    caller: &mut wasmtime::Caller<'_, Console>,
    length: i32,
) -> wasmtime::Result<Vec<u8>> {
    let memory = caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .ok_or_else(|| wasmtime::Error::msg("the module exports no memory"))?;
    let length = usize::try_from(length)?;
    Ok(memory
        .data(&*caller)
        .get(..length)
        .ok_or_else(|| wasmtime::Error::msg("text beyond memory"))?
        .to_vec())
}

/// Puts the text in memory from address 0, growing it when needed, and
/// gives its length.
fn write_memory(caller: &mut wasmtime::Caller<'_, Console>, text: &[u8]) -> wasmtime::Result<i32> {
    let memory = caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .ok_or_else(|| wasmtime::Error::msg("the module exports no memory"))?;
    let size = memory.data_size(&*caller);
    if text.len() > size {
        let pages = (text.len() - size).div_ceil(65536);
        memory.grow(&mut *caller, pages as u64)?;
    }
    memory.data_mut(&mut *caller)[..text.len()].copy_from_slice(text);
    Ok(i32::try_from(text.len())?)
}

fn put(console: &mut Console, text: &[u8]) -> wasmtime::Result<()> {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    out.write_all(text)?;
    out.flush()?;
    if let Some(last) = text.last() {
        console.at_line_start = *last == b'\n';
    }
    Ok(())
}

/// Runs a command with effects with the console host (SPEC.md §7.26.6):
/// what it writes goes to standard output, what it reads comes from
/// standard input. `Ok(false)` when it failed; the failure is the last
/// line written.
fn console(
    module: &[u8],
    dir: &Path,
    command: &str,
    arguments: &[&String],
) -> wasmtime::Result<bool> {
    use wasmtime::{Caller, Config, Engine, Linker, Module, Store};
    let mut config = Config::new();
    config.wasm_gc(true).wasm_function_references(true);
    let engine = Engine::new(&config)?;
    let module = Module::new(&engine, module)?;
    let mut linker: Linker<Console> = Linker::new(&engine);
    linker.func_wrap(
        "Console",
        "write",
        |mut caller: Caller<'_, Console>, length: i32| -> wasmtime::Result<()> {
            let mut text = read_memory(&mut caller, length)?;
            text.push(b'\n');
            put(caller.data_mut(), &text)
        },
    )?;
    linker.func_wrap(
        "Console",
        "prompt",
        |mut caller: Caller<'_, Console>, length: i32| -> wasmtime::Result<()> {
            let mut text = read_memory(&mut caller, length)?;
            text.push(b' ');
            put(caller.data_mut(), &text)
        },
    )?;
    linker.func_wrap(
        "Console",
        "read",
        |mut caller: Caller<'_, Console>| -> wasmtime::Result<i32> {
            use std::io::BufRead;
            let mut line = Vec::new();
            if std::io::stdin().lock().read_until(b'\n', &mut line)? == 0 {
                return Ok(-1);
            }
            if line.last() == Some(&b'\n') {
                line.pop();
                if line.last() == Some(&b'\r') {
                    line.pop();
                }
            }
            if std::mem::take(&mut caller.data_mut().first_line)
                && line.starts_with(b"\xEF\xBB\xBF")
            {
                line.drain(..3);
            }
            // What was typed ended the line on the terminal.
            caller.data_mut().at_line_start = true;
            write_memory(&mut caller, &line)
        },
    )?;
    linker.func_wrap(
        "entia",
        "argument",
        |mut caller: Caller<'_, Console>, index: i32| -> wasmtime::Result<i32> {
            let argument = caller
                .data()
                .arguments
                .get(usize::try_from(index)?)
                .cloned()
                .unwrap_or_default();
            write_memory(&mut caller, argument.as_bytes())
        },
    )?;
    link_stores(&mut linker)?;
    let mut store = Store::new(
        &engine,
        Console {
            arguments: arguments.iter().map(|a| a.to_string()).collect(),
            at_line_start: true,
            first_line: true,
            stores: stores::Stores::new(dir),
        },
    );
    let instance = linker.instantiate(&mut store, &module)?;
    let run = instance.get_typed_func::<(), i32>(&mut store, command)?;
    let length = match run.call(&mut store, ()) {
        Ok(length) => length,
        // A store that cannot be read fails the command and changes
        // nothing (SPEC.md §7.28.6).
        Err(error) => match store.data_mut().stores.broken.take() {
            Some(reason) => {
                let failure = serde_json::json!({
                    "command": command,
                    "result": "failed",
                    "failure": { "name": "BrokenDatabase", "fields": { "reason": reason } },
                });
                let mut line = String::new();
                if !store.data().at_line_start {
                    line.push('\n');
                }
                line.push_str(&one_line(&failure.to_string()));
                line.push('\n');
                put(store.data_mut(), line.as_bytes())?;
                return Ok(false);
            }
            None => return Err(error),
        },
    };
    if length == 0 {
        // What the command did to its stores was kept by the commits the
        // module called (SPEC.md §7.32.2).
        return Ok(true);
    }
    let memory = instance
        .get_memory(&mut store, "memory")
        .expect("the module exports its memory");
    let failure =
        String::from_utf8_lossy(&memory.data(&store)[..usize::try_from(length)?]).into_owned();
    let mut line = String::new();
    if !store.data().at_line_start {
        line.push('\n');
    }
    line.push_str(&one_line(&failure));
    line.push('\n');
    put(store.data_mut(), line.as_bytes())?;
    Ok(false)
}

/// The imports of the stores and of the cursor (SPEC.md §7.28.7).
fn link_stores(linker: &mut wasmtime::Linker<Console>) -> wasmtime::Result<()> {
    use wasmtime::Caller;
    type C<'c> = Caller<'c, Console>;
    let text = |caller: &mut C<'_>, length: i32| -> wasmtime::Result<String> {
        Ok(String::from_utf8_lossy(&read_memory(caller, length)?).into_owned())
    };
    for store in ["FileDb", "MemoryDb"] {
        linker.func_wrap(
            store,
            "insert",
            move |mut caller: C<'_>, length: i32| -> wasmtime::Result<i64> {
                let ty = text(&mut caller, length)?;
                caller.data_mut().stores.insert(store, &ty)
            },
        )?;
        linker.func_wrap(
            store,
            "save",
            move |mut caller: C<'_>, length: i32| -> wasmtime::Result<()> {
                let json = read_memory(&mut caller, length)?;
                caller.data_mut().stores.save(store, &json)
            },
        )?;
        linker.func_wrap(
            store,
            "get",
            move |mut caller: C<'_>, length: i32| -> wasmtime::Result<i32> {
                let id = text(&mut caller, length)?;
                caller.data_mut().stores.get(store, &id)
            },
        )?;
        // The `commit` block of the store (SPEC.md §7.32.2).
        linker.func_wrap(
            store,
            "commit",
            move |mut caller: C<'_>| -> wasmtime::Result<()> {
                caller.data_mut().stores.commit(store)?;
                Ok(())
            },
        )?;
        linker.func_wrap(
            store,
            "all",
            move |mut caller: C<'_>, length: i32| -> wasmtime::Result<i32> {
                let ty = text(&mut caller, length)?;
                caller.data_mut().stores.all(store, &ty)
            },
        )?;
    }
    linker.func_wrap(
        "entia",
        "enter",
        move |mut caller: C<'_>, length: i32| -> wasmtime::Result<()> {
            let name = text(&mut caller, length)?;
            caller.data_mut().stores.enter(&name)
        },
    )?;
    linker.func_wrap(
        "entia",
        "item",
        |mut caller: C<'_>, index: i32| -> wasmtime::Result<()> {
            caller.data_mut().stores.item(index)
        },
    )?;
    linker.func_wrap("entia", "leave", |mut caller: C<'_>| {
        caller.data_mut().stores.leave();
    })?;
    linker.func_wrap("entia", "int", |mut caller: C<'_>| {
        caller.data_mut().stores.int()
    })?;
    linker.func_wrap("entia", "bool", |mut caller: C<'_>| {
        caller.data_mut().stores.boolean()
    })?;
    linker.func_wrap("entia", "isNull", |caller: C<'_>| {
        caller.data().stores.is_null()
    })?;
    linker.func_wrap(
        "entia",
        "text",
        |mut caller: C<'_>| -> wasmtime::Result<i32> {
            let text = caller.data_mut().stores.text()?;
            write_memory(&mut caller, text.as_bytes())
        },
    )?;
    linker.func_wrap("entia", "count", |mut caller: C<'_>| {
        caller.data_mut().stores.count()
    })?;
    linker.func_wrap(
        "entia",
        "broken",
        |mut caller: C<'_>| -> wasmtime::Result<()> {
            Err(caller.data_mut().stores.undeclared_state())
        },
    )?;
    Ok(())
}

/// Compact JSON on one line with a space after `:` and `,` and inside
/// brackets: `{ "name": "EndOfInput" }` (SPEC.md §7.26.6).
fn one_line(json: &str) -> String {
    let mut out = String::new();
    let mut in_string = false;
    let mut escaped = false;
    let mut chars = json.chars().peekable();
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
                    out.push(' ');
                }
            }
            '}' | ']' => {
                out.push(' ');
                out.push(c);
            }
            ',' => out.push_str(", "),
            ':' => out.push_str(": "),
            _ => out.push(c),
        }
    }
    out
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

/// Runs a command with effects with an external executor (SPEC.md §12.7):
/// the run form as JSON on the first line of its standard input, then what
/// this process reads, `run <command> --arguments <argument>...` as
/// arguments; what the command writes goes straight to standard output.
/// `Ok(false)` when the command failed (exit code 1).
fn external_console(
    executor: &[String],
    program: &serde_json::Value,
    command: &str,
    arguments: &[&String],
) -> Result<bool, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut child = Command::new(&executor[0])
        .args(&executor[1..])
        .arg("run")
        .arg(command)
        .arg("--arguments")
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::inherit())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run executor `{}`: {e}", executor[0]))?;
    let mut stdin = child.stdin.take().expect("piped stdin");
    let mut input = serde_json::to_vec(program).expect("the run form serializes");
    input.push(b'\n');
    if let Err(e) = stdin.write_all(&input).and_then(|()| stdin.flush()) {
        let _ = child.kill();
        let _ = child.wait();
        return Err(format!("cannot write to executor: {e}"));
    }
    // What the command reads: this process's standard input, as it comes.
    // The thread may still wait for input when the command has ended; the
    // process does not wait for it.
    std::thread::spawn(move || {
        let _ = std::io::copy(&mut std::io::stdin().lock(), &mut stdin);
    });
    let output = child
        .wait_with_output()
        .map_err(|e| format!("executor failed: {e}"))?;
    match output.status.code() {
        Some(0) => Ok(true),
        Some(1) => Ok(false),
        _ => Err(format!(
            "executor exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        )),
    }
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
    // The values of the standard library written in Entia are checked
    // and built as the program's own (SPEC.md §7.21.5), first, so that a
    // program's declaration of the same name is the one reported; the
    // imports are about the program's files only.
    let mut parsed: Vec<(String, ParsedFile)> = entia_check::standard::program_files()
        .map(|(relative, text)| {
            let file = parse_source(&relative, text.as_bytes());
            (relative, file)
        })
        .collect();
    let library = parsed.len();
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
        .skip(library)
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
fn check(dir: &Path, model_checker: &ModelChecker, certify: bool) -> Result<Report, String> {
    Ok(check_reaching(dir, model_checker, certify)?.0)
}

/// `check`, and what the model checker reached: one result per aggregate,
/// then per level (none when the model checker did not run).
fn check_reaching(
    dir: &Path,
    model_checker: &ModelChecker,
    certify: bool,
) -> Result<(Report, Vec<entia_check::model::AggregateResult>), String> {
    let mut front = front_end(dir)?;
    // What the model checker reached: a fact for the proofs of the
    // invariants that read data (SPEC.md §7.44.3).
    let mut reached = Vec::new();
    if !front.has_errors() {
        let elaborated = front.with_files(entia_check::core::elaborate);
        let results = match model_checker {
            ModelChecker::BuiltIn => elaborated
                .program
                .aggregates
                .iter()
                .chain(&elaborated.program.levels)
                .map(entia_check::model::check_aggregate)
                .collect(),
            ModelChecker::External(command) => {
                // With levels, the run form goes along: the reference
                // checks that each level has every step an action can make
                // on one entity (SPEC.md §7.14.10, PLAN.md E7c).
                let run = (!elaborated.program.levels.is_empty())
                    .then(|| front.with_files(entia_check::run::elaborate));
                external_model_check(command, &elaborated.program, run.as_ref())?
            }
        };
        front
            .diagnostics
            .extend(entia_check::model::diagnostics(&elaborated, &results)?);
        reached = results;
    }
    // Then, still without errors, the proofs of SPEC.md §7.19. The
    // constants are proved first, as written; then worked out, and the
    // rest is proved with their values (SPEC.md §7.42.6).
    if !front.has_errors() {
        let mut program = front.with_files(entia_check::run::elaborate);
        entia_check::steps::with_reachable(&mut program, &reached);
        let files = constants::files(&program);
        // What the solver proved, for Lean to re-check (`--certify`).
        let mut proved = Vec::new();
        if files.is_empty() {
            let (found, all) = prove(&program, certify)?;
            front.diagnostics.extend(found);
            proved = all;
        } else {
            let (found, all) = prove(&program, certify)?;
            let first: Vec<Diagnostic> = found
                .into_iter()
                .filter(|d| files.contains(&d.file))
                .collect();
            proved.extend(all.into_iter().filter(|p| files.contains(&p.path)));
            if first.is_empty() {
                let failed = fold_constants(&front, &mut program)?;
                if failed.is_empty() {
                    let (found, all) = prove(&program, certify)?;
                    front
                        .diagnostics
                        .extend(found.into_iter().filter(|d| !files.contains(&d.file)));
                    proved.extend(all.into_iter().filter(|p| !files.contains(&p.path)));
                } else {
                    front.diagnostics.extend(failed);
                }
            } else {
                front.diagnostics.extend(first);
            }
        }
        if certify && !front.has_errors() {
            front.diagnostics.extend(recheck(proved)?);
        }
    }
    Ok((Report::new(front.diagnostics), reached))
}

/// Works out every constant of an accepted program and puts its value in
/// its body (SPEC.md §7.42.6); what fails is reported.
fn fold_constants(
    front: &FrontEnd,
    program: &mut entia_check::run::Program,
) -> Result<Vec<Diagnostic>, String> {
    if constants::files(program).is_empty() {
        return Ok(Vec::new());
    }
    let module = entia_codegen::compile(program);
    let spans: Vec<(String, entia_diagnostics::Span)> = front.with_files(|files| {
        files
            .iter()
            .filter_map(|f| {
                let constant = f.syntax.constant.as_ref()?;
                let span = entia_diagnostics::Span {
                    start: constant.owner.span.start,
                    end: constant.name.span.end,
                };
                Some((constant.full_name(), span))
            })
            .collect()
    });
    constants::fold(
        program,
        |name| {
            execute(&module, name, false).map_err(|e| format!("cannot work out `{name}`: {e:?}"))
        },
        |name| {
            spans
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, span)| *span)
                .unwrap_or(entia_diagnostics::Span {
                    start: entia_diagnostics::Position { line: 1, column: 1 },
                    end: entia_diagnostics::Position { line: 1, column: 1 },
                })
        },
    )
}

#[cfg(feature = "prover")]
type Proved = entia_prove::certify::Proved;

/// The proofs, and with `certify` every obligation the solver proved.
#[cfg(feature = "prover")]
fn prove(
    program: &entia_check::run::Program,
    certify: bool,
) -> Result<(Vec<Diagnostic>, Vec<Proved>), String> {
    Ok(match certify {
        true => entia_prove::prove_certified(program),
        false => (entia_prove::prove(program), Vec::new()),
    })
}

/// Has Lean re-check every proof of the solver (SPEC.md §7.48): one Lean
/// file per processor, each obligation a theorem; an obligation Lean did
/// not prove is `E0314`.
#[cfg(feature = "prover")]
fn recheck(proved: Vec<Proved>) -> Result<Vec<Diagnostic>, String> {
    use entia_prove::certify;
    if proved.is_empty() {
        return Ok(Vec::new());
    }
    // One theorem per distinct script.
    let mut scripts: Vec<&str> = Vec::new();
    let mut of: Vec<usize> = Vec::new();
    for p in &proved {
        match scripts.iter().position(|s| *s == p.script) {
            Some(i) => of.push(i),
            None => {
                of.push(scripts.len());
                scripts.push(&p.script);
            }
        }
    }
    let lean = lean_command()?;
    let mut outcome = vec![Outcome::NotProved; scripts.len()];
    for tactic in certify::TRIES {
        let left: Vec<usize> = (0..scripts.len())
            .filter(|&i| outcome[i] == Outcome::NotProved)
            .collect();
        if left.is_empty() {
            break;
        }
        for (i, o) in run_lean(&lean, &scripts, &left, tactic)? {
            outcome[i] = o;
        }
    }
    Ok(proved
        .iter()
        .zip(&of)
        .filter_map(|(p, &i)| match &outcome[i] {
            Outcome::Rechecked => None,
            Outcome::NotProved => Some(certify::not_rechecked(p, None)),
            Outcome::CannotState(why) => Some(certify::not_rechecked(p, Some(why))),
        })
        .collect())
}

/// What Lean made of one script.
#[cfg(feature = "prover")]
#[derive(Clone, PartialEq)]
enum Outcome {
    Rechecked,
    NotProved,
    /// It cannot be stated in Lean, and why.
    CannotState(String),
}

/// Runs Lean on the scripts `which` with one tactic, one file per
/// processor in parallel; gives each script's outcome.
#[cfg(feature = "prover")]
fn run_lean(
    lean: &[String],
    scripts: &[&str],
    which: &[usize],
    tactic: &str,
) -> Result<Vec<(usize, Outcome)>, String> {
    use entia_prove::certify;
    use std::io::Write as _;
    let parts = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(which.len())
        .max(1);
    let chunks: Vec<Vec<usize>> = (0..parts)
        .map(|k| which.iter().copied().skip(k).step_by(parts).collect())
        .collect();
    type Ran = Result<(Vec<usize>, Vec<certify::Lines>, String), String>;
    let results: Vec<Ran> = std::thread::scope(|scope| {
        let handles: Vec<_> = chunks
            .iter()
            .map(|chunk| {
                let texts: Vec<&str> = chunk.iter().map(|&i| scripts[i]).collect();
                scope.spawn(move || {
                    let (file, lines) = certify::file(&texts, tactic);
                    let mut child = std::process::Command::new(&lean[0])
                        .args(&lean[1..])
                        .arg("--stdin")
                        .stdin(std::process::Stdio::piped())
                        .stdout(std::process::Stdio::piped())
                        .stderr(std::process::Stdio::piped())
                        .spawn()
                        .map_err(|e| format!("cannot start Lean ({}): {e}", lean.join(" ")))?;
                    let mut stdin = child.stdin.take().expect("piped");
                    let writer = std::thread::spawn(move || stdin.write_all(file.as_bytes()));
                    let output = child
                        .wait_with_output()
                        .map_err(|e| format!("Lean did not finish: {e}"))?;
                    let _ = writer.join();
                    let text = format!(
                        "{}{}",
                        String::from_utf8_lossy(&output.stdout),
                        String::from_utf8_lossy(&output.stderr)
                    );
                    Ok((chunk.clone(), lines, text))
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| {
                h.join()
                    .unwrap_or_else(|_| Err("Lean's runner panicked".into()))
            })
            .collect()
    });
    let mut out = Vec::new();
    for result in results {
        let (chunk, lines, output) = result?;
        let errors = certify::error_lines(&output);
        // An error outside every theorem (the preamble, or Lean itself)
        // fails the whole run.
        let inside = |l: &usize| lines.iter().flatten().any(|(s, e)| (s..=e).contains(&l));
        if let Some(l) = errors.iter().find(|l| !inside(l)) {
            return Err(format!("Lean rejected line {l} of the proofs:\n{output}"));
        }
        if errors.is_empty() && output.contains("error") {
            return Err(format!("Lean could not check the proofs:\n{output}"));
        }
        for (&i, at) in chunk.iter().zip(&lines) {
            out.push((
                i,
                match at {
                    Err(why) => Outcome::CannotState(why.clone()),
                    Ok((start, end)) if errors.iter().any(|l| (start..=end).contains(&l)) => {
                        Outcome::NotProved
                    }
                    Ok(_) => Outcome::Rechecked,
                },
            ));
        }
    }
    Ok(out)
}

/// How to run Lean: `ENTIA_LEAN` when it is set, else the release
/// `certify::LEAN_VERSION` through elan when elan is installed, else
/// `lean`; it must be that release.
#[cfg(feature = "prover")]
fn lean_command() -> Result<Vec<String>, String> {
    use entia_prove::certify::LEAN_VERSION;
    let runs = |cmd: &[String]| {
        std::process::Command::new(&cmd[0])
            .args(&cmd[1..])
            .arg("--version")
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
    };
    let candidates: Vec<Vec<String>> = match std::env::var("ENTIA_LEAN") {
        Ok(cmd) => vec![cmd.split_whitespace().map(String::from).collect()],
        Err(_) => vec![
            [
                "elan",
                "run",
                &format!("leanprover/lean4:v{LEAN_VERSION}"),
                "lean",
            ]
            .map(String::from)
            .to_vec(),
            vec!["lean".to_string()],
        ],
    };
    let mut seen = Vec::new();
    for cmd in candidates.into_iter().filter(|c| !c.is_empty()) {
        if let Some(version) = runs(&cmd) {
            if version.contains(&format!("version {LEAN_VERSION}")) {
                return Ok(cmd);
            }
            seen.push(format!("`{}` is {}", cmd.join(" "), version.trim()));
        }
    }
    Err(format!(
        "--certify needs Lean {LEAN_VERSION}: install elan (https://github.com/leanprover/elan), \
         or set ENTIA_LEAN to a `lean` of that release{}",
        match seen.is_empty() {
            true => String::new(),
            false => format!(" ({})", seen.join("; ")),
        }
    ))
}

/// A tool built without the prover accepts only programs with nothing to
/// prove.
#[cfg(not(feature = "prover"))]
struct Proved;

#[cfg(not(feature = "prover"))]
fn recheck(_: Vec<Proved>) -> Result<Vec<Diagnostic>, String> {
    Err("--certify needs the prover, and this `entia` was built without it".into())
}

#[cfg(not(feature = "prover"))]
fn prove(
    program: &entia_check::run::Program,
    _certify: bool,
) -> Result<(Vec<Diagnostic>, Vec<Proved>), String> {
    if program.invariants.is_empty()
        && program
            .functions
            .iter()
            .all(|f| f.requires.is_empty() && f.refined.ensures.is_empty())
    {
        return Ok((Vec::new(), Vec::new()));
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
    run: Option<&entia_check::run::Program>,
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
    let mut input = serde_json::to_value(program).expect("Core IR serializes");
    if let (Some(run), Some(object)) = (run, input.as_object_mut()) {
        object.insert(
            "run".to_string(),
            serde_json::to_value(run).expect("the run form serializes"),
        );
    }
    let input = serde_json::to_vec(&input).expect("JSON serializes");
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
                            format!("{list} ({entities}).{dimension}: {from} to {to}{via}")
                        }
                        (Some(list), None, None) => format!("{list}: {entities}"),
                        (None, _, Some(from)) => format!("{dimension}: {from} to {to}{via}"),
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
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
        }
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
         import what you use, as in `import standard {{ value Int }}`, in a folder's imports.entia (or in \
         imports.shared.entia for it and every folder below)"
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
