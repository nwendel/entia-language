//! The `entia` command. Every `<dir>` is optional and defaults to the
//! current folder (SPEC.md §1.2).
//!
//! - `entia check [<dir>] [--format json|text]` (SPEC.md §1.2, §10): lexes,
//!   parses and checks every `.entia` file under `<dir>`.
//! - `entia format [--check] <path>...` (SPEC.md §8.1): rewrites files into
//!   the canonical layout, or lists the files that are not canonical.
//! - `entia core <dir>` (SPEC.md §11): prints the run form of an accepted
//!   program as JSON.
//! - `entia build [<dir>]` and `entia run [<dir>] [<command>]` (SPEC.md
//!   §12.1): compile an accepted program to WebAssembly and run a command;
//!   `entia run` without a command lists the program's commands.
//! - `entia --executor "<command>" run ...` (SPEC.md §12.7): runs the command
//!   with an external executor of the run form instead of the compiled
//!   module (the conformance suite uses this to run the Lean reference).

mod constants;
mod faith;
mod json;
mod progress;
mod stores;
use entia_check::imports::StandardState;
use entia_check::run::{export_name, is_one_word};
use entia_diagnostics::{CanFail, Diagnostic, OTHER, Report, Verdict, unmarked};
use entia_syntax::ast::called_name;
use entia_syntax::{ParsedFile, parse_source};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: entia check [<dir>] [--format json|text] [--certify]\n       entia run [<dir>] [<command> [<argument>...]] [--trace] [--compact]\n       entia build [<dir>] [-o <file.wasm>] [--certify]\n       entia format [--check] [<path>...]\n       entia new <folder>\n       entia library add|update standard [<dir>]\n       entia core [<dir>]\n       entia help | --version\n<dir> defaults to the current folder. Before the command: [--audit] [--executor \"<cmd>\"]";

const HELP: &str = "entia: the Entia developer tool\n\n  entia check            check the program in the current folder\n  entia run              list the commands you can run\n  entia run <command>    run a command and print the result as JSON\n  entia build            write <folder>.wasm, the WebAssembly module\n  entia format           put every .entia file in the canonical layout\n  entia new <folder>     start a program, with the standard library\n  entia library update standard   replace the standard library with this entia's\n\nEvery command also takes a folder: `entia run examples/orders shipOrder`.\n";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Json,
    Text,
}

/// How much stack a run may use: a value may hold itself, and is compared and
/// written by calls inside each other (SPEC.md §12.8).
const RUN_STACK: usize = 16 << 20;

fn main() -> ExitCode {
    // With room for a run, and for what looks into deep values around it.
    (std::thread::Builder::new().stack_size(16 * RUN_STACK))
        .spawn(command_line)
        .expect("a thread")
        .join()
        .unwrap_or(ExitCode::from(101))
}

fn command_line() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut executor: Option<Vec<String>> = None;
    let mut audit = false;
    if args.first().is_some_and(|a| a == "--audit") {
        audit = true;
        args.remove(0);
    }
    if args.first().is_some_and(|a| a == "--executor") {
        let mut command: Vec<String> = match args.get(1) {
            Some(command) => command.split_whitespace().map(String::from).collect(),
            None => Vec::new(),
        };
        if command.is_empty() {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
        if audit {
            // The executor also checks what the run gives (SPEC.md §12.7).
            command.push("--audit".to_string());
        }
        executor = Some(command);
        args.drain(..2);
    }
    if args
        .first()
        .is_some_and(|a| matches!(a.as_str(), "check" | "build" | "run"))
    {
        progress::start();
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
        Some((command, rest)) if command == "check" => run_check(rest),
        Some((command, rest)) if command == "format" => run_format(rest),
        Some((command, rest)) if command == "core" => run_core(rest),
        Some((command, rest)) if command == "new" => run_new(rest),
        Some((command, rest)) if command == "library" => run_library(rest),
        Some((command, rest)) if command == "build" => run_build(rest),
        Some((command, rest)) if command == "run" => run_run(rest, executor.as_deref()),
        Some((command, _)) => Err(format!("unknown command `{command}`\n{USAGE}")),
        None => Err(format!("{HELP}\n{USAGE}")),
    };
    match result {
        Ok(true) => ExitCode::from(0),
        Ok(false) => ExitCode::from(1),
        Err(message) => {
            progress::clear();
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}

// ---- check -------------------------------------------------------------

fn run_check(args: &[String]) -> Result<bool, String> {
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
    let report = check(&dir, certify)?;
    progress::clear();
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
    let dir = match args {
        [] => ".",
        [dir] if !dir.starts_with("--") => dir.as_str(),
        _ => return Err(USAGE.to_string()),
    };
    let front = front_end(Path::new(dir))?;
    if front.has_errors() {
        print_text(&Report::new(front.diagnostics));
        return Ok(false);
    }
    let program = front.with_files(entia_check::run::elaborate);
    println!(
        "{}",
        serde_json::to_string_pretty(&program).expect("the run form serializes")
    );
    Ok(true)
}

// ---- build and run (SPEC.md §12) -----------------------------------------

/// Checks the program like `entia check` and gives its run form, with what
/// the check took on faith (SPEC.md §7.59). `Ok(None)` when it is rejected
/// (the diagnostics are printed).
fn accepted(
    dir: &Path,
    certify: bool,
) -> Result<Option<(entia_check::run::Program, Vec<entia_diagnostics::Faith>)>, String> {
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
    let (report, checked) = check_program(dir, certify)?;
    let (Verdict::Accepted, Some(program)) = (report.verdict, checked) else {
        print_text(&report);
        return Ok(None);
    };
    // The program as the check left it: the steps as they were proved,
    // for the reference's audit, and every constant worked out.
    progress::show("Compiling");
    debug_assert!(can_all_run(&program));
    Ok(Some((program, report.taken_on_faith)))
}

fn run_build(args: &[String]) -> Result<bool, String> {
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
    let Some((program, faith)) = accepted(dir, certify)? else {
        return Ok(false);
    };
    let module = entia_codegen::compile(&program);
    std::fs::write(&out, &module).map_err(|e| format!("cannot write {out}: {e}"))?;
    let commands: Vec<&str> = program.commands.iter().map(|c| c.name.as_str()).collect();
    progress::clear();
    print!("{}", faith::text(&faith));
    println!(
        "wrote {out}: {} bytes, {} command(s){}{}",
        module.len(),
        commands.len(),
        if commands.is_empty() { "" } else { ": " },
        commands.join(", ")
    );
    Ok(true)
}

fn run_run(args: &[String], executor: Option<&[String]>) -> Result<bool, String> {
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
    // command in the current folder; the command's arguments follow it (SPEC.md §7.26.6).
    let (dir, command, arguments) = match positional.as_slice() {
        [] => (".", None, &[][..]),
        [one] if Path::new(one.as_str()).is_dir() => (one.as_str(), None, &[][..]),
        [dir, command, rest @ ..] if Path::new(dir.as_str()).is_dir() => {
            (dir.as_str(), Some(command.as_str()), rest)
        }
        [command, rest @ ..] => (".", Some(command.as_str()), rest),
    };
    let Some((program, _)) = accepted(Path::new(dir), false)? else {
        return Ok(false);
    };
    // What can be run: the commands, then the functions without parameters
    // (SPEC.md §12.8).
    // A constant of the program that a library has too comes before that
    // one, by the same name.
    let runnable = || -> Vec<String> {
        let functions = (program.functions.iter()).filter(|f| f.params.is_empty());
        let mut names: Vec<String> = (program.commands.iter())
            .filter(|c| c.refined.params.iter().all(is_one_word))
            .map(|c| c.name.clone())
            .chain(functions.filter_map(|f| Some(unmarked(&export_name(&f.name)?).into_owned())))
            .collect();
        let mut seen = std::collections::HashSet::new();
        names.retain(|name| seen.insert(name.clone()));
        names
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
    if let Some(effects) = program.commands.iter().find(|c| c.name == command) {
        // A command that takes a value that is no plain word runs only when
        // another command calls it (SPEC.md §7.52.1).
        if let Some((param, ty)) = (effects.params.iter())
            .zip(&effects.refined.params)
            .find(|(_, ty)| !is_one_word(ty))
        {
            return Err(format!(
                "`{command}` takes `{}: {}`, which cannot be typed after `entia run`: an \
                 argument is one word, an `Int`, a `Decimal`, a `String`, a `Bool`, a `Date` or \
                 an `Instant`, a refinement of one, or an identity that holds one; `{command}` \
                 runs when another command calls it",
                param.name,
                unmarked(&ty.text())
            ));
        }
    }
    if !runnable().iter().any(|name| name == command) {
        if let Some(function) = (program.functions.iter()).find(|f| called_name(&f.name) == command)
            && function.role == entia_check::run::Role::Plain
            && !function.params.is_empty()
        {
            return Err(format!(
                "the function `{command}` takes parameters; only a function without parameters \
                 can be run (call it from one)"
            ));
        }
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
    if let Some(effects) = program.commands.iter().find(|c| c.name == command) {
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
            let input = serde_json::to_value(&program).expect("the run form serializes");
            return external_console(
                external,
                &input,
                Path::new(dir),
                command,
                arguments,
                (trace, compact),
            );
        }
        let module = entia_codegen::compile_to_run(&program, &[command]);
        return console(&module, Path::new(dir), command, arguments, trace, compact)
            .map_err(|e| format!("cannot run: {e:?}"));
    }
    // A function without parameters (SPEC.md §12.8).
    if !arguments.is_empty() {
        return Err(format!(
            "`{command}` is a function; it takes no arguments\n{USAGE}"
        ));
    }
    let mut named = (program.functions.iter())
        .filter(|f| f.params.is_empty())
        .filter_map(|f| Some((f.name.as_str(), export_name(&f.name)?)))
        .filter(|(_, export)| unmarked(export) == command);
    let first = named.next().expect("one that can be run");
    let (name, export) = (named.find(|(name, _)| name.contains(OTHER))).unwrap_or(first);
    let output = match executor {
        Some(external) => {
            let input = serde_json::to_value(&program).expect("the run form serializes");
            unmarked(&external_execute(external, &input, name, trace)?).into_owned()
        }
        None => {
            let module = entia_codegen::compile_to_run(&program, &[&export]);
            execute(&module, &export, trace).map_err(|e| format!("cannot run: {e:?}"))?
        }
    };
    let failed = output.contains("\"result\":\"failed\"");
    progress::clear();
    println!("{}", if compact { output } else { pretty(&output) });
    Ok(!failed)
}

/// What every module needs of Wasmtime.
fn config() -> wasmtime::Config {
    let mut config = wasmtime::Config::new();
    config
        .wasm_gc(true)
        .wasm_function_references(true)
        // Runs are not async; Wasmtime compares the two all the same.
        .async_stack_size(2 * RUN_STACK)
        .max_wasm_stack(RUN_STACK);
    config
}

/// Whether the module of the whole program is one that WebAssembly allows. A
/// check or a run makes only what it runs, so the tests ask this of the rest,
/// in builds with debug assertions.
fn can_all_run(program: &entia_check::run::Program) -> bool {
    let engine = wasmtime::Engine::new(&config()).expect("a configuration it allows");
    let module = entia_codegen::compile(program);
    if let Err(e) = wasmtime::Module::validate(&engine, &module) {
        panic!("the module of the whole program is not valid: {e:?}");
    }
    true
}

/// Runs an exported function of a module in Wasmtime and returns the JSON
/// it leaves in memory (SPEC.md §12.5).
fn execute(module: &[u8], command: &str, trace: bool) -> wasmtime::Result<String> {
    Runner::new(module)?.run_with(command, trace)
}

/// A module compiled once, to run several of its exports: each run gets a
/// fresh instance.
struct Runner {
    engine: wasmtime::Engine,
    module: wasmtime::Module,
    /// How much each run may do; without, as much as it needs.
    fuel: Option<u64>,
}

impl Runner {
    fn new(module: &[u8]) -> wasmtime::Result<Runner> {
        Runner::configured(module, None, false)
    }

    /// For working out constants while the program is built: compiled in
    /// a time that grows only with the size of the code (a constant with
    /// thousands of items is one big function), and with `fuel` when it
    /// has a budget.
    fn for_constants(module: &[u8], fuel: Option<u64>) -> wasmtime::Result<Runner> {
        Runner::configured(module, fuel, true)
    }

    fn configured(module: &[u8], fuel: Option<u64>, quick: bool) -> wasmtime::Result<Runner> {
        use wasmtime::{Engine, Module, RegallocAlgorithm};
        let mut config = config();
        config.consume_fuel(fuel.is_some());
        if quick {
            config
                .cranelift_regalloc_algorithm(RegallocAlgorithm::SinglePass)
                .cranelift_opt_level(wasmtime::OptLevel::None);
        }
        let engine = Engine::new(&config)?;
        let module = Module::new(&engine, module)?;
        Ok(Runner {
            engine,
            module,
            fuel,
        })
    }

    fn run(&self, command: &str) -> wasmtime::Result<String> {
        self.run_with(command, false)
    }

    fn run_with(&self, command: &str, trace: bool) -> wasmtime::Result<String> {
        use wasmtime::{Linker, Store};
        let mut store = Store::new(&self.engine, ());
        if let Some(fuel) = self.fuel {
            store.set_fuel(fuel)?;
        }
        // The module imports the host functions of every effect a
        // command uses; a command whose `uses` names none never calls them.
        let mut linker = Linker::new(&self.engine);
        linker.define_unknown_imports_as_traps(&self.module)?;
        let instance = linker.instantiate(&mut store, &self.module)?;
        let run = instance.get_typed_func::<i32, i32>(&mut store, command)?;
        let length = match run.call(&mut store, i32::from(trace)) {
            Err(error) if stores::TooDeep::is(&error) => {
                return Ok(format!(
                    "{{\"function\":{},\"result\":\"failed\",\"failure\":{{\"name\":\"TooDeep\"}}}}",
                    json::quoted(&unmarked(command))
                ));
            }
            length => length? as usize,
        };
        let memory = instance
            .get_memory(&mut store, entia_codegen::MEMORY)
            .expect("the module exports its memory");
        Ok(String::from_utf8_lossy(&memory.data(&store)[..length]).into_owned())
    }
}

/// What the console host keeps while a command runs.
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
        .get_export(entia_codegen::MEMORY)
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
        .get_export(entia_codegen::MEMORY)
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

/// Runs a command with the console host (SPEC.md §7.26.6):
/// what it writes goes to standard output, what it reads comes from
/// standard input. `Ok(false)` when it failed; the failure is the last
/// line written.
fn console(
    module: &[u8],
    dir: &Path,
    command: &str,
    arguments: &[&String],
    trace: bool,
    compact: bool,
) -> wasmtime::Result<bool> {
    use wasmtime::{Caller, Engine, Linker, Module, Store};
    let engine = Engine::new(&config())?;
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
        |mut caller: Caller<'_, Console>, index: i32, length: i32| -> wasmtime::Result<i32> {
            let ty = String::from_utf8_lossy(&read_memory(&mut caller, length)?).into_owned();
            let console = caller.data_mut();
            let word = &console.arguments[usize::try_from(index)?];
            Ok(console.stores.argument(word, &ty))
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
    let run = instance.get_typed_func::<i32, i32>(&mut store, command)?;
    // The command talks to the console from here on.
    progress::stop();
    let length = match run.call(&mut store, i32::from(trace)) {
        Ok(length) => length,
        // A store that cannot be read fails the command and changes
        // nothing (SPEC.md §7.28.6).
        Err(error) => {
            let failure = match store.data_mut().stores.broken.take() {
                Some(reason) => format!(
                    "\"BrokenDatabase\",\"fields\":{{\"reason\":{}}}",
                    json::quoted(&reason)
                ),
                // Nor does a value that nests too deep (SPEC.md §12.8).
                None if stores::TooDeep::is(&error) => "\"TooDeep\"".to_string(),
                None => return Err(error),
            };
            {
                let mut steps = String::new();
                if trace {
                    let trace = entia_codegen::TRACE;
                    let trace = instance.get_typed_func::<(), i32>(&mut store, trace)?;
                    let length = usize::try_from(trace.call(&mut store, ())?)?;
                    let memory = instance.get_memory(&mut store, entia_codegen::MEMORY);
                    let memory = memory.expect("the module exports its memory");
                    let written = String::from_utf8_lossy(&memory.data(&store)[..length]);
                    steps = format!("\"trace\":[{written}],");
                }
                let failure = format!(
                    "{{\"command\":{},\"result\":\"failed\",\"failure\":{{\"name\":\
                     {failure}}},{steps}\"aggregates\":[]}}",
                    json::quoted(command),
                );
                let mut line = String::new();
                if !store.data().at_line_start {
                    line.push('\n');
                }
                line.push_str(&if compact { failure } else { pretty(&failure) });
                line.push('\n');
                put(store.data_mut(), line.as_bytes())?;
                return Ok(false);
            }
        }
    };
    if length == 0 {
        // What the command did to its stores was kept by the commits the
        // module called (SPEC.md §7.32.2); it has nothing to print.
        return Ok(true);
    }
    // The result (SPEC.md §12.4): after what the command wrote, on a line
    // of its own.
    let memory = instance
        .get_memory(&mut store, entia_codegen::MEMORY)
        .expect("the module exports its memory");
    let result =
        String::from_utf8_lossy(&memory.data(&store)[..usize::try_from(length)?]).into_owned();
    let failed = result.starts_with(&format!(
        "{{\"command\":{},\"result\":\"failed\"",
        json::quoted(command)
    ));
    let mut line = String::new();
    if !store.data().at_line_start {
        line.push('\n');
    }
    line.push_str(&if compact { result } else { pretty(&result) });
    line.push('\n');
    put(store.data_mut(), line.as_bytes())?;
    Ok(!failed)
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
                let kept = text(&mut caller, length)?;
                caller.data_mut().stores.save(store, &kept)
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
        linker.func_wrap(
            store,
            "delete",
            move |mut caller: C<'_>, length: i32| -> wasmtime::Result<i32> {
                let id = text(&mut caller, length)?;
                caller.data_mut().stores.delete(store, &id)
            },
        )?;
        // What the run made of an aggregate the store has (SPEC.md §7.28.2).
        linker.func_wrap(
            store,
            "change",
            move |mut caller: C<'_>, length: i32| -> wasmtime::Result<()> {
                let now = text(&mut caller, length)?;
                caller.data_mut().stores.change(store, &now)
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
    // What a caught command stored is undone (SPEC.md §7.60.5).
    linker.func_wrap("entia", "mark", |mut caller: C<'_>| {
        caller.data_mut().stores.mark();
    })?;
    linker.func_wrap("entia", "undo", |mut caller: C<'_>| {
        caller.data_mut().stores.undo();
    })?;
    linker.func_wrap("entia", "keep", |mut caller: C<'_>| {
        caller.data_mut().stores.keep();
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
    for (name, read) in [
        ("text", stores::Stores::text as fn(&mut stores::Stores) -> _),
        ("decimal", stores::Stores::decimal),
        ("date", stores::Stores::date),
        ("instant", stores::Stores::instant),
    ] {
        linker.func_wrap(
            "entia",
            name,
            move |mut caller: C<'_>| -> wasmtime::Result<i32> {
                let text = read(&mut caller.data_mut().stores)?;
                write_memory(&mut caller, text.as_bytes())
            },
        )?;
    }
    linker.func_wrap(
        "entia",
        "case",
        |mut caller: C<'_>| -> wasmtime::Result<i32> {
            let name = caller.data_mut().stores.case()?;
            write_memory(&mut caller, name.as_bytes())
        },
    )?;
    linker.func_wrap("entia", "count", |mut caller: C<'_>| {
        caller.data_mut().stores.count()
    })?;
    linker.func_wrap(
        "entia",
        "broken",
        |mut caller: C<'_>| -> wasmtime::Result<()> { Err(caller.data_mut().stores.undeclared()) },
    )?;
    Ok(())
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
    // The child has the terminal from here on.
    progress::stop();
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

/// Runs a command with an external executor (SPEC.md §12.7):
/// the run form as JSON on the first line of its standard input, then what
/// this process reads, `run <command> --folder <folder> --arguments
/// <argument>...` as arguments, `folder` being the program's, where
/// `FileDb` keeps its file; what the command writes goes straight to standard output.
/// `Ok(false)` when the command failed (exit code 1).
fn external_console(
    executor: &[String],
    program: &serde_json::Value,
    folder: &Path,
    command: &str,
    arguments: &[&String],
    (trace, compact): (bool, bool),
) -> Result<bool, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    // The child has the terminal from here on.
    progress::stop();
    let mut child = Command::new(&executor[0])
        .args(&executor[1..])
        .arg("run")
        .arg(command)
        .args(trace.then_some("--trace"))
        .args(compact.then_some("--compact"))
        .arg("--folder")
        .arg(folder)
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
    // What nests deeper stays on one line: with the blanks before each it
    // would take as much as the square of its depth.
    let newline = |out: &mut String, depth: usize| {
        if depth <= json::DEPTH {
            out.push('\n');
            out.push_str(&"  ".repeat(depth));
        }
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
        let files = entia_check::program_files(
            self.lowered
                .iter()
                .map(|(path, syntax)| (path.as_str(), syntax)),
        );
        f(&files)
    }
}

fn front_end(dir: &Path) -> Result<FrontEnd, String> {
    let files = source_files(dir)?;
    if !files.is_empty() {
        restore_standard(dir);
    }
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
    for (relative, path) in files {
        let bytes =
            std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let file = parse_source(&relative, &bytes);
        parsed.push((relative, file));
    }
    let mut diagnostics: Vec<Diagnostic> = Vec::new();
    let syntaxes =
        entia_check::names::lower(&parsed.iter().map(|(_, file)| file).collect::<Vec<_>>());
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
    entia_check::only_reasons(&mut front.diagnostics);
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
fn check(dir: &Path, certify: bool) -> Result<Report, String> {
    Ok(check_program(dir, certify)?.0)
}

/// `check` and, for an accepted program, its run form as it was proved: with
/// every constant worked out.
fn check_program(
    dir: &Path,
    certify: bool,
) -> Result<(Report, Option<entia_check::run::Program>), String> {
    progress::show("Checking");
    let mut front = front_end(dir)?;
    let mut checked = None;
    let mut faith_done = None;
    let mut elaborated = None;
    if !front.has_errors() {
        let mut program = front.with_files(entia_check::run::elaborate);
        front.diagnostics.extend(program.held.iter().cloned());
        // The state checker takes every entity given to an aggregate as new.
        front
            .diagnostics
            .extend(entia_check::belongs::check(&mut program));
        elaborated = Some(program);
    }
    if !front.has_errors()
        && let Some(program) = &mut elaborated
    {
        progress::show("Checking the states");
        // It gives the warnings, an error for what it cannot follow, and runs
        // to try for a rule that is not proved (SPEC.md §7.8, §7.9).
        let checked = entia_check::model::check(program);
        front.diagnostics.extend(checked.diagnostics);
        program.broken = checked.broken;
    }
    // Then, still without errors, the proofs of SPEC.md §7.19. The
    // constants are worked out first, and their runs check their rules;
    // then the rest is proved once, with their values (SPEC.md §7.42.6,
    // §7.42.6.2).
    if !front.has_errors()
        && let Some(mut program) = elaborated
    {
        let constants = constants::indices(&program);
        // What the program reaches, before the constants are worked out:
        // their values come from the compiled code too (SPEC.md §7.59.3).
        let reached = entia_check::intrinsics::reached(&program);
        // Rules that can never all be true: every proof of what has them would
        // be of nothing (SPEC.md §7.64).
        progress::show("Checking that the rules can be kept");
        let contradictions = contradictions(&program);
        // What the solver proved, for Lean to re-check (`--certify`).
        let mut proved = Vec::new();
        // With `--certify`, the program as it is before the constants are
        // worked out: the Lean reference runs them again (SPEC.md
        // §7.42.6.2).
        let unfolded = certify.then(|| program.clone());
        if !constants.is_empty() {
            progress::show("Working out the constants");
        }
        let folded = check_constants(&front, &mut program)?;
        let checked_by_run = folded.worked_out.clone();
        let ran_rules: Vec<String> = folded
            .ran_rules
            .iter()
            .map(|&k| run_name(&program.functions[k].name))
            .collect();
        let mut failed = folded.diagnostics;
        // A run that trapped met a rule broken inside a function or lambda
        // it calls: those are proved for all their inputs, so the proofs
        // of the rest (and else of the constant as written) say where.
        if failed.is_empty()
            && let Some((_, message)) = folded.trapped.first()
        {
            let (found, _) = prove(&program, Part::Except(&constants))?;
            let mut errors = errors_of(&found);
            if !errors {
                let only: Vec<usize> = folded.trapped.iter().map(|(k, _)| *k).collect();
                let (more, _) = prove(&program, Part::Only(&only))?;
                errors = errors_of(&more);
                front.diagnostics.extend(more);
            }
            if !errors && contradictions.is_empty() {
                return Err(message.clone());
            }
            front.diagnostics.extend(found);
        }
        // A constant whose rules its run did not check is proved as
        // written, and then worked out (SPEC.md §7.42.6.2).
        let mut own = folded.own;
        let mut left: &[usize] = &folded.as_written;
        if failed.is_empty() && !front.has_errors() && !folded.as_written.is_empty() {
            let (found, all) = prove(&program, Part::Only(&folded.as_written))?;
            proved.extend(all);
            let errors = errors_of(&found);
            front.diagnostics.extend(found);
            if !errors {
                let more = work_out_constants(&front, &mut program, &folded.as_written)?;
                failed = more.diagnostics;
                own.extend(more.own);
                left = &[];
            }
        }
        failed.extend(constants::where_kept(&program, own, left));
        if failed.is_empty() && !front.has_errors() {
            let (found, all) = prove(&program, Part::Except(&constants))?;
            front.diagnostics.extend(found);
            proved.extend(all);
        } else {
            front.diagnostics.extend(failed);
        }
        front.diagnostics = contradictions.with(front.diagnostics);
        // What the proofs rest on that no Lean proof checked (SPEC.md
        // §7.59), before the proofs go to Lean.
        // Only the proofs the program relies on: of its own declarations
        // and of those of the standard library it reaches.
        let relied: Vec<&Proved> = proved
            .iter()
            .filter(|p| reached.relies_on(&p.path))
            .collect();
        let done = faith::Done {
            proofs: relied.len(),
            certify,
            unproved_facts: unproved_facts(&relied),
            texts_worked_out: texts_worked_out(&relied),
            ran_rules,
            intrinsics: reached.intrinsics.into_iter().collect(),
        };
        if certify && !front.has_errors() {
            progress::show("Re-checking the proofs with Lean");
            let unfolded = unfolded.expect("kept with --certify");
            let spans = constant_spans(&front);
            let (constants, proofs) = std::thread::scope(|scope| {
                let constants =
                    scope.spawn(|| recheck_constants(&unfolded, &checked_by_run, &spans));
                let proofs = recheck(proved);
                (
                    constants
                        .join()
                        .unwrap_or_else(|_| Err("the re-check of the constants panicked".into())),
                    proofs,
                )
            });
            // Lean that stops says so for the proofs first, as before.
            let proofs = proofs?;
            front.diagnostics.extend(constants?);
            front.diagnostics.extend(proofs);
        }
        checked = Some(program);
        faith_done = Some(done);
    }
    let mut report = Report::new(front.diagnostics);
    let accepted = report.verdict == Verdict::Accepted;
    if accepted && let Some(program) = &checked {
        let failing = program.commands.iter().filter(|c| !c.fails.is_empty());
        report.can_fail = failing
            .map(|c| CanFail {
                command: c.name.clone(),
                failures: (c.fails.iter()).map(|f| unmarked(f).into_owned()).collect(),
            })
            .collect();
    }
    if accepted && let Some(done) = faith_done {
        report.taken_on_faith = faith::list(done);
    }
    Ok((report, checked.filter(|_| accepted)))
}

/// Whether any of these is an error.
fn errors_of(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .any(|d| d.severity == entia_diagnostics::Severity::Error)
}

/// How much a run that checks the rules of a constant may do (wasm fuel,
/// about one unit per instruction, the same on every machine): about a
/// second. A run that needs more is too long to check the rules; the
/// constant is then proved as written (SPEC.md §7.42.6.2).
const CHECK_FUEL: u64 = 1_000_000_000;

/// Works out every constant of an accepted program with a run that checks
/// its rules, and puts its value in its body (SPEC.md §7.42.6,
/// §7.42.6.2); what fails or breaks a rule is reported, and a constant
/// whose run is too long, or that calls a constructor, stays as written.
fn check_constants(
    front: &FrontEnd,
    program: &mut entia_check::run::Program,
) -> Result<constants::Folded, String> {
    let checked = constants::indices(program);
    if checked.is_empty() {
        return Ok(constants::Folded {
            diagnostics: Vec::new(),
            as_written: Vec::new(),
            trapped: Vec::new(),
            own: Vec::new(),
            worked_out: Vec::new(),
            ran_rules: Vec::new(),
        });
    }
    debug_assert!(can_all_run(program));
    let (module, checks) = entia_codegen::compile_checked(program, &checked);
    let runner = Runner::for_constants(&module, Some(CHECK_FUEL))
        .map_err(|e| format!("cannot work out the constants: {e:?}"))?;
    let spans = constant_spans(front);
    // What a constructor needs is proved, not run, and so is what holds of
    // whatever a function is given.
    let makes: Vec<String> = checked
        .iter()
        .filter(|&&k| program.calls_constructor(k) || program.asks_for_every(k))
        .map(|&k| program.functions[k].name.clone())
        .collect();
    constants::fold(
        program,
        None,
        &checks,
        |name| {
            if makes.iter().any(|n| n == name) {
                return constants::Run::Proved;
            }
            match runner.run(&run_name(name)) {
                Ok(output) => constants::Run::Output(output),
                Err(e)
                    if e.downcast_ref::<wasmtime::Trap>() == Some(&wasmtime::Trap::OutOfFuel) =>
                {
                    constants::Run::Proved
                }
                Err(e) => constants::Run::Trapped(format!("cannot work out `{name}`: {e:?}")),
            }
        },
        |name| span_of(&spans, name),
    )
}

/// Works out the constants `only` names (at least one) of an
/// accepted program, and puts the value of each in its body (SPEC.md
/// §7.42.6); what fails is reported.
fn work_out_constants(
    front: &FrontEnd,
    program: &mut entia_check::run::Program,
    only: &[usize],
) -> Result<constants::Folded, String> {
    let run: Vec<String> = (constants::indices(program).into_iter())
        .filter(|k| only.contains(k))
        .map(|k| run_name(&program.functions[k].name))
        .collect();
    let run: Vec<&str> = run.iter().map(String::as_str).collect();
    let module = entia_codegen::compile_constants(program, &run);
    let runner =
        Runner::new(&module).map_err(|e| format!("cannot work out the constants: {e:?}"))?;
    let spans = constant_spans(front);
    constants::fold(
        program,
        Some(only),
        &[],
        |name| match runner.run(&run_name(name)) {
            Ok(output) => constants::Run::Output(output),
            Err(e) => constants::Run::Trapped(format!("cannot work out `{name}`: {e:?}")),
        },
        |name| span_of(&spans, name),
    )
    .and_then(|folded| match folded.trapped.first() {
        Some((_, message)) => Err(message.clone()),
        None => Ok(folded),
    })
}

/// The name by which the function that a constant is runs.
fn run_name(name: &str) -> String {
    export_name(name).unwrap_or_else(|| name.to_string())
}

/// The place of the name of each constant, by the function it is.
fn constant_spans(front: &FrontEnd) -> Vec<(String, entia_diagnostics::Span)> {
    front.with_files(|files| {
        files
            .iter()
            .filter_map(|f| {
                let constant = f.syntax.constant.as_ref()?;
                Some((constant.function_name(), constant.span()))
            })
            .collect()
    })
}

fn span_of(spans: &[(String, entia_diagnostics::Span)], name: &str) -> entia_diagnostics::Span {
    spans
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, span)| *span)
        .unwrap_or(entia_diagnostics::Span {
            start: entia_diagnostics::Position { line: 1, column: 1 },
            end: entia_diagnostics::Position { line: 1, column: 1 },
        })
}

#[cfg(feature = "prover")]
use entia_prove::contradictions;

/// A tool without the prover accepts only programs without rules.
#[cfg(not(feature = "prover"))]
fn contradictions(_: &entia_check::run::Program) -> Contradictions {
    Contradictions
}

#[cfg(not(feature = "prover"))]
struct Contradictions;

#[cfg(not(feature = "prover"))]
impl Contradictions {
    fn is_empty(&self) -> bool {
        true
    }

    fn with(self, all: Vec<Diagnostic>) -> Vec<Diagnostic> {
        all
    }
}

#[cfg(feature = "prover")]
type Proved = entia_prove::certify::Proved;
#[cfg(feature = "prover")]
use entia_prove::Part;

/// Which obligations to prove: a tool without the prover has none to
/// tell apart.
#[cfg(not(feature = "prover"))]
#[derive(Clone, Copy)]
enum Part<'a> {
    #[allow(dead_code)]
    Except(&'a [usize]),
    #[allow(dead_code)]
    Only(&'a [usize]),
}

/// The proofs of `part`, and with `certify` every obligation the solver
/// proved.
#[cfg(feature = "prover")]
fn prove(
    program: &entia_check::run::Program,
    part: Part<'_>,
) -> Result<(Vec<Diagnostic>, Vec<Proved>), String> {
    let progress = |at: entia_prove::Progress| {
        let what = format!("Proving {} of {}", at.done, at.total);
        match at.done {
            0 => progress::show(&what),
            _ => progress::update(&what),
        }
    };
    Ok(entia_prove::prove_part_with(program, part, &progress))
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
    let proved = certify::relied_on(proved);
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
    let outcome = certify::recheck(&certify::lean_command()?, &scripts)?;
    use certify::Outcome;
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

/// Has the Lean reference run again every constant whose compiled run
/// checked its rules, with the same checks (SPEC.md §7.42.6.2): one that
/// it does not run to the value the compiled run gave is `E0314`.
#[cfg(feature = "prover")]
fn recheck_constants(
    program: &entia_check::run::Program,
    constants: &[(usize, entia_check::run::Expr)],
    spans: &[(String, entia_diagnostics::Span)],
) -> Result<Vec<Diagnostic>, String> {
    use entia_prove::{certify, constants as reference};
    if constants.is_empty() {
        return Ok(Vec::new());
    }
    let outcomes = reference::recheck(&certify::lean_command()?, program, constants)?;
    Ok(constants
        .iter()
        .zip(&outcomes)
        .filter_map(|((k, _), outcome)| {
            let function = &program.functions[*k];
            reference::disagreement(
                &run_name(&function.name),
                &function.path,
                span_of(spans, &function.name),
                outcome,
            )
        })
        .collect())
}

#[cfg(not(feature = "prover"))]
fn recheck_constants(
    _: &entia_check::run::Program,
    _: &[(usize, entia_check::run::Expr)],
    _: &[(String, entia_diagnostics::Span)],
) -> Result<Vec<Diagnostic>, String> {
    Err("--certify needs the prover, and this `entia` was built without it".into())
}

/// A tool built without the prover accepts only programs with nothing to
/// prove.
#[cfg(not(feature = "prover"))]
struct Proved {
    /// The file of the declaration whose obligation it was.
    path: String,
}

#[cfg(not(feature = "prover"))]
fn recheck(_: Vec<Proved>) -> Result<Vec<Diagnostic>, String> {
    Err("--certify needs the prover, and this `entia` was built without it".into())
}

/// The facts the proofs whose scripts are in `proved` assumed and that
/// name no Lean theorem (SPEC.md §7.59.2).
#[cfg(feature = "prover")]
fn unproved_facts(proved: &[&Proved]) -> Vec<String> {
    entia_prove::facts_assumed(proved.iter().map(|p| p.script.as_str()))
        .into_iter()
        .filter(|fact| fact.lean.is_none())
        .map(|fact| fact.says.to_string())
        .collect()
}

#[cfg(not(feature = "prover"))]
fn unproved_facts(_: &[&Proved]) -> Vec<String> {
    Vec::new()
}

/// Whether a proof in `proved` relied on what the compiler worked out of
/// texts written in the program (SPEC.md §7.59.2).
#[cfg(feature = "prover")]
fn texts_worked_out(proved: &[&Proved]) -> bool {
    proved
        .iter()
        .any(|p| entia_prove::texts_worked_out(&p.script))
}

#[cfg(not(feature = "prover"))]
fn texts_worked_out(_: &[&Proved]) -> bool {
    false
}

#[cfg(not(feature = "prover"))]
fn prove(
    program: &entia_check::run::Program,
    _part: Part<'_>,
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
    if d.path.is_some() {
        print_run(d);
    }
    // The other places that belong to it (SPEC.md §10.4).
    for other in &d.related {
        let start = other.span.start;
        println!(
            "    {}:{}:{}: {}",
            other.file, start.line, start.column, other.message
        );
    }
}

/// The run of an `E0300` (SPEC.md §7.8.1): each call as a command writes it,
/// with what it does to the states.
fn print_run(d: &Diagnostic) {
    let mut path = d.path.iter().flatten().peekable();
    for call in &d.calls {
        // What makes an entity for an argument is no step.
        let Some(step) = path.next_if(|step| step.action == call.action) else {
            println!("    {}", call.shown());
            continue;
        };
        let moves: Vec<String> = step.moves.iter().map(move_text).collect();
        println!("    {} {{ {} }}", call.shown(), moves.join(", "));
    }
    if let Some(found) = &d.found {
        println!("    reaches {found}");
    }
}

fn move_text(m: &entia_diagnostics::MoveStep) -> String {
    let via = match m.via.last() {
        Some(helper) => format!(" (via {helper})"),
        None => String::new(),
    };
    let text = |part: &Option<String>| part.clone().unwrap_or_default();
    let (dimension, to, entities) = (text(&m.dimension), text(&m.to), text(&m.entities));
    match (&m.list, m.edit.as_deref(), &m.from) {
        (Some(list), Some("append"), _) => format!("{list}.append: {to}{via}"),
        (Some(list), Some(_), from) => format!("{list}.remove: {}{via}", text(from)),
        (Some(list), None, Some(from)) => {
            format!("{list} ({entities}).{dimension}: {from} to {to}{via}")
        }
        (Some(list), None, None) => format!("{list}: {entities}"),
        (None, _, Some(from)) => format!("{dimension}: {from} to {to}{via}"),
        (None, _, None) => format!("{dimension}: {to}"),
    }
}

fn print_text(report: &Report) {
    progress::clear();
    for d in &report.diagnostics {
        print_diagnostic(d);
    }
    let verdict = match report.verdict {
        Verdict::Accepted => "accepted",
        Verdict::Rejected => "rejected",
    };
    println!("{verdict}: {} diagnostic(s)", report.diagnostics.len());
    for c in &report.can_fail {
        println!("{} can fail with {}", c.command, c.failures.join(", "));
    }
}

// ---- new and library (SPEC.md §1.5.5) -----------------------------------

/// Writes the standard library the tool carries into `dir`'s
/// `.entia/libraries/standard`, replacing what is there. The files are
/// written to a folder beside it first and then put in place, so that a
/// check running at the same time never meets half a library.
fn write_standard(dir: &Path) -> Result<(), String> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let libraries = dir.join(".entia").join("libraries");
    let folder = libraries.join(entia_check::imports::STANDARD);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let new = libraries.join(format!(".standard-new-{}-{n}", std::process::id()));
    let old = libraries.join(format!(".standard-old-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&new);
    // Old copies an earlier run could not remove (on Windows, a file held
    // open by an editor).
    if let Ok(entries) = std::fs::read_dir(&libraries) {
        for entry in entries.filter_map(|e| e.ok()) {
            if entry
                .file_name()
                .to_string_lossy()
                .starts_with(".standard-old-")
            {
                let _ = std::fs::remove_dir_all(entry.path());
            }
        }
    }
    let written = (|| {
        std::fs::create_dir_all(&new)
            .map_err(|e| format!("cannot create {}: {e}", new.display()))?;
        for (name, text) in entia_check::imports::standard_files() {
            let path = new.join(name);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
            }
            std::fs::write(&path, text)
                .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
        }
        if folder.exists() {
            std::fs::rename(&folder, &old)
                .map_err(|e| format!("cannot replace {}: {e}", folder.display()))?;
            let _ = std::fs::remove_dir_all(&old);
        }
        std::fs::rename(&new, &folder)
            .map_err(|e| format!("cannot write {}: {e}", folder.display()))
    })();
    let _ = std::fs::remove_dir_all(&new);
    match written {
        // Another `entia` may have put the same library in place meanwhile.
        Err(_) if entia_check::imports::Libraries::read(dir).standard == StandardState::Present => {
            Ok(())
        }
        written => written,
    }
}

/// Like `dotnet build` restoring packages: before `entia check`, `run` and
/// `build` read a program, its `.entia/libraries/standard` is added when
/// it is missing and replaced when it is not the one of this `entia`
/// (SPEC.md §1.5.5). Says so on stderr (stdout may be a JSON report). The
/// compiler reads the copy it carries, so a folder it cannot write is only
/// a warning.
fn restore_standard(dir: &Path) {
    let done = match entia_check::imports::Libraries::read(dir).standard {
        StandardState::Present => return,
        StandardState::Missing => "added",
        StandardState::Differs(_) => "updated",
    };
    let folder = Path::new(".entia")
        .join("libraries")
        .join(entia_check::imports::STANDARD);
    progress::clear();
    match write_standard(dir) {
        Ok(()) => eprintln!(
            "{done} {} (the standard library of this entia)",
            folder.display()
        ),
        Err(e) => eprintln!("warning: {e}"),
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A module holds what its exports use and nothing else (SPEC.md §12.5).
    #[test]
    fn a_run_makes_only_what_it_uses() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/orders");
        let (program, _) = accepted(&dir, false).expect("runs").expect("accepted");
        let whole = entia_codegen::compile(&program);
        let one = entia_codegen::compile_to_run(&program, &["shipOrder"]);
        // The names of the functions are in the module, as text.
        let times = |module: &[u8], name: &str| {
            let parts = module.windows(name.len());
            parts.filter(|part| *part == name.as_bytes()).count()
        };
        for name in ["command shipOrder", "command cancelConfirmed"] {
            assert_eq!(times(&whole, name), 1, "{name}");
        }
        assert_eq!(times(&one, "command shipOrder"), 1);
        assert_eq!(times(&one, "command cancelConfirmed"), 0);
        // Only `cancelConfirmed` calls it: its name is left in the texts of
        // the traces, which every module has.
        assert!(times(&one, "Order.cancel") < times(&whole, "Order.cancel"));
        // So does the module that works out the constants.
        let constants = constants::indices(&program);
        let (worked_out, _) = entia_codegen::compile_checked(&program, &constants);
        let name = format!("function {}", program.functions[constants[0]].name);
        assert_eq!(times(&worked_out, &name), 1, "{name}");
        for name in ["command shipOrder", "function Order.create"] {
            assert_eq!(times(&whole, name), 1, "{name}");
            assert_eq!(times(&worked_out, name), 0, "{name}");
        }
        // No host function that the command does not use.
        let imports = |module: &[u8]| {
            let engine = wasmtime::Engine::new(&config()).expect("an engine");
            let module = wasmtime::Module::new(&engine, module).expect("a module");
            (module.imports().map(|i| i.name().to_string())).collect::<Vec<_>>()
        };
        assert_eq!(imports(&one), Vec::<String>::new());
        assert!(one.len() < whole.len());
    }
}
