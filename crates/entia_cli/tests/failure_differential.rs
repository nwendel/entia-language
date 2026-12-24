//! Differential test of `fail` and `try` (SPEC.md §7.60): random commands
//! that write, defer, ask, fail, call each other with and without `try`,
//! and handle what they catch, in branches and loops, are run on
//! WebAssembly (`entia run`) and, when `ENTIA_REF` names the Lean reference
//! program, by the Lean executor; what they print and the exit codes must
//! be identical. The generator works out what each command can fail with
//! (§7.60.3), which `entia check` must say too.
//!
//! `ENTIA_FAILURE_PROGRAMS` sets the number of programs (default 2, seven
//! commands each, every one run four times).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

mod common;

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
    }
}

const FAILURES: [&str; 3] = ["Alone", "Numbered", "Named"];

/// What a block can fail with.
type Fails = BTreeSet<&'static str>;

struct Body<'r> {
    rng: &'r mut Rng,
    /// What the commands before this one can fail with, by place.
    callable: &'r [Fails],
    text: String,
    names: usize,
}

impl Body<'_> {
    fn line(&mut self, depth: usize, text: &str) {
        let _ = writeln!(self.text, "{}{text}", "    ".repeat(depth));
    }

    fn name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    fn fail(&mut self, depth: usize, fails: &mut Fails) {
        let failure = FAILURES[self.rng.below(3)];
        fails.insert(failure);
        match failure {
            "Alone" => self.line(depth, "fail Alone"),
            "Numbered" => {
                self.line(depth, "fail Numbered {");
                self.line(depth + 1, "n := n");
                self.line(depth, "}");
            }
            _ => {
                self.line(depth, "fail Named {");
                self.line(depth + 1, "name := \"at {n}\"");
                self.line(depth, "}");
            }
        }
    }

    /// `is` blocks for what a call gives (`gives`) and can fail with.
    fn cases(&mut self, depth: usize, gives: &str, can: &Fails, asked: &str, out: &mut Fails) {
        self.line(depth, &format!("is {gives} {{"));
        self.line(depth + 1, &format!("Console.write(\"got {{{asked}}}\")"));
        self.line(depth, "}");
        for failure in can {
            self.line(depth, &format!("is {failure} {{"));
            let field = match *failure {
                "Numbered" => Some("n"),
                "Named" => Some("name"),
                _ => None,
            };
            if let Some(field) = field {
                let name = self.name();
                self.line(depth + 1, &format!("let {name} := {asked}.{field}"));
                self.line(depth + 1, &format!("Console.write(\"caught {{{name}}}\")"));
            }
            self.block(depth + 1, 1, out);
            self.line(depth, "}");
        }
    }

    /// Some statements, the last one maybe a `fail`; whether it is.
    fn block(&mut self, depth: usize, size: usize, out: &mut Fails) {
        for _ in 0..=self.rng.below(size) {
            self.statement(depth, out);
        }
        if self.rng.below(5) == 0 {
            self.fail(depth, out);
        }
    }

    fn statement(&mut self, depth: usize, out: &mut Fails) {
        let deep = depth > 4;
        match self.rng.below(9) {
            0 | 1 => {
                let name = self.name();
                self.line(depth, &format!("Console.write(\"{name} {{n}}\")"));
            }
            2 => {
                let name = self.name();
                self.line(
                    depth,
                    &format!("defer Console.write(\"late {name} {{n}}\")"),
                );
            }
            3 if !deep => {
                let k = self.rng.below(6);
                self.line(depth, &format!("if n > {k} {{"));
                self.block(depth + 1, 2, out);
                self.line(depth, "}");
            }
            4 if !deep => {
                let round = self.name();
                self.line(depth, &format!("for each {round} in 1 to 2 {{"));
                self.block(depth + 1, 2, out);
                self.line(depth, "}");
            }
            5 if !self.callable.is_empty() => {
                let (command, plus) = (self.rng.below(self.callable.len()), self.rng.below(3));
                let name = self.name();
                out.extend(&self.callable[command]);
                self.line(depth, &format!("let {name} := c{command}(n + {plus})"));
                self.line(depth, &format!("Console.write(\"gave {{{name}}}\")"));
            }
            6 if !deep => {
                let name = self.name();
                self.line(
                    depth,
                    &format!("let {name} := try Console.ask(\"{name}?\")"),
                );
                self.line(depth, &format!("when {name} {{"));
                self.cases(
                    depth + 1,
                    "String",
                    &Fails::from(["EndOfInput"]),
                    &name,
                    out,
                );
                self.line(depth, "}");
            }
            _ if !deep && self.callable.iter().any(|f| !f.is_empty()) => {
                let mut command = self.rng.below(self.callable.len());
                while self.callable[command].is_empty() {
                    command = (command + 1) % self.callable.len();
                }
                let (plus, name) = (self.rng.below(3), self.name());
                let can = self.callable[command].clone();
                self.line(depth, &format!("let {name} := try c{command}(n - {plus})"));
                self.line(depth, &format!("when {name} {{"));
                self.cases(depth + 1, "Int", &can, &name, out);
                self.line(depth, "}");
            }
            _ => self.line(depth, "Console.write(\"nothing\")"),
        }
    }
}

fn entia(args: &[&str], input: &str) -> (i32, String, String) {
    use std::io::Write as _;
    let mut child = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("runs");
    // A command may end before it reads everything.
    let _ = (child.stdin.take().expect("piped")).write_all(input.as_bytes());
    let output = child.wait_with_output().expect("ends");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// Writes a program of `COMMANDS` commands; what each can fail with.
fn program(rng: &mut Rng, dir: &std::path::Path) -> Vec<Fails> {
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).expect("writes");
    write("Alone.value.entia", "value Alone\n".to_string());
    for (name, field) in [("Numbered", "n: Int"), ("Named", "name: String")] {
        let text = format!("value {name} {{\n    {field}\n}}\n");
        write(&format!("{name}.value.entia"), text);
    }
    let imports = "import standard.console {\n    effect Console\n}\n\nimport \
                   standard.failures {\n    value EndOfInput\n}\n";
    write("imports.entia", imports.to_string());
    let mut callable: Vec<Fails> = Vec::new();
    for k in 0..COMMANDS {
        let mut body = Body {
            rng,
            callable: &callable,
            text: String::new(),
            names: 0,
        };
        let mut fails = Fails::new();
        body.line(1, "Console.write(\"in {n}\")");
        for _ in 0..4 {
            body.statement(1, &mut fails);
        }
        let text = format!(
            "command c{k}(n: Int): Int {{\n    uses {{\n        Console\n    }}\n\n{}    return n + {k}\n}}\n",
            body.text
        );
        write(&format!("c{k}.command.entia"), text);
        callable.push(fails);
    }
    callable
}

const COMMANDS: usize = 7;

#[test]
fn failures_agree_with_the_reference_executor() {
    let programs: usize = (std::env::var("ENTIA_FAILURE_PROGRAMS").ok())
        .and_then(|n| n.parse().ok())
        .unwrap_or(2);
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean executor");
    }
    let mut rng = Rng(0x51AF_D7ED_558C_CD01);
    let programs: Vec<(PathBuf, Vec<Fails>)> = (0..programs)
        .map(|k| {
            let name = format!("entia-failures-{k}-{}", std::process::id());
            let dir = std::env::temp_dir().join(name);
            std::fs::create_dir_all(&dir).expect("scratch dir");
            let fails = program(&mut rng, &dir);
            (dir, fails)
        })
        .collect();
    let tallies = common::in_parallel(&programs, |(dir, fails)| {
        let path = dir.to_str().expect("utf-8 path");
        assert_eq!(entia(&["library", "add", "standard", path], "").0, 0);
        common::add_imports(dir);
        let (code, out, err) = entia(&["check", path, "--format", "json"], "");
        assert_eq!(code, 0, "{path}: {out}{err}");
        let report: serde_json::Value = serde_json::from_str(&out).expect("JSON");
        for (k, expected) in fails.iter().enumerate() {
            let entries = report["canFail"].as_array().cloned().unwrap_or_default();
            let entry = entries.iter().find(|e| e["command"] == format!("c{k}"));
            let found: BTreeSet<&str> = entry
                .and_then(|e| e["with"].as_array())
                .map(|with| with.iter().filter_map(|f| f.as_str()).collect())
                .unwrap_or_default();
            assert_eq!(found, *expected, "{path}, c{k}");
        }
        let (mut ok, mut failed) = (0, 0);
        for k in 0..COMMANDS {
            for (n, input) in [(1, "a\n"), (2, ""), (3, "a\nb\nc\n"), (6, "")] {
                let (command, n) = (format!("c{k}"), n.to_string());
                let run = ["run", path, &command, "--compact", &n];
                let made = entia(&run, input);
                match made.0 {
                    0 => ok += 1,
                    _ => failed += 1,
                }
                if let Some(reference) = &reference {
                    let mut with = vec!["--executor", reference];
                    with.extend(run);
                    assert_eq!(made, entia(&with, input), "{path}, {command} {n}");
                }
            }
        }
        std::fs::remove_dir_all(dir).expect("removed");
        (ok, failed)
    });
    let ok: usize = tallies.iter().map(|t| t.0).sum();
    let failed: usize = tallies.iter().map(|t| t.1).sum();
    eprintln!("{ok} runs ended well, {failed} failed");
    assert!(ok > 0 && failed > 0, "both ways to end are seen");
}
