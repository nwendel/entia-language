//! Differential test of running functions (PLAN.md X1): random functions
//! with `Int`, `Decimal` and `Bool` expressions, values built, copied with
//! `with` and read, lets and calls are run on WebAssembly (`entia run`)
//! and, when `ENTIA_REF` names the Lean reference program
//! (`proofs/.lake/build/bin/entia-ref`), by the Lean evaluator
//! (`entia --executor`); results and exit codes must be identical.
//! `scripts/check.sh` sets `ENTIA_REF`. Without it, only the WebAssembly
//! run is checked for a well-formed result.
//!
//! `ENTIA_EXPR_FUNCTIONS` sets the number of functions (default 60).

mod common;

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len())]
    }
}

/// The lets in scope, by type.
#[derive(Default)]
struct Scope {
    ints: Vec<String>,
    decs: Vec<String>,
    bools: Vec<String>,
    moneys: Vec<String>,
}

fn int_literal(rng: &mut Rng) -> String {
    match rng.below(10) {
        0 => "9223372036854775807".to_string(),
        1 => "3037000499".to_string(),
        2 => "4294967296".to_string(),
        3 => "0".to_string(),
        _ => rng.below(20).to_string(),
    }
}

fn dec_literal(rng: &mut Rng) -> String {
    let whole = match rng.below(12) {
        0 => "922337203685477580".to_string(),
        1 => "1000000000".to_string(),
        2 => "0".to_string(),
        _ => rng.below(50).to_string(),
    };
    let scale = 1 + rng.below(4);
    let fraction: String = (0..scale)
        .map(|_| char::from(b'0' + rng.below(10) as u8))
        .collect();
    format!("{whole}.{fraction}")
}

fn int(rng: &mut Rng, scope: &Scope, depth: usize) -> String {
    if depth == 0 || rng.below(4) == 0 {
        if !scope.ints.is_empty() && rng.below(2) == 0 {
            return scope.ints[rng.below(scope.ints.len())].clone();
        }
        return int_literal(rng);
    }
    let d = depth - 1;
    match rng.below(8) {
        0 | 1 => format!("({} + {})", int(rng, scope, d), int(rng, scope, d)),
        2 | 3 => format!("({} - {})", int(rng, scope, d), int(rng, scope, d)),
        4 | 5 => format!("({} * {})", int(rng, scope, d), int(rng, scope, d)),
        6 => format!("-{}", int(rng, scope, d)),
        _ => format!("twice({})", int(rng, scope, d)),
    }
}

fn dec(rng: &mut Rng, scope: &Scope, depth: usize) -> String {
    if depth == 0 || rng.below(4) == 0 {
        if !scope.decs.is_empty() && rng.below(2) == 0 {
            return scope.decs[rng.below(scope.decs.len())].clone();
        }
        if !scope.moneys.is_empty() && rng.below(3) == 0 {
            return format!("{}.amount", scope.moneys[rng.below(scope.moneys.len())]);
        }
        return dec_literal(rng);
    }
    let d = depth - 1;
    match rng.below(8) {
        0 | 1 => format!("({} + {})", dec(rng, scope, d), dec(rng, scope, d)),
        2 | 3 => format!("({} - {})", dec(rng, scope, d), dec(rng, scope, d)),
        4 | 5 => format!("({} * {})", dec(rng, scope, d), dec(rng, scope, d)),
        6 => format!("-{}", dec(rng, scope, d)),
        _ => format!("({}).amount", money(rng, scope, d)),
    }
}

fn money(rng: &mut Rng, scope: &Scope, depth: usize) -> String {
    if !scope.moneys.is_empty() && (depth == 0 || rng.below(3) == 0) {
        return scope.moneys[rng.below(scope.moneys.len())].clone();
    }
    let d = depth.saturating_sub(1);
    let currency = rng.pick(&["SEK", "EUR"]);
    if depth > 0 && rng.below(3) == 0 {
        let base = money(rng, scope, d);
        return match rng.below(3) {
            0 => format!("{base} with {{ amount := {} }}", dec(rng, scope, d)),
            1 => format!("{base} with {{ currency := \"{currency}\" }}"),
            _ => format!(
                "{base} with {{ currency := \"{currency}\", amount := {} }}",
                dec(rng, scope, d)
            ),
        };
    }
    format!(
        "Money {{ amount := {}, currency := \"{currency}\" }}",
        dec(rng, scope, d)
    )
}

fn boolean(rng: &mut Rng, scope: &Scope, depth: usize) -> String {
    if depth == 0 || rng.below(5) == 0 {
        if !scope.bools.is_empty() && rng.below(2) == 0 {
            return scope.bools[rng.below(scope.bools.len())].clone();
        }
        return rng.pick(&["true", "false"]).to_string();
    }
    let d = depth - 1;
    let order = ["<", "<=", ">", ">=", "=", "/="];
    match rng.below(10) {
        0 | 1 => format!(
            "({} {} {})",
            int(rng, scope, d),
            rng.pick(&order),
            int(rng, scope, d)
        ),
        2 | 3 => format!(
            "({} {} {})",
            dec(rng, scope, d),
            rng.pick(&order),
            dec(rng, scope, d)
        ),
        4 => format!(
            "({} {} {})",
            money(rng, scope, d),
            rng.pick(&["=", "/="]),
            money(rng, scope, d)
        ),
        5 => format!("not {}", boolean(rng, scope, d)),
        6 => format!(
            "({} and {})",
            boolean(rng, scope, d),
            boolean(rng, scope, d)
        ),
        7 => format!("({} or {})", boolean(rng, scope, d), boolean(rng, scope, d)),
        8 => format!(
            "({} implies {})",
            boolean(rng, scope, d),
            boolean(rng, scope, d)
        ),
        _ => format!(
            "([{}, {}] = [{}])",
            int(rng, scope, d),
            int(rng, scope, d),
            int(rng, scope, d)
        ),
    }
}

/// A function `name(): Out` with random lets and a result of every type.
fn function(rng: &mut Rng, name: &str) -> String {
    let mut scope = Scope::default();
    let mut text = format!("function {name}(): Out {{\n");
    for k in 0..rng.below(5) {
        let depth = rng.below(3);
        let (var, value) = match rng.below(4) {
            0 => {
                let v = int(rng, &scope, depth);
                scope.ints.push(format!("i{k}"));
                (format!("i{k}"), v)
            }
            1 => {
                // A let says no type, so its Decimal must not start as an Integer.
                let v = format!("(0.0 + {})", dec(rng, &scope, depth));
                scope.decs.push(format!("d{k}"));
                (format!("d{k}"), v)
            }
            2 => {
                let v = boolean(rng, &scope, depth);
                scope.bools.push(format!("b{k}"));
                (format!("b{k}"), v)
            }
            _ => {
                let v = format!(
                    "Money {{ amount := {}, currency := \"SEK\" }}",
                    dec(rng, &scope, depth)
                );
                scope.moneys.push(format!("m{k}"));
                (format!("m{k}"), v)
            }
        };
        let _ = writeln!(text, "    let {var} := {value}");
    }
    let depth = 1 + rng.below(3);
    let _ = writeln!(
        text,
        "    return Out {{ i := {}, d := {}, b := {}, m := {}, same := {} }}\n}}",
        int(rng, &scope, depth),
        dec(rng, &scope, depth),
        boolean(rng, &scope, depth),
        money(rng, &scope, depth),
        boolean(rng, &scope, depth),
    );
    text
}

fn entia(args: &[&str]) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .output()
        .expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

fn scratch() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("entia-expr-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch dir");
    dir
}

#[test]
fn webassembly_and_reference_evaluator_agree() {
    let functions: usize = std::env::var("ENTIA_EXPR_FUNCTIONS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(60);
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean evaluator");
    }
    let dir = scratch();
    let write = |name: &str, text: &str| {
        let file = entia_syntax::file_name_for(text).unwrap_or(format!("{name}.entia"));
        std::fs::write(dir.join(file), text).expect("writes");
    };
    write(
        "Money",
        "value Money {\n    amount: Decimal\n    currency: String\n}\n",
    );
    write(
        "Out",
        "value Out {\n    i: Int\n    d: Decimal\n    b: Bool\n    m: Money\n    same: Bool\n}\n",
    );
    write(
        "twice",
        "function twice(n: Int): Int {\n    return n + n\n}\n",
    );
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let names: Vec<String> = (0..functions).map(|k| format!("f{k}")).collect();
    for name in &names {
        write(name, &function(&mut rng, name));
    }
    let path = dir.to_str().expect("utf-8 path");
    // The standard library, and the imports the files need (SPEC.md §1.5).
    assert_eq!(entia(&["library", "add", "standard", path]).0, 0);
    common::add_imports(&dir);
    let (code, out, _) = entia(&["check", path]);
    assert_eq!(
        code, 0,
        "the generated program in {path} is rejected:\n{out}"
    );
    // Every function runs on its own; a few run at once.
    let outcomes = common::in_parallel(&names, |name| {
        let (code, out, err) = entia(&["run", path, name, "--compact"]);
        let result: serde_json::Value = serde_json::from_str(&out)
            .unwrap_or_else(|e| panic!("{name} in {path}: no JSON ({e}): {out}{err}"));
        let failed = result["result"] == "failed";
        assert_eq!(code, i32::from(failed), "{name}");
        if failed {
            assert_eq!(result["failure"]["name"], "Overflow", "{out}");
        } else {
            assert_eq!(result["result"], "ok", "{out}");
        }
        if let Some(reference) = &reference {
            let (ref_code, ref_out, ref_err) = entia(&[
                "--audit",
                "--executor",
                reference,
                "run",
                path,
                name,
                "--compact",
            ]);
            let expected: serde_json::Value = serde_json::from_str(&ref_out).unwrap_or_else(|e| {
                panic!("{name} in {path}: the reference printed no JSON ({e}): {ref_out}{ref_err}")
            });
            assert_eq!(
                result, expected,
                "{name} in {path}:\nWebAssembly: {out}\nLean: {ref_out}"
            );
            assert_eq!(code, ref_code, "{name}");
        }
        failed
    });
    let failed_runs = outcomes.iter().filter(|failed| **failed).count();
    let ok = outcomes.len() - failed_runs;
    eprintln!("{functions} functions: {ok} ok, {failed_runs} failed with Overflow");
    // The test must exercise both outcomes.
    assert!(ok > 0 && failed_runs > 0, "{ok} ok, {failed_runs} failed");
    if std::env::var("ENTIA_RUN_KEEP").is_err() {
        let _ = std::fs::remove_dir_all(&dir);
    }
}
