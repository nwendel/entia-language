//! `--certify` for the rules of constants (SPEC.md §7.42.6.2, §7.48): the
//! run that works out each constant checks its own rules in the compiled
//! code; with `--certify` the Lean reference evaluator runs each such
//! constant again, with the same checks, and must reach the same value.
//!
//! Lean gets the reference's own files (the same ones `entia-ref` and the
//! proofs of `proofs/` are built from), without their imports, then the
//! program as JSON and `#eval Entia.Certify.report`, on standard input. It
//! needs nothing but the Lean release of §7.48.3.

use crate::certify::error_lines;
use entia_check::run::{Expr, Program};
use entia_diagnostics::{Code, Diagnostic, Rule, Span};
use serde_json::{Value, json};

/// The files of the reference, in the order they import each other
/// (`proofs/`): each only imports files before it, and `Lean.Data.Json`.
const REFERENCE: [(&str, &str); 10] = [
    (
        "Entia/Core/Name.lean",
        include_str!("../../../proofs/Entia/Core/Name.lean"),
    ),
    (
        "Entia/Core/Syntax.lean",
        include_str!("../../../proofs/Entia/Core/Syntax.lean"),
    ),
    (
        "Entia/Text/Trim.lean",
        include_str!("../../../proofs/Entia/Text/Trim.lean"),
    ),
    (
        "Entia/Text/Order.lean",
        include_str!("../../../proofs/Entia/Text/Order.lean"),
    ),
    (
        "Entia/Text/Int.lean",
        include_str!("../../../proofs/Entia/Text/Int.lean"),
    ),
    (
        "Entia/Core/Value.lean",
        include_str!("../../../proofs/Entia/Core/Value.lean"),
    ),
    (
        "Entia/Core/Eval.lean",
        include_str!("../../../proofs/Entia/Core/Eval.lean"),
    ),
    (
        "Entia/Core/ConstantRules.lean",
        include_str!("../../../proofs/Entia/Core/ConstantRules.lean"),
    ),
    (
        "Entia/RunForm.lean",
        include_str!("../../../proofs/Entia/RunForm.lean"),
    ),
    (
        "Entia/Certify/Constants.lean",
        include_str!("../../../proofs/Entia/Certify/Constants.lean"),
    ),
];

/// The stack of Lean's threads, in KiB: the reference's interpreter needs
/// far more stack per call than the compiled run, which may nest calls
/// 1,000 deep (SPEC.md §12.8); Lean's default (8 MiB) runs out at about
/// 250 calls of a function with large expressions, 64 MiB is enough for
/// the deepest the compiled run allows of those (its own stack runs out
/// first), and this is eight times that. Only reserved, not used, unless
/// a run goes that deep.
const STACK_KB: u32 = 512 * 1024;

/// What the reference made of one constant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Its rules hold and it gives the value the compiled run gave.
    Agrees,
    /// A rule is false: of `kind` (`invariant` or `requires`), of the
    /// value, refinement or function `of`, named `rule`.
    Broken {
        kind: String,
        of: String,
        rule: String,
    },
    /// It gives `value`, where the compiled run gave `given` (both as
    /// JSON).
    Differs { value: String, given: String },
    /// It fails otherwise, with this failure.
    Fails(String),
    /// Lean said nothing of it.
    Unanswered,
}

/// The JSON the reference reads: the program as the run form has it
/// before its constants are worked out (`program`), and per constant
/// that the compiled run checked, its function, the places of its
/// expression that view a value as a refinement, and the value it gave
/// (`None`: a value the run form cannot write as a literal).
pub fn input(program: &Program, constants: &[(usize, Option<Expr>)]) -> Value {
    json!({
        "values": program.values,
        "choices": program.choices,
        "aggregates": program.aggregates,
        "entities": program.entities,
        "bodies": program.bodies.iter().map(|b| json!({
            "owner": b.owner,
            "lists": b.lists,
        })).collect::<Vec<_>>(),
        "refinements": program.refinements.iter().map(|r| &r.name).collect::<Vec<_>>(),
        "invariants": program.invariants.iter().map(|i| json!({
            "value": i.value,
            "refinement": i.refinement,
            "name": i.name,
            "expr": i.expr,
        })).collect::<Vec<_>>(),
        "functions": program.functions,
        "constants": constants.iter().map(|(k, value)| json!({
            "function": k,
            "views": program.functions[*k].refined.sites,
            "value": value,
        })).collect::<Vec<_>>(),
    })
}

/// The Lean file: the reference's files, then `report` of `input`.
pub fn file(input: &str) -> String {
    let mut out = String::from("import Lean.Data.Json\n");
    for (path, text) in REFERENCE {
        out.push_str(&format!("\n-- {path}\n"));
        for line in text.lines().filter(|l| !l.starts_with("import ")) {
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push_str("\ndef entiaConstants : String := \"");
    for c in input.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push_str("\"\n\n#eval Entia.Certify.report entiaConstants\n");
    out
}

/// Runs the reference on the constants with `lean` (SPEC.md §7.48.3) and
/// gives each constant's outcome, in the order given. Lean that does not
/// end normally, an error anywhere in the file, or a line that is not an
/// answer fails the whole command (as for proofs, SPEC.md §7.48.1).
pub fn recheck(
    lean: &[String],
    program: &Program,
    constants: &[(usize, Option<Expr>)],
) -> Result<Vec<Outcome>, String> {
    run(
        lean,
        &input(program, constants).to_string(),
        constants.len(),
    )
}

/// The Lean file when the reference is compiled (see [`compiled`]): it
/// imports the reference, then `report` of `input`.
pub fn short_file(input: &str) -> String {
    let full = file(input);
    let at = full
        .find("\ndef entiaConstants")
        .expect("file ends with the input");
    format!("import Entia.Certify.Constants\n{}", &full[at..])
}

/// The reference's files compiled by `lean` into Lean's own form
/// (`.olean`), kept between runs in the cache folder (SPEC.md §7.48.5):
/// Lean then loads them instead of reading the sources again, which takes
/// it about eight seconds. Gives the folder to put on `LEAN_PATH`, or
/// `None` when they cannot be compiled or kept (the sources are then
/// given on standard input, as without the cache). The folder's name
/// holds the Lean release and a hash of the sources, so a change of
/// either compiles them again; each is compiled into a folder of its own
/// and then renamed into place, so runs at the same time do not see one
/// half written.
pub fn compiled(lean: &[String]) -> Option<std::path::PathBuf> {
    compiled_in(lean, &crate::certify::cache_folder()?)
}

/// [`compiled`], in the cache folder `root`.
fn compiled_in(lean: &[String], root: &std::path::Path) -> Option<std::path::PathBuf> {
    let mut hash = crate::certify::Fnv::default();
    hash.add(crate::certify::LEAN_VERSION);
    for (path, text) in REFERENCE {
        hash.add(path);
        hash.add(text);
    }
    let name = format!(
        "lean-reference-{}-{:016x}",
        crate::certify::LEAN_VERSION,
        hash.0
    );
    let dir = root.join(&name);
    let done = |d: &std::path::Path| d.join("complete").is_file();
    if done(&dir) {
        return Some(dir);
    }
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.subsec_nanos());
    let tmp = root.join(format!("{name}.{}-{nanos}.part", std::process::id()));
    let build = || -> Option<()> {
        for (path, text) in REFERENCE {
            let source = tmp.join("src").join(path);
            std::fs::create_dir_all(source.parent()?).ok()?;
            std::fs::write(&source, text).ok()?;
        }
        for (path, _) in REFERENCE {
            let olean = tmp.join(path).with_extension("olean");
            std::fs::create_dir_all(olean.parent()?).ok()?;
            let output = std::process::Command::new(&lean[0])
                .args(&lean[1..])
                .arg("-R")
                .arg(tmp.join("src"))
                .arg("-o")
                .arg(&olean)
                .arg(tmp.join("src").join(path))
                .env("LEAN_PATH", &tmp)
                .output()
                .ok()?;
            if !output.status.success() || !olean.is_file() {
                return None;
            }
        }
        std::fs::write(tmp.join("complete"), "").ok()
    };
    let built = build().is_some() && (std::fs::rename(&tmp, &dir).is_ok() || done(&dir));
    let _ = std::fs::remove_dir_all(&tmp);
    (built && done(&dir)).then_some(dir)
}

/// Runs the reference on `input` (as [`input`] makes it) with `lean`,
/// compiled when it can be. When Lean fails with the compiled reference
/// (it cannot load it: another build of the release, a damaged file),
/// the reference is read from its sources instead; when that works, the
/// compiled one is removed, to be compiled again next time.
fn run(lean: &[String], input: &str, count: usize) -> Result<Vec<Outcome>, String> {
    let Some(dir) = compiled(lean) else {
        return run_with(lean, input, count, None);
    };
    match run_with(lean, input, count, Some(dir.clone())) {
        Ok(outcomes) => Ok(outcomes),
        Err(_) => {
            let outcomes = run_with(lean, input, count, None)?;
            let _ = std::fs::remove_dir_all(&dir);
            Ok(outcomes)
        }
    }
}

/// Runs the reference on `input` with `lean`: compiled in `compiled`, or
/// from its sources when that is `None`.
fn run_with(
    lean: &[String],
    input: &str,
    count: usize,
    compiled: Option<std::path::PathBuf>,
) -> Result<Vec<Outcome>, String> {
    use std::io::Write as _;
    let mut command = std::process::Command::new(&lean[0]);
    let text = match compiled {
        Some(dir) => {
            command.env("LEAN_PATH", dir);
            short_file(input)
        }
        None => file(input),
    };
    let mut child = command
        .args(&lean[1..])
        .arg(format!("--tstack={STACK_KB}"))
        .arg("--stdin")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot start Lean ({}): {e}", lean.join(" ")))?;
    let mut stdin = child.stdin.take().expect("piped");
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()));
    let output = child
        .wait_with_output()
        .map_err(|e| format!("Lean did not finish: {e}"))?;
    let _ = writer.join();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let all = format!("{stdout}{}", String::from_utf8_lossy(&output.stderr));
    if !output.status.success() || !error_lines(&all).is_empty() {
        return Err(format!(
            "Lean stopped before running every constant again ({}):\n{all}",
            output.status
        ));
    }
    outcomes(&stdout, count).map_err(|why| format!("{why}:\n{all}"))
}

/// The outcomes of `count` constants from what `report` printed, in
/// order. A constant Lean said nothing of (Lean that ended without
/// running them all) is [`Outcome::Unanswered`], so it is not re-checked;
/// a line that is not an answer fails the whole command.
pub fn outcomes(stdout: &str, count: usize) -> Result<Vec<Outcome>, String> {
    let mut out = vec![Outcome::Unanswered; count];
    let text = |v: &Value, k: &str| v[k].as_str().unwrap_or_default().to_string();
    for line in stdout.lines().filter(|l| l.starts_with('{')) {
        let v: Value =
            serde_json::from_str(line).map_err(|e| format!("Lean wrote `{line}`: {e}"))?;
        if let Some(why) = v["unreadable"].as_str() {
            return Err(format!("Lean could not read the constants: {why}"));
        }
        if v["constants"].is_u64() {
            continue;
        }
        let at = v["constant"]
            .as_u64()
            .and_then(|k| usize::try_from(k).ok())
            .filter(|&k| k < count)
            .ok_or_else(|| format!("Lean answered `{line}`"))?;
        out[at] = match v["result"].as_str() {
            Some("ok") => Outcome::Agrees,
            Some("broken") => Outcome::Broken {
                kind: text(&v, "kind"),
                of: text(&v, "of"),
                rule: text(&v, "rule"),
            },
            Some("differs") => Outcome::Differs {
                value: v["value"].to_string(),
                given: v["given"].to_string(),
            },
            Some("fails") => Outcome::Fails(text(&v, "failure")),
            _ => return Err(format!("Lean answered `{line}`")),
        };
    }
    Ok(out)
}

/// The `E0314` of a constant where the reference does not agree with the
/// compiled run (SPEC.md §7.42.6.2): at the constant's name.
pub fn disagreement(name: &str, path: &str, span: Span, outcome: &Outcome) -> Option<Diagnostic> {
    let (what, rule) = match outcome {
        Outcome::Agrees => return None,
        Outcome::Broken { kind, of, rule } => (
            match kind.as_str() {
                "invariant" => format!("the invariant `{rule}` of `{of}` does not hold"),
                _ => format!("the rule `{rule}` of `{of}` does not hold"),
            },
            Some(Rule {
                kind: if kind == "invariant" {
                    "invariant"
                } else {
                    "requires"
                },
                name: rule.clone(),
                of: of.clone(),
            }),
        ),
        Outcome::Differs { value, given } => (format!("it is {value}, not {given}"), None),
        Outcome::Fails(failure) => (format!("it fails: {failure}"), None),
        Outcome::Unanswered => ("Lean gave no answer".to_string(), None),
    };
    let d = Diagnostic::new(
        Code::NotRechecked,
        path,
        span,
        format!(
            "the run of `{name}` checked its rules, but Lean's reference run of it does not agree: {what}"
        ),
    );
    Some(match rule {
        Some(rule) => d.with_rule(rule, Vec::new()),
        None => d,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_what_report_prints() {
        let printed = "{\"constant\":0,\"result\":\"ok\"}\n\
            {\"constant\":1,\"result\":\"broken\",\"kind\":\"invariant\",\"of\":\"Money\",\"rule\":\"positive\"}\n\
            {\"constants\":2}\n";
        assert_eq!(
            outcomes(printed, 2).unwrap(),
            vec![
                Outcome::Agrees,
                Outcome::Broken {
                    kind: "invariant".into(),
                    of: "Money".into(),
                    rule: "positive".into()
                }
            ]
        );
    }

    /// A constant Lean said nothing of is not re-checked; an answer that
    /// is none fails the whole command.
    #[test]
    fn what_lean_does_not_answer_is_not_rechecked() {
        let printed = "{\"constant\":1,\"result\":\"ok\"}\n{\"constants\":2}\n";
        assert_eq!(
            outcomes(printed, 2).unwrap(),
            vec![Outcome::Unanswered, Outcome::Agrees]
        );
        assert_eq!(outcomes("", 1).unwrap(), vec![Outcome::Unanswered]);
        assert!(outcomes("{\"unreadable\":\"x\"}\n", 1).is_err());
        assert!(outcomes("{\"constant\":5,\"result\":\"ok\"}\n", 1).is_err());
        assert!(outcomes("{\"constant\":0,\"result\":\"maybe\"}\n", 1).is_err());
    }

    #[test]
    fn the_file_has_every_reference_file_without_imports() {
        let text = file("{\"a\":\"b\\\\c\"}");
        assert!(text.starts_with("import Lean.Data.Json\n"));
        assert_eq!(text.matches("\nimport ").count(), 0);
        assert!(text.contains("def entiaConstants : String := \"{\\\"a\\\":\\\"b\\\\\\\\c\\\"}\""));
    }

    /// The reference finds each kind of broken rule at its place, a value
    /// other than the one given, and checks nothing where the run does not
    /// get to. Needs Lean; skipped without it unless `ENTIA_REQUIRE_LEAN`
    /// is set (the `certify` step of scripts/check.sh sets it).
    #[test]
    fn certify_constants_reference_finds_what_does_not_hold() {
        let lean = match crate::certify::lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let at = |of: Value| json!({ "at": { "site": 0, "of": of } });
        let int = |n: i64| json!({ "int": n });
        let call = |n: i64| json!({ "call": { "function": 0, "args": [int(n)] } });
        let constant =
            |name: &str, expr: Value| json!({ "name": name, "body": [{ "return": expr }] });
        let order = |op: &str, left: Value, right: Value| json!({ "order": { "op": op, "dec": false, "left": left, "right": right } });
        let input = json!({
            "values": [{ "name": "Money", "fields": [{ "name": "cents", "type": "int" }] }],
            "refinements": ["Positive"],
            "invariants": [
                { "value": 0, "refinement": false, "name": "notNegative",
                  "expr": order("ge", json!({ "param": 0 }), int(0)) },
                { "value": 0, "refinement": true, "name": "positive",
                  "expr": order("gt", json!({ "param": 0 }), int(0)) },
            ],
            "functions": [
                { "name": "half",
                  "requires": [{ "name": "even", "expr": { "equal": { "ty": "int",
                      "left": { "remainder": [{ "param": 0 }, int(2)] }, "right": int(0) } } }],
                  "body": [{ "return": { "param": 0 } }] },
                constant("Money.broke", at(json!({ "record": { "value": 0, "fields": [int(-5)] } }))),
                constant("Int.odd", at(call(3))),
                constant("Int.outside", at(json!({ "listAt": { "element": "int",
                    "of": { "list": { "element": "int", "items": [int(1), int(2)] } },
                    "position": int(3) } }))),
                constant("Int.zero", at(int(0))),
                constant("Int.fine", at(call(4))),
                constant("Int.wrong", at(call(4))),
                constant("Bool.skipped", json!({ "and": [{ "bool": false }, at(call(3))] })),
            ],
            "constants": [
                { "function": 1, "views": [], "value": null },
                { "function": 2, "views": [], "value": null },
                { "function": 3, "views": [], "value": null },
                { "function": 4, "views": [[0, 0]], "value": null },
                { "function": 5, "views": [], "value": int(4) },
                { "function": 6, "views": [], "value": int(5) },
                { "function": 7, "views": [], "value": { "bool": false } },
            ],
        });
        let broken = |kind: &str, of: &str, rule: &str| Outcome::Broken {
            kind: kind.into(),
            of: of.into(),
            rule: rule.into(),
        };
        let expected = vec![
            broken("invariant", "Money", "notNegative"),
            broken("requires", "half", "even"),
            broken("requires", "at", "inRange"),
            broken("invariant", "Positive", "positive"),
            Outcome::Agrees,
            Outcome::Differs {
                value: "4".into(),
                given: "5".into(),
            },
            Outcome::Agrees,
        ];
        // Compiled, and from the sources (where there is no cache folder),
        // the reference finds the same.
        let root = std::env::temp_dir().join(format!("entia-reference-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("a folder");
        let dir = compiled_in(&lean, &root).expect("compiled into the folder");
        assert!(dir.join("Entia/Certify/Constants.olean").is_file());
        let input = input.to_string();
        assert_eq!(
            run_with(&lean, &input, 7, Some(dir.clone())).expect("Lean ran"),
            expected
        );
        assert_eq!(
            run_with(&lean, &input, 7, None).expect("Lean ran"),
            expected
        );
        // A damaged compiled reference fails; it is not read as a reference.
        std::fs::write(dir.join("Entia/Certify/Constants.olean"), "damaged").expect("written");
        assert!(run_with(&lean, &input, 7, Some(dir)).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn the_short_file_imports_the_reference() {
        let text = short_file("{}");
        assert!(text.starts_with("import Entia.Certify.Constants\n\ndef entiaConstants"));
        assert!(text.ends_with("#eval Entia.Certify.report entiaConstants\n"));
    }
}
