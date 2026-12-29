//! Constants are worked out when the program is built (SPEC.md §7.42.6):
//! each runs once, as the function without parameters it is, and its body
//! becomes the value it gave. The proofs and the code then see that value.

use entia_check::core::Ty;
use entia_check::decided::{Asked, Body, STEPS, pointed};
use entia_check::run::{
    Expr, FnStmt, Function, Program, Role, declared_name, function_text, state_of_case,
};
use entia_codegen::{Check, CheckedRule};
use entia_diagnostics::{Code, Diagnostic, Rule, Span, unmarked};
use serde::Deserialize;
use serde_json::Value;

/// Whether a function of the run form is a constant: only a constant's
/// name, `Int.zero`, starts with a capital; a lambda written in it is
/// `Int.zero.lambda1`.
fn is_constant(function: &Function) -> bool {
    let name = &function.name;
    function.role == Role::Plain
        && name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.matches('.').count() == 1
}

/// The program's constants, by their index among its functions.
pub fn indices(program: &Program) -> Vec<usize> {
    (0..program.functions.len())
        .filter(|&k| is_constant(&program.functions[k]))
        .collect()
}

/// What `fold` found: diagnostics, and the constants whose rules the run
/// did not check, which stay as written.
pub struct Folded {
    pub diagnostics: Vec<Diagnostic>,
    pub as_written: Vec<usize>,
    /// The constants whose run stopped with a trap, with what it said: a
    /// function or lambda it calls breaks a rule (those are proved for
    /// all their inputs, so the proofs find it).
    pub trapped: Vec<(usize, String)>,
    /// The constants whose run ended well, each with the value it gave as
    /// a literal (`None`: a value the run form cannot write so, whose body
    /// stays).
    pub worked_out: Vec<(usize, Option<Expr>)>,
    /// The constants among `worked_out` whose run checked at least one
    /// rule: their rules are checked by running them, not proved (SPEC.md
    /// §7.42.6.2, §7.59.2).
    pub ran_rules: Vec<usize>,
}

/// How a run of a constant went.
pub enum Run {
    /// The JSON it left.
    Output(String),
    /// Its rules are proved instead: it ran past its budget, or it calls a
    /// constructor, whose needs a run does not check.
    Proved,
    /// It stopped with a trap.
    Trapped(String),
}

/// Runs the constants `only` names, or every constant, with `run` (the
/// JSON a run of a function without parameters leaves, SPEC.md §12.8, or
/// how it stopped) and puts the value it gave in its body.
/// With `checks` the run checks the constant's rules (SPEC.md §7.42.6.2):
/// a rule that is false is `E0310` at its place; a constant whose run
/// fails otherwise is `E0296` at `span_of` its name.
pub fn fold(
    program: &mut Program,
    only: Option<&[usize]>,
    checks: &[Check],
    run: impl Fn(&str) -> Run,
    span_of: impl Fn(&str) -> Span,
) -> Result<Folded, String> {
    let mut out: Vec<Diagnostic> = Vec::new();
    let mut found = Vec::new();
    let mut as_written = Vec::new();
    let mut trapped = Vec::new();
    let mut values = Vec::new();
    let mut worked_out = Vec::new();
    let mut ran_rules = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        if !is_constant(function) || only.is_some_and(|only| !only.contains(&index)) {
            continue;
        }
        let output = match run(&function.name) {
            Run::Output(output) => output,
            Run::Proved => {
                as_written.push(index);
                continue;
            }
            Run::Trapped(message) => {
                trapped.push((index, message));
                continue;
            }
        };
        // A value may nest as deep as a run can follow.
        let mut reader = serde_json::Deserializer::from_str(&output);
        reader.disable_recursion_limit();
        let json = Value::deserialize(&mut reader)
            .map_err(|e| format!("the run of `{}` gave no JSON: {e}", function.name))?;
        if json["result"] != "ok" {
            let failure = json["failure"]["name"]
                .as_str()
                .map(str::to_string)
                .unwrap_or_else(|| json["failure"].to_string());
            let diagnostic = match (failure.as_str(), json["failure"]["check"].as_u64()) {
                // A rule of a constant that another uses is found by the
                // runs of both: it is reported once.
                ("BrokenRule", Some(number)) if found.contains(&number) => continue,
                ("BrokenRule", Some(number)) => {
                    found.push(number);
                    let check = checks.get(number as usize).ok_or_else(|| {
                        format!("the run of `{}` names no check {number}", function.name)
                    })?;
                    broken(program, check)
                }
                _ => Diagnostic::new(
                    Code::ConstantFails,
                    function.path.clone(),
                    span_of(&function.name),
                    format!(
                        "working out the constant `{}` fails: {failure}",
                        function.name
                    ),
                )
                .with_expected("a value")
                .with_found(failure),
            };
            out.push(diagnostic);
            continue;
        }
        if checks.iter().any(|check| check.function == index) {
            ran_rules.push(index);
        }
        let Some(literal) = literal(program, &function.result, &json["value"]) else {
            // A value the run form cannot write as a literal: the body
            // stays, and every use runs it.
            worked_out.push((index, None));
            continue;
        };
        worked_out.push((index, Some(literal.clone())));
        values.push((index, literal));
    }
    for (index, literal) in values {
        let function = &mut program.functions[index];
        function.body = vec![FnStmt::Return(literal)];
        function.let_types.clear();
        function.refined.lets.clear();
    }
    Ok(Folded {
        diagnostics: out,
        as_written,
        trapped,
        worked_out,
        ran_rules,
    })
}

/// The `E0310` of a check whose rule the run found false: worded as the
/// proofs word it (SPEC.md §7.19.3), without an example, since a constant
/// has no inputs, at the part of the value that breaks it (§10.4).
fn broken(program: &Program, check: &Check) -> Diagnostic {
    let function = &program.functions[check.function];
    let (what, rule) = match &check.rule {
        CheckedRule::Invariant { value, name } => (
            format!("the invariant `{name}` of `{value}`"),
            Rule {
                kind: "invariant",
                name: name.clone(),
                of: value.clone(),
            },
        ),
        CheckedRule::Requires { function, name } => (
            format!("the rule `{name}` of {}", function_text(function)),
            Rule {
                kind: "requires",
                name: name.clone(),
                of: declared_name(function).to_string(),
            },
        ),
    };
    let diagnostic = Diagnostic::new(
        Code::RuleBroken,
        function.path.clone(),
        function.sites[check.site],
        format!("{what} does not hold here"),
    );
    let mut steps = STEPS;
    pointed(
        program,
        Body::Function(function),
        &[],
        Asked {
            site: check.site,
            of_call: false,
            rule: &rule,
            kept: None,
        },
        diagnostic,
        &mut steps,
    )
    .with_rule(rule, Vec::new())
}

/// The literal of the run form for a value of type `ty` as a run wrote
/// it in JSON (SPEC.md §12.5).
fn literal(program: &Program, ty: &Ty, json: &Value) -> Option<Expr> {
    Some(match ty {
        Ty::Bool => Expr::Bool(json.as_bool()?),
        Ty::Int => Expr::Int(json.as_i64()?),
        Ty::Decimal => Expr::Dec(json.as_str()?.to_string()),
        Ty::String | Ty::Date | Ty::Instant => Expr::Text(json.as_str()?.to_string()),
        Ty::Option(inner) => match json {
            Value::Null => Expr::None {
                of: (**inner).clone(),
            },
            _ => Expr::Some(Box::new(literal(program, inner, json)?)),
        },
        Ty::List(element) => Expr::List {
            element: (**element).clone(),
            items: json
                .as_array()?
                .iter()
                .map(|item| literal(program, element, item))
                .collect::<Option<_>>()?,
            written: Default::default(),
        },
        Ty::ValueRef(name) => {
            let value = program.values.iter().position(|v| &v.name == name)?;
            let object = json.as_object()?;
            Expr::Record {
                value,
                fields: program.values[value]
                    .fields
                    .iter()
                    .map(|field| literal(program, &field.ty, object.get(&field.name)?))
                    .collect::<Option<_>>()?,
                written: Default::default(),
            }
        }
        // `{"Case": value}` (SPEC.md §7.29.6).
        Ty::Choice(name) => {
            let choice = program.choices.iter().position(|c| &c.name == name)?;
            let cases = &program.choices[choice].cases;
            // A state is written as an aggregate writes the one it is in.
            if let Some(state) = json.get("state").and_then(|state| state.as_str()) {
                let case = (cases.iter()).position(|c| state_of_case(c) == Some(state))?;
                let of = Box::new(literal(program, &cases[case], json)?);
                return Some(Expr::Case { choice, case, of });
            }
            let (case_name_written, of) = json.as_object()?.iter().next()?;
            let names = &program.choices[choice].names;
            let case = names
                .iter()
                .position(|name| unmarked(name) == *case_name_written)?;
            Expr::Case {
                choice,
                case,
                of: Box::new(literal(program, &cases[case], of)?),
            }
        }
        _ => return None,
    })
}
