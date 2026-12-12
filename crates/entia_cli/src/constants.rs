//! Constants are worked out when the program is built (SPEC.md §7.42.6):
//! each runs once, as the function without parameters it is, and its body
//! becomes the value it gave. The proofs and the code then see that value.

use entia_check::core::Ty;
use entia_check::run::{Expr, FnStmt, Program};
use entia_diagnostics::{Code, Diagnostic, Span};
use serde_json::Value;

/// Whether a function of the run form is a constant: only a constant's
/// name, `Int.zero`, starts with a capital; a lambda written in it is
/// `Int.zero.lambda1`.
pub fn is_constant(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase()) && name.matches('.').count() == 1
}

/// The files of the program's constants.
pub fn files(program: &Program) -> Vec<String> {
    program
        .functions
        .iter()
        .filter(|f| is_constant(&f.name))
        .map(|f| f.path.clone())
        .collect()
}

/// Runs every constant with `run` (the JSON a run of a function without
/// parameters leaves, SPEC.md §12.8) and puts the value it gave in its
/// body. A constant whose run fails is reported at `span_of` its name.
pub fn fold(
    program: &mut Program,
    run: impl Fn(&str) -> Result<String, String>,
    span_of: impl Fn(&str) -> Span,
) -> Result<Vec<Diagnostic>, String> {
    let mut out = Vec::new();
    let mut values = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        if !is_constant(&function.name) {
            continue;
        }
        let output = run(&function.name)?;
        let json: Value = serde_json::from_str(&output)
            .map_err(|e| format!("the run of `{}` gave no JSON: {e}", function.name))?;
        if json["result"] != "ok" {
            let failure = json["failure"]["name"]
                .as_str()
                .map(str::to_string)
                .unwrap_or_else(|| json["failure"].to_string());
            out.push(
                Diagnostic::new(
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
            );
            continue;
        }
        let Some(literal) = literal(program, &function.result, &json["value"]) else {
            // A value the run form cannot write as a literal: the body
            // stays, and every use runs it.
            continue;
        };
        values.push((index, literal));
    }
    for (index, literal) in values {
        let function = &mut program.functions[index];
        function.body = vec![FnStmt::Return(literal)];
        function.let_types.clear();
        function.refined.lets.clear();
    }
    Ok(out)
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
            }
        }
        // `{"Case": value}` (SPEC.md §7.29.6).
        Ty::Choice(name) => {
            let choice = program.choices.iter().position(|c| &c.name == name)?;
            let (case_name_written, of) = json.as_object()?.iter().next()?;
            let cases = &program.choices[choice].cases;
            let case = cases
                .iter()
                .position(|c| case_name(c).as_deref() == Some(case_name_written.as_str()))?;
            Expr::Case {
                choice,
                case,
                of: Box::new(literal(program, &cases[case], of)?),
            }
        }
        _ => return None,
    })
}

/// The name a case has in JSON, as the code generator writes it.
fn case_name(ty: &Ty) -> Option<String> {
    Some(match ty {
        Ty::ValueRef(name) => name.clone(),
        Ty::Bool => "Bool".to_string(),
        Ty::Int => "Int".to_string(),
        Ty::Decimal => "Decimal".to_string(),
        Ty::String => "String".to_string(),
        Ty::Date => "Date".to_string(),
        Ty::Instant => "Instant".to_string(),
        _ => return None,
    })
}
