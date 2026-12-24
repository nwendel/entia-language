//! What a command hands to an operation that takes it over (SPEC.md
//! §7.16.3): the aggregate of a store's `insert`, what a deletion gave to
//! its `delete`, and the `Unidentified<...>` of `withIdentity`. Each is
//! held by a `let`; an expression written there gets a `let` of its own in
//! front, with a name no program can write, so that both read the same.

use crate::standard;
use entia_syntax::ast::{Command, Name, Statement, ValueExpr, ValueExprKind};

/// The first character of the name of a `let` nobody wrote.
const MADE: char = '#';

/// Whether nobody wrote the `let` called `name`.
pub(crate) fn is_made(name: &str) -> bool {
    name.starts_with(MADE)
}

/// How a message calls the `let` called `name`.
pub(crate) fn called(name: &str) -> String {
    match is_made(name) {
        true => "what is given here".to_string(),
        false => format!("`{name}`"),
    }
}

/// The command with those `let`s; `None` when it needs none.
pub(crate) fn named(command: &Command) -> Option<Command> {
    let mut made = 0;
    let body = block(&command.body.body, &mut made);
    (made > 0).then(|| {
        let mut command = command.clone();
        command.body.body = body;
        command
    })
}

fn block(statements: &[Statement], made: &mut usize) -> Vec<Statement> {
    let mut out = Vec::new();
    for statement in statements {
        let mut statement = statement.clone();
        match &mut statement {
            Statement::Let { value, .. }
            | Statement::Var { value, .. }
            | Statement::Assign { value, .. }
            | Statement::Do(value)
            | Statement::Try { call: value, .. } => call(value, made, &mut out),
            Statement::LetMany(lets) => {
                for made_let in lets {
                    if let Statement::Let { value, .. }
                    | Statement::Var { value, .. }
                    | Statement::Try { call: value, .. } = made_let
                    {
                        call(value, made, &mut out);
                    }
                }
            }
            Statement::For { body, .. }
            | Statement::ForList { body, .. }
            | Statement::Repeat { body, .. } => *body = block(body, made),
            Statement::If {
                then, otherwise, ..
            } => {
                *then = block(then, made);
                if let Some(otherwise) = otherwise {
                    *otherwise = block(otherwise, made);
                }
            }
            Statement::When { arms, .. } => {
                for arm in arms {
                    arm.body = block(&arm.body, made);
                }
            }
            Statement::Move { .. }
            | Statement::AssignMany { .. }
            | Statement::Return(_)
            | Statement::Stop(_)
            | Statement::Fail { .. }
            | Statement::Defer { .. } => {}
        }
        out.push(statement);
    }
    out
}

/// Puts what `value` takes over in a `let` of its own, when `value` is such
/// a call and it is not a name already.
fn call(value: &mut ValueExpr, made: &mut usize, out: &mut Vec<Statement>) {
    let library = standard::load();
    let given = match &mut value.kind {
        ValueExprKind::Group(inner) => return call(inner, made, out),
        ValueExprKind::Operation {
            effect, name, args, ..
        } if library.is_store(&effect.text)
            && matches!(name.text.as_str(), "insert" | "delete") =>
        {
            args.first_mut()
        }
        ValueExprKind::Call { name, args, .. } if name.text == standard::IDENTIFY => {
            args.first_mut()
        }
        _ => None,
    };
    let Some(given) = given else {
        return;
    };
    if matches!(given.ungrouped().kind, ValueExprKind::Name(_)) {
        return;
    }
    call(given, made, out);
    *made += 1;
    let name = format!("{MADE}given{made}");
    let value = std::mem::replace(&mut given.kind, ValueExprKind::Name(name.clone()));
    let span = given.span;
    out.push(Statement::Let {
        name: Name { text: name, span },
        ty: None,
        value: ValueExpr { kind: value, span },
    });
}
