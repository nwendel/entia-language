//! Tests of states as ordinary `Bool` values (SPEC.md §7.7): `d is S` of a
//! dimension of the aggregate (or entity) the values are written in, read
//! by the dimension's name, is worked out on its tags before the step, one
//! `Bool` per dimension and state it tests; `e.d is S` of an expression
//! `e` whose type is an entity reads that entity's tag.

use entia_syntax::ast::{Decl, Expr as AstExpr, Name, ValueExpr, ValueExprKind};

/// The name of the `Bool` parameter that holds test `k`: not a name a
/// program can write. There is no limit on how many: each name is made
/// once and kept for the rest of the check.
pub(crate) fn name(k: usize) -> &'static str {
    use std::sync::{Mutex, OnceLock};
    static NAMES: OnceLock<Mutex<Vec<&'static str>>> = OnceLock::new();
    let mut names = NAMES
        .get_or_init(|| Mutex::new(Vec::new()))
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    while names.len() <= k {
        let next = format!("#test{}", names.len());
        names.push(Box::leak(next.into_boxed_str()));
    }
    names[k]
}

/// Whether a name is one of the tests' parameters.
pub(crate) fn is_name(name: &str) -> bool {
    name.starts_with("#test")
}

/// The tests of `decl`'s own states the expressions make: per `d is S1 or
/// S2` of a dimension `d` of `decl` read by its name, the pairs (`d`,
/// `S1`), (`d`, `S2`), each once, in the order of the dimensions and their
/// states. A dimension or state `decl` does not have is left out (the
/// checker reports it where the test is).
pub(crate) fn pairs<'e>(
    decl: &Decl,
    exprs: impl IntoIterator<Item = &'e ValueExpr>,
) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for e in exprs {
        visit(e, &mut |v| {
            if let ValueExprKind::IsStates { of, states } = &v.kind
                && let ValueExprKind::Name(n) = &of.ungrouped().kind
                && let Some(d) = decl.dimensions.iter().position(|d| d.name.text == *n)
            {
                for state in states {
                    if let Some(s) = decl.dimensions[d]
                        .states
                        .iter()
                        .position(|c| c.name.text == state.text)
                        && !out.contains(&(d, s))
                    {
                        out.push((d, s));
                    }
                }
            }
        });
    }
    out.sort();
    out
}

/// Test (`d`, `s`) as the state checker reads it: `d is S`.
pub(crate) fn atom(decl: &Decl, (d, s): (usize, usize)) -> AstExpr {
    let dim = &decl.dimensions[d];
    AstExpr::Is {
        dimension: Name {
            text: dim.name.text.clone(),
            span: dim.name.span,
        },
        states: vec![Name {
            text: dim.states[s].name.text.clone(),
            span: dim.states[s].name.span,
        }],
    }
}

/// Whether `e` tests the states of a dimension read by its name
/// somewhere: a lambda inside it then reads the tests' parameters.
pub(crate) fn by_name(e: &ValueExpr) -> bool {
    let mut found = false;
    visit(e, &mut |v| {
        if let ValueExprKind::IsStates { of, .. } = &v.kind
            && matches!(of.ungrouped().kind, ValueExprKind::Name(_))
        {
            found = true;
        }
    });
    found
}

/// Calls `f` on `e` and every expression inside it.
pub(crate) fn visit(e: &ValueExpr, f: &mut dyn FnMut(&ValueExpr)) {
    f(e);
    let all = |es: &[ValueExpr], f: &mut dyn FnMut(&ValueExpr)| {
        for e in es {
            visit(e, f);
        }
    };
    match &e.kind {
        ValueExprKind::Template(es) | ValueExprKind::List(es) => all(es, f),
        ValueExprKind::Call { args, .. }
        | ValueExprKind::Operation { args, .. }
        | ValueExprKind::ActionCall { args, .. } => all(args, f),
        ValueExprKind::FieldCall { of, args, .. } => {
            visit(of, f);
            all(args, f);
        }
        ValueExprKind::Record { fields, .. } => {
            for (_, v) in fields {
                visit(v, f);
            }
        }
        ValueExprKind::New { fields, start, .. } => {
            for v in ValueExpr::given(fields, start) {
                visit(v, f);
            }
        }
        ValueExprKind::With { base, fields } => {
            visit(base, f);
            for (_, v) in fields {
                visit(v, f);
            }
        }
        ValueExprKind::Field { of, .. }
        | ValueExprKind::Unary { of, .. }
        | ValueExprKind::Group(of)
        | ValueExprKind::IsNone(of)
        | ValueExprKind::IsStates { of, .. } => visit(of, f),
        ValueExprKind::Lambda { body, .. } => visit(body, f),
        ValueExprKind::Binary { left, right, .. } => {
            visit(left, f);
            visit(right, f);
        }
        ValueExprKind::Else { of, otherwise } => {
            visit(of, f);
            visit(otherwise, f);
        }
        ValueExprKind::Integer(_)
        | ValueExprKind::Decimal(_)
        | ValueExprKind::String(_)
        | ValueExprKind::Bool(_)
        | ValueExprKind::None
        | ValueExprKind::Constant { .. }
        | ValueExprKind::Name(_) => {}
    }
}

/// The tests of the aggregate's own states an action's values make
/// (SPEC.md §7.7): in its rules and conditions that read data, and in
/// its other values. A rule or condition on states alone is the state
/// checker's.
pub(crate) fn of_action(decl: &Decl, action: &entia_syntax::ast::Action) -> Vec<(usize, usize)> {
    let mut exprs: Vec<&ValueExpr> = action.data_rules().map(|r| &r.expr).collect();
    body_values(&action.body, &mut exprs);
    pairs(decl, exprs)
}

/// Every value written in a body, at any depth: the conditions that read
/// data among them.
pub(crate) fn body_values<'s>(body: &'s [entia_syntax::ast::Stmt], out: &mut Vec<&'s ValueExpr>) {
    use entia_syntax::ast::{FieldEdit, LineChange, StmtKind};
    fn change<'s>(c: &'s LineChange, out: &mut Vec<&'s ValueExpr>) {
        match c {
            LineChange::Move(m) => out.extend(m.computed.iter().map(|c| &c.value)),
            LineChange::Compute { value, .. } => out.push(value),
            LineChange::Nested { change: c, .. } => change(c, out),
            _ => {}
        }
    }
    for stmt in body {
        match &stmt.kind {
            StmtKind::Let { value, .. } | StmtKind::Edit(FieldEdit::Compute { value, .. }) => {
                out.push(value)
            }
            StmtKind::Move(m) => out.extend(m.computed.iter().map(|c| &c.value)),
            StmtKind::Line { change: c, .. } | StmtKind::Each { change: c, .. } => change(c, out),
            // Inside a loop every condition is a value (SPEC.md §7.56).
            StmtKind::ForEach(each) => {
                let mut inner = Vec::new();
                body_values(&each.body, &mut inner);
                out.extend(inner);
                loop_conditions(&each.body, out);
            }
            StmtKind::If(branch) => {
                out.extend(branch.data());
                body_values(&branch.then, out);
                body_values(&branch.otherwise, out);
            }
            StmtKind::Edit(_) | StmtKind::Call(_) => {}
        }
    }
}

/// The conditions of the `if`s in a loop's body, at any depth.
fn loop_conditions<'s>(body: &'s [entia_syntax::ast::Stmt], out: &mut Vec<&'s ValueExpr>) {
    use entia_syntax::ast::StmtKind;
    for stmt in body {
        match &stmt.kind {
            StmtKind::If(branch) => {
                out.push(&branch.cond);
                loop_conditions(&branch.then, out);
                loop_conditions(&branch.otherwise, out);
            }
            StmtKind::ForEach(each) => loop_conditions(&each.body, out),
            _ => {}
        }
    }
}
