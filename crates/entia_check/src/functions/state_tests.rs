//! Tests of states as ordinary `Bool` values (SPEC.md §7.7): `d is S` of a
//! dimension of the aggregate (or entity) the values are written in, read
//! by the dimension's name, is worked out on its tags before the step, one
//! `Bool` per dimension and state it tests; `e.d is S` of an expression
//! `e` whose type is an entity reads that entity's tag.

use entia_syntax::ast::{Decl, Expr as AstExpr, Name, ValueExpr, ValueExprKind};

/// The name of the `Bool` parameter that holds test `k`: not a name a
/// program can write.
pub(crate) fn name(k: usize) -> &'static str {
    NAMES_TEXT[k]
}

const NAMES_TEXT: [&str; 64] = [
    "#test0", "#test1", "#test2", "#test3", "#test4", "#test5", "#test6", "#test7", "#test8",
    "#test9", "#test10", "#test11", "#test12", "#test13", "#test14", "#test15", "#test16",
    "#test17", "#test18", "#test19", "#test20", "#test21", "#test22", "#test23", "#test24",
    "#test25", "#test26", "#test27", "#test28", "#test29", "#test30", "#test31", "#test32",
    "#test33", "#test34", "#test35", "#test36", "#test37", "#test38", "#test39", "#test40",
    "#test41", "#test42", "#test43", "#test44", "#test45", "#test46", "#test47", "#test48",
    "#test49", "#test50", "#test51", "#test52", "#test53", "#test54", "#test55", "#test56",
    "#test57", "#test58", "#test59", "#test60", "#test61", "#test62", "#test63",
];

/// How many tests a set of values may make.
pub(crate) const MAX: usize = NAMES_TEXT.len();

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
            StmtKind::ForEach(each) => body_values(&each.body, out),
            StmtKind::If(branch) => {
                out.extend(branch.data());
                body_values(&branch.then, out);
                body_values(&branch.otherwise, out);
            }
            StmtKind::Edit(_) | StmtKind::Call(_) => {}
        }
    }
}
