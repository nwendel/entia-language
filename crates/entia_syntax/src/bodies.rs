//! The bodies of actions, constructors and deletions as statements of the
//! one body language (SPEC.md §7.12.11).

use crate::ast::{
    Action, Change, ChangeOp, ComputedInit, CtorStmt, FieldEdit, FieldInit, LineChange, Move, Name,
    NewState, Place, PlaceStep, Return, Statement, Stmt, StmtKind, ValueExpr, ValueExprKind,
};
use entia_diagnostics::Span;

fn read(name: &Name) -> ValueExpr {
    ValueExpr {
        kind: ValueExprKind::Name(name.text.clone()),
        span: name.span,
    }
}

fn supplied(supplies: &[FieldInit], computed: &[ComputedInit]) -> Vec<(Name, ValueExpr)> {
    let named = supplies.iter().map(|s| (s.field.clone(), read(&s.param)));
    let given = computed.iter().map(|c| (c.field.clone(), c.value.clone()));
    named.chain(given).collect()
}

fn moved(m: &Move) -> ChangeOp {
    ChangeOp::Move {
        sources: m.sources.clone(),
        target: m.target.clone(),
        fields: supplied(&m.supplies, &m.computed),
    }
}

/// `field.append(e)` or `field.remove(e)`.
fn edited(operation: &Name, param: &Name) -> ChangeOp {
    match operation.text.as_str() {
        "append" => ChangeOp::Append(read(param)),
        _ => ChangeOp::Remove(read(param)),
    }
}

/// `change` on the entity `root` with `steps` names.
fn entity_change(
    root: &Name,
    mut steps: Vec<PlaceStep>,
    change: &LineChange,
    span: Span,
) -> Statement {
    let mut field = |name: &Name| steps.push(PlaceStep::Field(name.clone()));
    let op = match change {
        LineChange::Move(m) => {
            field(&m.dimension);
            moved(m)
        }
        LineChange::Assign { field: f, param } => {
            field(f);
            ChangeOp::Set(read(param))
        }
        LineChange::Compute { field: f, value } => {
            field(f);
            ChangeOp::Set(value.clone())
        }
        LineChange::List {
            field: f,
            operation,
            param,
        } => {
            field(f);
            edited(operation, param)
        }
        LineChange::Nested { list, key, change } => {
            field(list);
            steps.push(PlaceStep::Identity(read(key)));
            return entity_change(root, steps, change, span);
        }
        LineChange::Drop { list, key, name } => {
            field(list);
            steps.push(PlaceStep::Identity(read(key)));
            ChangeOp::Delete(name.clone())
        }
    };
    Statement::Change(Change {
        place: Place {
            root: root.clone(),
            steps,
        },
        op,
        span,
    })
}

fn statement(stmt: &Stmt) -> Statement {
    let span = stmt.span;
    let on = |root: &Name, steps: Vec<PlaceStep>, op: ChangeOp| {
        Statement::Change(Change {
            place: Place {
                root: root.clone(),
                steps,
            },
            op,
            span,
        })
    };
    match &stmt.kind {
        StmtKind::Let { name, ty, value } => Statement::Let {
            name: name.clone(),
            ty: ty.clone(),
            value: value.clone(),
        },
        StmtKind::Move(m) => on(&m.dimension, Vec::new(), moved(m)),
        StmtKind::Edit(FieldEdit::Assign { field, param }) => {
            on(field, Vec::new(), ChangeOp::Set(read(param)))
        }
        StmtKind::Edit(FieldEdit::Compute { field, value }) => {
            on(field, Vec::new(), ChangeOp::Set(value.clone()))
        }
        StmtKind::Edit(FieldEdit::List {
            param,
            deletion: Some(d),
            ..
        }) => on(
            &d.list,
            vec![PlaceStep::Identity(read(param))],
            ChangeOp::Delete(d.name.clone()),
        ),
        StmtKind::Edit(FieldEdit::List {
            field,
            operation,
            param,
            deletion: None,
        }) => on(field, Vec::new(), edited(operation, param)),
        StmtKind::Call(call) => Statement::Do(ValueExpr {
            kind: ValueExprKind::Call {
                name: call.name.clone(),
                args: call.args.iter().map(read).collect(),
                close: call.span,
            },
            span: call.span,
        }),
        StmtKind::Line { list, key, change } => {
            entity_change(list, vec![PlaceStep::Identity(read(key))], change, span)
        }
        StmtKind::Each { line, change } => entity_change(line, Vec::new(), change, span),
        StmtKind::ForEach(each) => Statement::ForList {
            name: each.line.clone(),
            list: match &each.owner {
                Some(owner) => ValueExpr {
                    kind: ValueExprKind::Field {
                        of: Box::new(read(owner)),
                        field: each.list.clone(),
                    },
                    span: each.list.span,
                },
                None => read(&each.list),
            },
            invariants: Vec::new(),
            body: statements(&each.body),
        },
        StmtKind::If(i) => Statement::If {
            cond: i.cond.clone(),
            then: statements(&i.then),
            otherwise: (!i.otherwise.is_empty()).then(|| statements(&i.otherwise)),
        },
    }
}

fn statements(body: &[Stmt]) -> Vec<Statement> {
    body.iter().map(statement).collect()
}

fn made(ret: &Return, span: Span) -> Statement {
    let name = ret.returned.clone().unwrap_or(Name {
        text: String::new(),
        span,
    });
    Statement::Return(ValueExpr {
        kind: ValueExprKind::New {
            name,
            wrapper: ret.wrapper.clone(),
            fields: supplied(&ret.inits, &ret.computed_inits),
            start: ret
                .starts
                .iter()
                .map(|s| NewState {
                    dimension: s.dimension.clone(),
                    state: s.state.clone(),
                    fields: supplied(&s.supplies, &s.computed),
                })
                .collect(),
        },
        span,
    })
}

impl Action {
    /// The body as statements.
    pub fn statements(&self) -> Vec<Statement> {
        if self.kind != crate::ast::ActionKind::New {
            return statements(&self.body);
        }
        let first = Return {
            returned: self.returned.clone(),
            wrapper: self.wrapper.clone(),
            inits: self.inits.clone(),
            computed_inits: self.computed_inits.clone(),
            starts: self.starts.clone(),
        };
        let returns: Vec<&Return> = std::iter::once(&first).chain(&self.others).collect();
        match &self.branches {
            Some(tree) => self.branch(tree, &returns),
            None => {
                let mut out = statements(&self.body);
                out.push(made(&first, self.dotted));
                out
            }
        }
    }

    fn branch(&self, tree: &[CtorStmt], returns: &[&Return]) -> Vec<Statement> {
        tree.iter()
            .map(|stmt| match stmt {
                CtorStmt::Let(k) => statement(&self.body[*k]),
                CtorStmt::Return { index, span } => made(returns[*index], *span),
                CtorStmt::If {
                    cond,
                    then,
                    otherwise,
                    ..
                } => Statement::If {
                    cond: cond.clone(),
                    then: self.branch(then, returns),
                    otherwise: (!otherwise.is_empty()).then(|| self.branch(otherwise, returns)),
                },
            })
            .collect()
    }
}
