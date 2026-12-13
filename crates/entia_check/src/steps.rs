//! What is proved of the invariants of an aggregate that read data
//! (SPEC.md §7.44.3): one step per constructor and per change action. A
//! step says, in the run form's own expressions, what the aggregate is
//! after the constructor or the action, so that the prover reads it as it
//! reads a function, and the Lean reference makes it again and compares.

use crate::core::{Field, TagExpr, Ty};
use crate::model::AggregateResult;
use crate::run::{
    Action, Aggregate, Create, Expr, FnStmt, OrderOp, Program, ProofStep, RuleAt, Stmt, Val,
};
use entia_diagnostics::Span;
use std::collections::HashMap;

/// A test of the aggregate's own states as an expression, with `tag(d)`
/// the state dimension `d` is in; `None` for one that reads an owned list
/// or a loop's entity.
pub fn test_expr(test: &TagExpr, tag: &dyn Fn(usize) -> Expr) -> Option<Expr> {
    Some(match test {
        TagExpr::Is(d, states) => states
            .iter()
            .map(|s| Expr::Equal {
                ty: Ty::Int,
                left: Box::new(tag(*d)),
                right: Box::new(Expr::Int(*s as i64)),
            })
            .reduce(|a, b| Expr::Or(Box::new(a), Box::new(b)))
            .unwrap_or(Expr::Bool(false)),
        TagExpr::Not(e) => Expr::Not(Box::new(test_expr(e, tag)?)),
        TagExpr::And(a, b) => Expr::And(Box::new(test_expr(a, tag)?), Box::new(test_expr(b, tag)?)),
        TagExpr::Or(a, b) => Expr::Or(Box::new(test_expr(a, tag)?), Box::new(test_expr(b, tag)?)),
        TagExpr::Lit(b) => Expr::Bool(*b),
        TagExpr::All(..) | TagExpr::Any(..) | TagExpr::Each(..) | TagExpr::Line(..) => return None,
    })
}

/// The states the model checker reaches, as a test of the aggregate's own
/// states: one of the tuples, each dimension in its state (SPEC.md
/// §7.44.3). `None` without tuples.
pub fn reachable_test(reachable: &[Vec<usize>]) -> Option<TagExpr> {
    reachable
        .iter()
        .filter_map(|tuple| {
            tuple
                .iter()
                .enumerate()
                .map(|(d, s)| TagExpr::Is(d, vec![*s]))
                .reduce(|a, b| TagExpr::And(Box::new(a), Box::new(b)))
        })
        .reduce(|a, b| TagExpr::Or(Box::new(a), Box::new(b)))
}

/// Gives the steps of the change actions of every aggregate the states
/// the model checker reaches as one more fact, after the others (SPEC.md
/// §7.44.3). `results` has one entry per aggregate, in order, and may go
/// on with the levels of entities.
pub fn with_reachable(program: &mut Program, results: &[AggregateResult]) {
    for (aggregate, result) in program.aggregates.iter_mut().zip(results) {
        if aggregate.steps.is_empty() || aggregate.dims.is_empty() {
            continue;
        }
        let Some(test) = reachable_test(&result.reachable) else {
            continue;
        };
        aggregate.reachable = result.reachable.clone();
        for step in aggregate.steps.iter_mut().filter(|s| !s.create) {
            let tags = step.states[0].0;
            let fact = test_expr(&test, &|d| Expr::Param(tags + d))
                .expect("a test of the aggregate's own states");
            step.requires.push(fact);
        }
    }
}

/// Where a constructor or an action is declared.
pub struct Declared {
    pub path: String,
    pub site: Span,
    /// The types of its parameters with their refinements.
    pub params: Vec<Ty>,
}

/// The steps of an aggregate: per constructor, then per constructor that
/// leaves the identity out, then per change action. None for an aggregate
/// without invariants that read data.
pub fn steps(
    aggregate: &Aggregate,
    field_types: &[Ty],
    declared: &HashMap<&str, Declared>,
) -> Vec<ProofStep> {
    if aggregate.rules.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for create in &aggregate.creates {
        out.push(create_step(aggregate, field_types, create, false, declared));
    }
    for create in &aggregate.drafts {
        out.push(create_step(aggregate, field_types, create, true, declared));
    }
    for action in aggregate.actions.iter().filter(|a| !a.delete) {
        out.push(action_step(aggregate, field_types, action, declared));
    }
    out
}

fn place(declared: &HashMap<&str, Declared>, name: &str) -> (String, Span, Vec<Ty>) {
    let d = declared
        .get(name)
        .expect("a declared constructor or action");
    (d.path.clone(), d.site, d.params.clone())
}

/// A constructor: every field is a parameter, and every dimension starts
/// in the state named (SPEC.md §7.12.4). A constructor that leaves the
/// identity out has it as one more parameter, about which nothing is
/// known.
fn create_step(
    aggregate: &Aggregate,
    field_types: &[Ty],
    create: &Create,
    draft: bool,
    declared: &HashMap<&str, Declared>,
) -> ProofStep {
    let (path, site, mut refined) = place(declared, &create.name);
    let mut params = create.params.clone();
    let mut shown: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let value = |v: &Val| match v {
        Val::Param(p) => Expr::Param(*p),
        Val::Some(p) => Expr::Some(Box::new(Expr::Param(*p))),
        Val::Let(k) => Expr::Let(*k),
        other => unreachable!("a constructor gives {other:?}"),
    };
    let mut fields: Vec<Expr> = create.fields.iter().map(value).collect();
    if draft {
        fields.insert(aggregate.key, Expr::Param(params.len()));
        params.push(Field {
            name: "#identity".to_string(),
            ty: aggregate.fields[aggregate.key].ty.clone(),
        });
        refined.push(field_types[aggregate.key].clone());
        shown.push(aggregate.fields[aggregate.key].name.clone());
    }
    let tag = |d: usize| Expr::Int(create.start[d].state as i64);
    let goals = aggregate
        .rules
        .iter()
        .enumerate()
        .map(|(rule, r)| RuleAt {
            rule,
            args: fields
                .iter()
                .cloned()
                .chain(
                    r.tests
                        .iter()
                        .map(|t| test_expr(t, &tag).expect("a test of the aggregate's own states")),
                )
                .collect(),
        })
        .collect();
    // The rules hold before the values are worked out; the values come
    // first in the let slots, then `ok` (SPEC.md §7.25.1, §7.44.3).
    let ok = create.lets.len();
    let mut let_types: Vec<Ty> = create
        .data
        .as_ref()
        .map(|d| d.let_types.clone())
        .unwrap_or_default();
    let_types.push(Ty::Bool);
    let mut body: Vec<FnStmt> = create
        .lets
        .iter()
        .enumerate()
        .map(|(slot, value)| FnStmt::Let {
            slot,
            value: value.clone(),
        })
        .collect();
    body.push(FnStmt::Let {
        slot: ok,
        value: Expr::Bool(true),
    });
    ProofStep {
        action: create.name.clone(),
        create: true,
        params,
        requires: create
            .guards
            .iter()
            .filter_map(|g| g.data.clone())
            .collect(),
        holds: Vec::new(),
        let_types,
        body,
        ok,
        goals,
        refined,
        shown,
        states: Vec::new(),
        path,
        site,
    }
}

/// What a step of a change action is made of while its body is read.
struct Build<'a> {
    aggregate: &'a Aggregate,
    field_types: &'a [Ty],
    params: Vec<Field>,
    refined: Vec<Ty>,
    shown: Vec<String>,
    /// The first parameter that is the state of a dimension.
    tags: usize,
    /// The let slot of `ok`; the fields after the step follow, then the
    /// states of the dimensions after it.
    ok: usize,
}

impl Build<'_> {
    fn before(&self, field: usize) -> Expr {
        Expr::AggregateField {
            of: Box::new(Expr::Param(0)),
            aggregate: self.aggregate.name.clone(),
            field,
        }
    }

    fn field_slot(&self, field: usize) -> usize {
        self.ok + 1 + field
    }

    fn tag_slot(&self, dim: usize) -> usize {
        self.ok + 1 + self.aggregate.fields.len() + dim
    }

    /// A parameter about which nothing is known but its type: what a
    /// change that the steps do not say leaves behind.
    fn unknown(&mut self, ty: &Ty, refined: &Ty) -> Expr {
        self.params.push(Field {
            name: format!("#unknown{}", self.params.len()),
            ty: ty.clone(),
        });
        self.refined.push(refined.clone());
        self.shown.push(String::new());
        Expr::Param(self.params.len() - 1)
    }

    fn unknown_field(&mut self, field: usize) -> FnStmt {
        let ty = self.aggregate.fields[field].ty.clone();
        let refined = self.field_types[field].clone();
        FnStmt::Let {
            slot: self.field_slot(field),
            value: self.unknown(&ty, &refined),
        }
    }

    fn block(&mut self, body: &[Stmt]) -> Vec<FnStmt> {
        let mut out = Vec::new();
        for stmt in body {
            match stmt {
                Stmt::Let { slot, value } => out.push(FnStmt::Let {
                    slot: *slot,
                    value: value.clone(),
                }),
                Stmt::IfData {
                    slot,
                    then,
                    otherwise,
                } => out.push(FnStmt::If {
                    cond: Expr::Let(*slot),
                    then: self.block(then),
                    otherwise: self.block(otherwise),
                }),
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let tags = self.tags;
                    let cond = match test_expr(cond, &|d| Expr::Param(tags + d)) {
                        Some(cond) => cond,
                        None => self.unknown(&Ty::Bool, &Ty::Bool),
                    };
                    out.push(FnStmt::If {
                        cond,
                        then: self.block(then),
                        otherwise: self.block(otherwise),
                    });
                }
                // The dimension is in one of the sources before the step,
                // or the action fails (SPEC.md §12.3).
                Stmt::Move {
                    dim,
                    sources,
                    target,
                    ..
                } => {
                    let tags = self.tags;
                    let from = test_expr(&TagExpr::Is(*dim, sources.clone()), &|d| {
                        Expr::Param(tags + d)
                    })
                    .expect("a test of one dimension");
                    out.push(FnStmt::Let {
                        slot: self.ok,
                        value: Expr::And(Box::new(Expr::Let(self.ok)), Box::new(from)),
                    });
                    out.push(FnStmt::Let {
                        slot: self.tag_slot(*dim),
                        value: Expr::Int(*target as i64),
                    });
                }
                Stmt::Set { field, value } => {
                    let value = match value {
                        Val::Param(p) => Some(Expr::Param(1 + p)),
                        Val::Let(slot) => Some(Expr::Let(*slot)),
                        Val::Some(p) => Some(Expr::Some(Box::new(Expr::Param(1 + p)))),
                        Val::Appended(_) | Val::Removed(_) => None,
                    };
                    out.push(match value {
                        Some(value) => FnStmt::Let {
                            slot: self.field_slot(*field),
                            value,
                        },
                        None => self.unknown_field(*field),
                    });
                }
                Stmt::Append { field, param } => {
                    let Ty::List(element) = &self.aggregate.fields[*field].ty else {
                        unreachable!("`append` on a field that is no list")
                    };
                    out.push(FnStmt::Let {
                        slot: self.field_slot(*field),
                        value: Expr::ListAppend {
                            element: (**element).clone(),
                            of: Box::new(self.before(*field)),
                            item: Box::new(Expr::Param(1 + param)),
                        },
                    });
                }
                Stmt::Remove { field, .. } => out.push(self.unknown_field(*field)),
                // The steps do not say what a change of an owned list
                // leaves (SPEC.md §7.44.5).
                Stmt::Add { list, .. }
                | Stmt::Drop { list, .. }
                | Stmt::At { list, .. }
                | Stmt::ForEach { list, .. } => {
                    let field = self.aggregate.lists[*list];
                    out.push(self.unknown_field(field));
                }
            }
        }
        out
    }
}

fn action_step(
    aggregate: &Aggregate,
    field_types: &[Ty],
    action: &Action,
    declared: &HashMap<&str, Declared>,
) -> ProofStep {
    let (path, site, own_types) = place(declared, &action.name);
    let own = 1 + action.params.len();
    // The aggregate before the step, the action's parameters, and with
    // data its tests of states and the fields of states it reads (SPEC.md
    // §7.12.11).
    let (mut params, mut refined, lets) = match &action.data {
        Some(data) => (
            data.params.clone(),
            data.refined.params.clone(),
            data.let_types.clone(),
        ),
        None => {
            let mut params = vec![Field {
                name: String::new(),
                ty: Ty::Aggregate(aggregate.name.clone()),
            }];
            params.extend(action.params.iter().cloned());
            let mut refined = vec![Ty::Aggregate(aggregate.name.clone())];
            refined.extend(own_types);
            (params, refined, Vec::new())
        }
    };
    let mut shown: Vec<String> = params
        .iter()
        .map(|p| match p.name.starts_with('#') {
            true => String::new(),
            false => p.name.clone(),
        })
        .collect();
    let tags = params.len();
    let mut states = Vec::new();
    for (d, dim) in aggregate.dims.iter().enumerate() {
        states.push((
            tags + d,
            dim.states.iter().map(|s| s.name.clone()).collect(),
        ));
        params.push(Field {
            name: format!("#state{d}"),
            ty: Ty::Int,
        });
        refined.push(Ty::Int);
        shown.push(dim.name.clone());
    }
    let ok = lets.len();
    let mut build = Build {
        aggregate,
        field_types,
        params,
        refined,
        shown,
        tags,
        ok,
    };
    let before_tag = |d: usize| Expr::Param(tags + d);
    let mut requires = Vec::new();
    // Each dimension is in one of its states.
    for (d, dim) in aggregate.dims.iter().enumerate() {
        let order = |op, right: i64| Expr::Order {
            op,
            dec: false,
            left: Box::new(before_tag(d)),
            right: Box::new(Expr::Int(right)),
        };
        requires.push(Expr::And(
            Box::new(order(OrderOp::Ge, 0)),
            Box::new(order(OrderOp::Lt, dim.states.len() as i64)),
        ));
    }
    // The tests of states the action's data reads are those of the states
    // before the step (SPEC.md §7.7.1).
    for (k, test) in action.tests.iter().enumerate() {
        if let Some(test) = test_expr(test, &before_tag) {
            requires.push(Expr::Equal {
                ty: Ty::Bool,
                left: Box::new(Expr::Param(own + k)),
                right: Box::new(test),
            });
        }
    }
    // The action's rules hold, or it fails (SPEC.md §12.3).
    for rule in &action.guards {
        match &rule.data {
            Some(data) => requires.push(data.clone()),
            None => requires.extend(test_expr(&rule.cond, &before_tag)),
        }
    }
    // The invariants on states hold in every state the aggregate reaches
    // (SPEC.md §7.8).
    for invariant in &aggregate.invariants {
        requires.extend(test_expr(&invariant.expr, &before_tag));
    }
    let fields = aggregate.fields.len();
    let holds = aggregate
        .rules
        .iter()
        .enumerate()
        .map(|(rule, r)| RuleAt {
            rule,
            args: (0..fields)
                .map(|k| build.before(k))
                .chain(r.tests.iter().map(|t| {
                    test_expr(t, &before_tag).expect("a test of the aggregate's own states")
                }))
                .collect(),
        })
        .collect();
    let mut body = vec![FnStmt::Let {
        slot: ok,
        value: Expr::Bool(true),
    }];
    for k in 0..fields {
        body.push(FnStmt::Let {
            slot: build.field_slot(k),
            value: build.before(k),
        });
    }
    for d in 0..aggregate.dims.len() {
        body.push(FnStmt::Let {
            slot: build.tag_slot(d),
            value: before_tag(d),
        });
    }
    body.extend(build.block(&action.body));
    let after_tag = |d: usize| Expr::Let(build.tag_slot(d));
    let goals = aggregate
        .rules
        .iter()
        .enumerate()
        .map(|(rule, r)| RuleAt {
            rule,
            args: (0..fields)
                .map(|k| Expr::Let(build.field_slot(k)))
                .chain(r.tests.iter().map(|t| {
                    test_expr(t, &after_tag).expect("a test of the aggregate's own states")
                }))
                .collect(),
        })
        .collect();
    let mut let_types = lets;
    let_types.push(Ty::Bool);
    let_types.extend(aggregate.fields.iter().map(|f| f.ty.clone()));
    let_types.extend(aggregate.dims.iter().map(|_| Ty::Int));
    ProofStep {
        action: action.name.clone(),
        create: false,
        params: build.params,
        requires,
        holds,
        let_types,
        body,
        ok,
        goals,
        refined: build.refined,
        shown: build.shown,
        states,
        path,
        site,
    }
}
