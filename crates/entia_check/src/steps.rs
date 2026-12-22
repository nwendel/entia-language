//! What is proved of the invariants of an aggregate that read data
//! (SPEC.md §7.44.3): one step per constructor and per change action. A
//! step says, in the run form's own expressions, what the aggregate is
//! after the constructor or the action, so that the prover reads it as it
//! reads a function, and the Lean reference makes it again and compares.

use crate::core::{EntityDecl, Field, TagExpr, Ty};
use crate::functions::EACH;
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
    test_values(test, tag, &|_| None)
}

/// [`test_expr`] with each part on data (`Value(k)`, SPEC.md §7.7.1) read
/// as the `Bool` expression `value(k)` (Lean `testExpr`).
pub fn test_values(
    test: &TagExpr,
    tag: &dyn Fn(usize) -> Expr,
    value: &dyn Fn(usize) -> Option<Expr>,
) -> Option<Expr> {
    let go = |e: &TagExpr| test_values(e, tag, value);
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
        TagExpr::Not(e) => Expr::Not(Box::new(go(e)?)),
        TagExpr::And(a, b) => Expr::And(Box::new(go(a)?), Box::new(go(b)?)),
        TagExpr::Or(a, b) => Expr::Or(Box::new(go(a)?), Box::new(go(b)?)),
        TagExpr::Lit(b) => Expr::Bool(*b),
        TagExpr::Value(k) => value(*k)?,
        TagExpr::All(..)
        | TagExpr::Any(..)
        | TagExpr::Each(..)
        | TagExpr::Line(..)
        | TagExpr::Sub(..)
        | TagExpr::Data(..) => return None,
    })
}

/// The part on data of a condition outside any loop in a step's body: its
/// let slot, read as `value = true` (SPEC.md §7.7.1, Lean `memberTest`).
fn let_value(k: usize) -> Option<Expr> {
    Some(Expr::Equal {
        ty: Ty::Bool,
        left: Box::new(Expr::Let(k)),
        right: Box::new(Expr::Bool(true)),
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
/// leaves the identity out, then per change action.
pub fn steps(
    aggregate: &Aggregate,
    field_types: &[Ty],
    entities: &[EntityDecl],
    declared: &HashMap<&str, Declared>,
) -> Vec<ProofStep> {
    let mut out = Vec::new();
    for create in &aggregate.creates {
        out.push(create_step(aggregate, field_types, create, false, declared));
    }
    for create in &aggregate.drafts {
        out.push(create_step(aggregate, field_types, create, true, declared));
    }
    for action in aggregate.actions.iter().filter(|a| !a.delete) {
        out.push(action_step(
            aggregate,
            field_types,
            entities,
            action,
            declared,
        ));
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
    // A return of a constructor with `if` is made only where the way to
    // it holds (SPEC.md §7.57).
    body.push(FnStmt::Let {
        slot: ok,
        value: create.way(),
    });
    ProofStep {
        action: create.name.clone(),
        create: true,
        params,
        requires: create.rules.clone(),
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
    /// The entities of the program, for the owned lists of an aggregate's
    /// step; none for a step of an entity's invariants.
    entities: &'a [EntityDecl],
    /// The values loops work out for each of their entities, by let slot
    /// (SPEC.md §7.12.13).
    each: HashMap<usize, Expr>,
}

impl<'a> Build<'a> {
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
    /// A condition `quant_read` read: its unknown `Bool`s, or one unknown
    /// `Bool` for the whole condition when it could not be read.
    fn cond_of(&mut self, (read, quants): (Option<Expr>, usize)) -> Expr {
        match read {
            Some(e) => {
                for _ in 0..quants {
                    self.unknown(&Ty::Bool, &Ty::Bool);
                }
                e
            }
            None => self.unknown(&Ty::Bool, &Ty::Bool),
        }
    }

    fn unknown(&mut self, ty: &Ty, refined: &Ty) -> Expr {
        self.params.push(Field {
            name: format!("#unknown{}", self.params.len()),
            ty: ty.clone(),
        });
        self.refined.push(refined.clone());
        self.shown.push(String::new());
        Expr::Param(self.params.len() - 1)
    }

    /// The field of an owned list and its entity.
    fn owned(&self, list: usize) -> (usize, &'a EntityDecl) {
        let field = self.aggregate.lists[list];
        let Ty::List(element) = &self.aggregate.fields[field].ty else {
            unreachable!("an owned list is a list")
        };
        let Ty::EntityRef(name) = element.as_ref() else {
            unreachable!("an owned list holds entities")
        };
        let entities: &'a [EntityDecl] = self.entities;
        let entity = entities
            .iter()
            .find(|e| &e.name == name)
            .expect("a declared entity");
        (field, entity)
    }

    /// `ok` is false: the action fails.
    fn fails(&self) -> FnStmt {
        FnStmt::Let {
            slot: self.ok,
            value: Expr::Bool(false),
        }
    }

    /// A value given to a field of an entity, with the parameters
    /// `shift` places further on; `None` for one the steps do not follow.
    /// Inside `for each` (`shift` 2, the entity being parameter 0), a value
    /// worked out for the entity is its expression (SPEC.md §7.12.13).
    fn value(&self, value: &Val, shift: usize) -> Option<Expr> {
        match value {
            Val::Param(p) => Some(Expr::Param(shift + p)),
            Val::Let(slot) => Some(Expr::Let(*slot)),
            Val::Each(slot) if shift == 2 => self.each.get(slot).cloned(),
            Val::Some(p) => Some(Expr::Some(Box::new(Expr::Param(shift + p)))),
            Val::Appended(_) | Val::Removed(_) | Val::Each(_) => None,
        }
    }

    /// What a member of `for each` makes of the entity `item`, with the
    /// entity before the step as parameter 0 and the step's parameters
    /// after it (SPEC.md §7.45.9): a set field, a move into a state
    /// without fields where the entity is in a source (a filter), and
    /// `if`, whose condition on data (SPEC.md §7.56) is the loop's value
    /// for the entity. `None` for a member the steps do not follow.
    fn each_item(
        &self,
        list: usize,
        entity: &EntityDecl,
        body: &[Stmt],
        item: Expr,
    ) -> Option<Expr> {
        let mut item = item;
        let name = entity.name.clone();
        let state = |d: usize| Expr::EntityState {
            of: Box::new(Expr::Param(0)),
            entity: name.clone(),
            dim: d,
        };
        for stmt in body {
            item = match stmt {
                Stmt::Set { field, value } => Expr::EntityWith {
                    of: Box::new(item),
                    entity: entity.name.clone(),
                    fields: vec![(*field, self.value(value, 2)?)],
                },
                Stmt::Move {
                    dim,
                    sources,
                    target,
                    fill,
                } if fill.is_empty() => Expr::Choose {
                    cond: Box::new(test_expr(&TagExpr::Is(*dim, sources.clone()), &state)?),
                    then: Box::new(Expr::EntityMove {
                        of: Box::new(item.clone()),
                        entity: entity.name.clone(),
                        dim: *dim,
                        target: *target,
                    }),
                    otherwise: Box::new(item),
                },
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let tags = self.tags;
                    let data = |l: usize, slot: usize| match l == list {
                        true => self.each.get(&slot).cloned(),
                        false => None,
                    };
                    let cond = member_test(
                        cond,
                        &|d| Expr::Param(1 + tags + d),
                        Some(&state),
                        &data,
                        &|_| None,
                    )?;
                    Expr::Choose {
                        cond: Box::new(cond),
                        then: Box::new(self.each_item(list, entity, then, item.clone())?),
                        otherwise: Box::new(self.each_item(list, entity, otherwise, item)?),
                    }
                }
                _ => return None,
            };
        }
        Some(item)
    }

    /// A change of an owned list (SPEC.md §7.45.9), as `Entia.Run.execS`
    /// makes it: `append` and `for each` start from the list before the
    /// step; a change by identity finds the entity in the list before the
    /// step (or the action fails) and changes it in the list as it is so
    /// far. What the steps do not follow leaves the list unknown.
    fn owned_change(&mut self, stmt: &Stmt) -> Vec<FnStmt> {
        let list = match stmt {
            Stmt::Add { list, .. }
            | Stmt::Drop { list, .. }
            | Stmt::At { list, .. }
            | Stmt::ForEach { list, .. } => *list,
            _ => unreachable!("a change of an owned list"),
        };
        let (field, entity) = self.owned(list);
        let slot = self.field_slot(field);
        let find = |build: &Self, key: usize| Expr::ListFind {
            of: Box::new(build.before(field)),
            entity: entity.name.clone(),
            field: entity.key,
            key: Box::new(Expr::Param(1 + key)),
        };
        let found = |find: Expr| Expr::Order {
            op: OrderOp::Ge,
            dec: false,
            left: Box::new(find),
            right: Box::new(Expr::Int(0)),
        };
        let update = |position: Expr, item: Expr| FnStmt::Let {
            slot,
            value: Expr::ListUpdate {
                of: Box::new(Expr::Let(slot)),
                position: Box::new(position),
                item: Box::new(item),
            },
        };
        match stmt {
            Stmt::Add { param, .. } => vec![FnStmt::Let {
                slot,
                value: Expr::ListAppend {
                    element: Ty::EntityRef(entity.name.clone()),
                    of: Box::new(self.before(field)),
                    item: Box::new(Expr::Param(1 + param)),
                },
            }],
            Stmt::Drop { key, .. } => vec![FnStmt::If {
                cond: found(find(self, *key)),
                then: vec![FnStmt::Let {
                    slot,
                    value: Expr::ListRemoveAt {
                        of: Box::new(self.before(field)),
                        position: Box::new(find(self, *key)),
                    },
                }],
                otherwise: vec![self.fails()],
            }],
            Stmt::At { key, change, .. } => {
                let then = match change.as_ref() {
                    Stmt::Set { field: f, value } => match self.value(value, 2) {
                        Some(value) => vec![update(
                            find(self, *key),
                            Expr::EntityWith {
                                of: Box::new(Expr::Param(0)),
                                entity: entity.name.clone(),
                                fields: vec![(*f, value)],
                            },
                        )],
                        None => return vec![self.unknown_field(field)],
                    },
                    // The entity is in a source, or the action fails.
                    Stmt::Move {
                        dim,
                        sources,
                        target,
                        fill,
                    } if fill.is_empty() => {
                        let one = Expr::ListAt {
                            element: Ty::EntityRef(entity.name.clone()),
                            of: Box::new(self.before(field)),
                            position: Box::new(find(self, *key)),
                        };
                        let name = entity.name.clone();
                        let from = test_expr(&TagExpr::Is(*dim, sources.clone()), &|d| {
                            Expr::EntityState {
                                of: Box::new(one.clone()),
                                entity: name.clone(),
                                dim: d,
                            }
                        })
                        .expect("a test of one dimension");
                        vec![
                            FnStmt::Let {
                                slot: self.ok,
                                value: Expr::And(Box::new(Expr::Let(self.ok)), Box::new(from)),
                            },
                            update(
                                find(self, *key),
                                Expr::EntityMove {
                                    of: Box::new(Expr::Param(0)),
                                    entity: entity.name.clone(),
                                    dim: *dim,
                                    target: *target,
                                },
                            ),
                        ]
                    }
                    _ => return vec![self.unknown_field(field)],
                };
                vec![FnStmt::If {
                    cond: found(find(self, *key)),
                    then,
                    otherwise: vec![self.fails()],
                }]
            }
            Stmt::ForEach {
                list, body, values, ..
            } => {
                // Read where the loop gives them (SPEC.md §7.12.13).
                for v in values {
                    self.each.insert(v.slot, v.value.clone());
                }
                match self.each_item(*list, entity, body, Expr::Param(0)) {
                    Some(item) => vec![FnStmt::Let {
                        slot,
                        value: Expr::ListMap {
                            of: Box::new(self.before(field)),
                            item: Box::new(item),
                        },
                    }],
                    None => vec![self.unknown_field(field)],
                }
            }
            _ => unreachable!("a change of an owned list"),
        }
    }

    /// The let slots of a loop's values (SPEC.md §7.12.13): slot `k` is
    /// the value of its expression for every entity of the list before
    /// the step, in list order (`Entia.Verify.Ctx.eachLets`).
    fn each_lets(&self, stmt: &Stmt) -> Vec<FnStmt> {
        let Stmt::ForEach { list, values, .. } = stmt else {
            return Vec::new();
        };
        let field = self.aggregate.lists[*list];
        values
            .iter()
            .map(|v| FnStmt::Let {
                slot: v.slot,
                value: Expr::ListMap {
                    of: Box::new(self.before(field)),
                    item: Box::new(v.value.clone()),
                },
            })
            .collect()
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
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let tags = self.tags;
                    let read = quant_read(cond, self.params.len(), |test, quant| {
                        member_test(test, &|d| Expr::Param(tags + d), None, &|_, _| None, quant)
                    });
                    let cond = self.cond_of(read);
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
                        Val::Appended(_) | Val::Removed(_) | Val::Each(_) => None,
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
                // What a change of an owned list leaves (SPEC.md
                // §7.45.9); a step of an entity's invariants does not say.
                Stmt::Add { list, .. }
                | Stmt::Drop { list, .. }
                | Stmt::At { list, .. }
                | Stmt::ForEach { list, .. } => {
                    // The values of a loop, for every entity of the list
                    // before the step (SPEC.md §7.12.13).
                    out.extend(self.each_lets(stmt));
                    if self.entities.is_empty() {
                        let field = self.aggregate.lists[*list];
                        out.push(self.unknown_field(field));
                    } else {
                        out.extend(self.owned_change(stmt));
                    }
                }
            }
        }
        out
    }
}

/// The let types of an action's data, where the slot of a loop's value
/// holds it for every entity of the list (SPEC.md §7.12.13).
fn each_types(body: &[Stmt], mut lets: Vec<Ty>) -> Vec<Ty> {
    fn walk(body: &[Stmt], lets: &mut [Ty]) {
        for stmt in body {
            match stmt {
                Stmt::ForEach { values, .. } => {
                    for v in values {
                        let ty = lets[v.slot].clone();
                        lets[v.slot] = Ty::List(Box::new(ty));
                    }
                }
                Stmt::If {
                    then, otherwise, ..
                } => {
                    walk(then, lets);
                    walk(otherwise, lets);
                }
                _ => {}
            }
        }
    }
    walk(body, &mut lets);
    lets
}

fn action_step(
    aggregate: &Aggregate,
    field_types: &[Ty],
    entities: &[EntityDecl],
    action: &Action,
    declared: &HashMap<&str, Declared>,
) -> ProofStep {
    let (path, site, own_types) = place(declared, &action.name);
    let own = 1 + action.params.len();
    // The aggregate before the step, the action's parameters, and with
    // data its tests of states and the fields of states it reads (SPEC.md
    // §7.12.11).
    let (mut params, mut refined, lets) = match &action.data {
        Some(data) => {
            // The entities of loops are the data's own (SPEC.md §7.12.13).
            let n = data
                .params
                .iter()
                .position(|p| p.name.starts_with(EACH))
                .unwrap_or(data.params.len());
            (
                data.params[..n].to_vec(),
                data.refined.params[..n].to_vec(),
                each_types(&action.body, data.let_types.clone()),
            )
        }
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
        entities,
        each: HashMap::new(),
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
    // Each part on data is the rule's value (SPEC.md §7.7.1).
    for rule in &action.guards {
        requires.extend(test_values(&rule.cond, &before_tag, &|k| {
            action.rules.get(k).cloned()
        }));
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

/// What the steps of the invariants of entities read of an entity: its
/// fields with their refinements, its dimensions, and its owned lists as
/// the field that holds each and the entity of it.
pub struct EntityShape<'a> {
    pub decl: &'a crate::core::EntityDecl,
    pub field_types: Vec<Ty>,
    pub lists: Vec<(usize, usize)>,
}

/// The step of a constructor of an entity (SPEC.md §7.45.3): for all
/// arguments, the invariants hold for the entity made, every field a
/// parameter and every dimension in the start state named.
pub fn entity_create_step(
    rules: &[crate::run::DataInvariant],
    create: &Create,
    declared: &Declared,
) -> ProofStep {
    let fields: Vec<Expr> = create
        .fields
        .iter()
        .map(|v| match v {
            Val::Param(p) => Expr::Param(*p),
            Val::Some(p) => Expr::Some(Box::new(Expr::Param(*p))),
            Val::Let(k) => Expr::Let(*k),
            other => unreachable!("a constructor of an entity gives {other:?}"),
        })
        .collect();
    let tag = |d: usize| Expr::Int(create.start[d].state as i64);
    // As an aggregate's (SPEC.md §7.44.3): the rules hold, the values
    // come first in the let slots, then `ok` (§7.54).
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
    // A return of a constructor with `if` is made only where the way to
    // it holds (SPEC.md §7.57).
    body.push(FnStmt::Let {
        slot: ok,
        value: create.way(),
    });
    ProofStep {
        action: create.name.clone(),
        create: true,
        params: create.params.clone(),
        // Its rules hold: they are read before it makes the entity, or
        // proved at the call (SPEC.md §7.45.4).
        requires: create.rules.clone(),
        holds: Vec::new(),
        let_types,
        body,
        ok,
        goals: rules_at(rules, &fields, &tag),
        refined: declared.params.clone(),
        shown: create.params.iter().map(|p| p.name.clone()).collect(),
        states: Vec::new(),
        path: declared.path.clone(),
        site: declared.site,
    }
}

/// Every rule on these fields, its tests read with `tag`.
fn rules_at(
    rules: &[crate::run::DataInvariant],
    fields: &[Expr],
    tag: &dyn Fn(usize) -> Expr,
) -> Vec<RuleAt> {
    rules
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
                        .map(|t| test_expr(t, tag).expect("a test of the entity's own states")),
                )
                .collect(),
        })
        .collect()
}

/// A test of states inside the members that change the entity of a step:
/// `Is` reads the aggregate's states with `tag`, `Line` the entity of
/// the `for each` it is in when that is the entity of the step (`line`),
/// a condition on data the value `data` gives for its let slot, read as
/// `value = true` (`Entia.Verify.memberTest`), and anything else is not
/// read (`None`).
fn member_test(
    test: &TagExpr,
    tag: &dyn Fn(usize) -> Expr,
    line: Option<&dyn Fn(usize) -> Expr>,
    data: &dyn Fn(usize, usize) -> Option<Expr>,
    quant: &dyn Fn(&TagExpr) -> Option<Expr>,
) -> Option<Expr> {
    let go = |e: &TagExpr| member_test(e, tag, line, data, quant);
    Some(match test {
        TagExpr::Is(..) | TagExpr::Lit(_) => test_expr(test, tag)?,
        // The part on data of a condition outside any loop: its let slot
        // (Lean `memberTest`).
        TagExpr::Value(_) => test_values(test, tag, &let_value)?,
        TagExpr::Line(d, states) => {
            let line = line?;
            test_expr(&TagExpr::Is(*d, states.clone()), line)?
        }
        TagExpr::Data(l, slot) => Expr::Equal {
            ty: Ty::Bool,
            left: Box::new(data(*l, *slot)?),
            right: Box::new(Expr::Bool(true)),
        },
        // A test over an owned list: the `Bool` the step gives it.
        TagExpr::All(..) | TagExpr::Any(..) | TagExpr::Each(..) => Expr::Equal {
            ty: Ty::Bool,
            left: Box::new(quant(test)?),
            right: Box::new(Expr::Bool(true)),
        },
        TagExpr::Not(e) => Expr::Not(Box::new(go(e)?)),
        TagExpr::And(a, b) => Expr::And(Box::new(go(a)?), Box::new(go(b)?)),
        TagExpr::Or(a, b) => Expr::Or(Box::new(go(a)?), Box::new(go(b)?)),
        // The loop entity's own lists are not followed here.
        TagExpr::Sub(..) => return None,
    })
}

/// The tests over owned lists of a condition (`All`, `Any`, `Each`), in
/// order (Lean `LExpr.quants`).
fn quants(test: &TagExpr, out: &mut Vec<TagExpr>) {
    match test {
        TagExpr::All(..) | TagExpr::Any(..) | TagExpr::Each(..) => out.push(test.clone()),
        TagExpr::Not(e) => quants(e, out),
        TagExpr::And(a, b) | TagExpr::Or(a, b) => {
            quants(a, out);
            quants(b, out);
        }
        _ => {}
    }
}

/// A condition of a step outside the loops it maps (Lean `Ctx.cond`,
/// `ECtx.cond`), as `read` says it with each test over an owned list the
/// unknown `Bool` from parameter `base` on (the first of equal tests
/// stands for all), and how many of those it takes.
fn quant_read(
    test: &TagExpr,
    base: usize,
    read: impl Fn(&TagExpr, &dyn Fn(&TagExpr) -> Option<Expr>) -> Option<Expr>,
) -> (Option<Expr>, usize) {
    let mut qs = Vec::new();
    quants(test, &mut qs);
    let quant = |q: &TagExpr| {
        qs.iter()
            .position(|x| x == q)
            .map(|i| Expr::Param(base + i))
    };
    (read(test, &quant), qs.len())
}

/// How a change reaches the entity of a step: by its identity (a move
/// needs the entity in a source) or in a `for each` (a move is a filter).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    Key,
    Each,
}

/// What a step for the entities of one owned list is made of while the
/// action's body is read.
struct EntityBuild<'a> {
    build: Build<'a>,
    entities: &'a [EntityShape<'a>],
    /// The owned lists from the aggregate to the entity of the step.
    path: &'a [usize],
    /// The entity of the step, by its index.
    entity: usize,
    /// The first parameter that is the state of one of the dimensions of
    /// the entity of the step.
    tags: usize,
    /// Whether a member changes the entity.
    changed: bool,
    /// The first parameter that is a field of the entity before the step.
    fields: usize,
    /// The parameter that is the entity before the step as a whole.
    whole: usize,
    /// The values of the loop the members are in, by let slot.
    vals: HashMap<usize, Expr>,
    /// The aggregate's owned lists: the field and the entity of each.
    top: Vec<(usize, usize)>,
    /// The owned list of the aggregate the loop of `vals` walks.
    outer: Option<usize>,
    /// The loop the members are in: an owned list of the aggregate, or the
    /// number of a loop nested in a loop over one.
    each_list: Option<usize>,
}

impl EntityBuild<'_> {
    fn shape(&self) -> &EntityShape<'_> {
        &self.entities[self.entity]
    }

    fn field_slot(&self, field: usize) -> usize {
        self.build.ok + 1 + field
    }

    fn tag_slot(&self, dim: usize) -> usize {
        self.build.ok + 1 + self.shape().decl.fields.len() + dim
    }

    /// The value `item` of a loop nested `d` deep, 0 for a value of the
    /// loop's own entities (parameter 0 the entity, parameters 1 to `d`
    /// the entities of the loops around it, the step's parameters after
    /// them) read on the entity of the step before the step: the entity
    /// `whole` with every field the field's parameter, where it reads none
    /// of the loops' entities around it: parameters 1 to `d` are stand-ins
    /// never read (`Entia.Verify.ECtx.eachValue`, `ECtx.eachNested`).
    fn on_entity(&self, element: Ty, item: &Expr, d: usize) -> Expr {
        let shape = self.shape();
        let name = shape.decl.name.clone();
        let entity = Expr::EntityWith {
            of: Box::new(Expr::Param(d + self.whole)),
            entity: name.clone(),
            fields: (0..shape.decl.fields.len())
                .map(|k| (k, Expr::Param(d + self.fields + k)))
                .collect(),
        };
        let mut out = Expr::ListAt {
            element: element.clone(),
            of: Box::new(Expr::ListMap {
                of: Box::new(Expr::List {
                    element: Ty::EntityRef(name),
                    items: vec![entity],
                }),
                item: Box::new(item.clone()),
            }),
            position: Box::new(Expr::Int(0)),
        };
        for _ in 0..d {
            out = Expr::ListAt {
                element: element.clone(),
                of: Box::new(Expr::ListMap {
                    of: Box::new(Expr::List {
                        element: Ty::Int,
                        items: vec![Expr::Int(0)],
                    }),
                    item: Box::new(out),
                }),
                position: Box::new(Expr::Int(0)),
            };
        }
        out
    }

    /// What the step reads for value `slot` of loop `l` at any depth (0 for
    /// a loop over an owned list of the aggregate) when the step's
    /// entities are its: the value
    /// worked out for the entity, when it reads only the entity and the
    /// action's parameters, none of the loops' entities around it (SPEC.md
    /// §7.12.13, `Entia.Verify.ECtx.loopExpr`).
    fn loop_value(&self, l: usize, slot: usize, element: Ty) -> Option<Expr> {
        let (&o, rest) = self.path.split_first()?;
        if self.outer != Some(o) {
            return None;
        }
        let top: Vec<usize> = self.top.iter().map(|(_, e)| *e).collect();
        let children = |e: usize| self.entities[e].lists.iter().map(|(_, c)| *c).collect();
        if l != crate::core::loop_number(&top, &children, self.path) {
            return None;
        }
        // One map per loop around the step's, each over the list the next
        // loop walks.
        let mut value = self.vals.get(&slot)?;
        let mut around = self.top[o].1;
        for &i in rest {
            let Expr::ListMap { of, item } = value else {
                return None;
            };
            let Expr::EntityField { of, field, .. } = of.as_ref() else {
                return None;
            };
            let &(list, entity) = self.entities[around].lists.get(i)?;
            if !matches!(of.as_ref(), Expr::Param(0)) || *field != list {
                return None;
            }
            around = entity;
            value = item;
        }
        let d = rest.len();
        let reads_around = std::cell::Cell::new(false);
        value.map_params(&|k| {
            if (1..=d).contains(&k) {
                reads_around.set(true);
            }
            k
        });
        match reads_around.get() {
            false => Some(self.on_entity(element, value, d)),
            true => None,
        }
    }

    fn unknown_field(&mut self, field: usize) -> FnStmt {
        let ty = self.shape().decl.fields[field].ty.clone();
        let refined = self.shape().field_types[field].clone();
        self.changed = true;
        FnStmt::Let {
            slot: self.field_slot(field),
            value: self.build.unknown(&ty, &refined),
        }
    }

    /// A condition the members read: an expression of the step, or a
    /// parameter about which nothing is known. A condition on data of the
    /// entity of the step, in a loop over a list of the aggregate, is the
    /// loop's value for it (SPEC.md §7.56, `Entia.Verify.ECtx.cond`).
    fn cond(&mut self, test: &TagExpr, line: bool) -> Expr {
        let aggregate = self.build.tags;
        let entity = self.tags;
        let data = |l: usize, slot: usize| match line {
            true => self.loop_value(l, slot, Ty::Bool),
            false => None,
        };
        let base = self.build.params.len();
        let read = quant_read(test, base, |test, quant| match line {
            true => member_test(
                test,
                &|d| Expr::Param(aggregate + d),
                Some(&|d| Expr::Param(entity + d)),
                &data,
                quant,
            ),
            false => member_test(test, &|d| Expr::Param(aggregate + d), None, &data, quant),
        });
        self.build.cond_of(read)
    }

    /// The members of the aggregate's body, or of a `for each` over
    /// (`depth` lists along the path, the entity there being the step's
    /// when `depth` is the path's length).
    fn block(&mut self, body: &[Stmt], depth: usize, reach: Reach) -> Vec<FnStmt> {
        let mut out = Vec::new();
        for stmt in body {
            out.extend(self.member(stmt, depth, reach));
        }
        out
    }

    fn member(&mut self, stmt: &Stmt, depth: usize, reach: Reach) -> Vec<FnStmt> {
        // The values of a loop of the aggregate, as in its own step
        // (SPEC.md §7.12.13).
        let mut out = if depth == 0 {
            self.build.each_lets(stmt)
        } else {
            Vec::new()
        };
        out.extend(self.member_change(stmt, depth, reach));
        out
    }

    fn member_change(&mut self, stmt: &Stmt, depth: usize, reach: Reach) -> Vec<FnStmt> {
        let here = depth == self.path.len();
        match stmt {
            Stmt::Let { slot, value } => vec![FnStmt::Let {
                slot: *slot,
                value: value.clone(),
            }],
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                // Inside a `for each` over the step's entities, `Line`
                // reads that entity's states.
                let cond = self.cond(cond, here && depth > 0 && reach == Reach::Each);
                vec![FnStmt::If {
                    cond,
                    then: self.block(then, depth, reach),
                    otherwise: self.block(otherwise, depth, reach),
                }]
            }
            // Below the entity of the step: a change of one of its own
            // owned lists leaves that field unknown (SPEC.md §7.45.5).
            Stmt::Add { list, .. }
            | Stmt::Drop { list, .. }
            | Stmt::At { list, .. }
            | Stmt::ForEach { list, .. }
                if here && depth > 0 =>
            {
                let field = self.shape().lists[*list].0;
                vec![self.unknown_field(field)]
            }
            Stmt::At { list, change, .. } if !here && *list == self.path[depth] => {
                self.member(change, depth + 1, Reach::Key)
            }
            Stmt::ForEach {
                list,
                body,
                values,
                number,
            } if !here && *list == self.path[depth] => {
                // The values a loop of the aggregate works out, each read
                // on the entity before the step (SPEC.md §7.12.13).
                if depth > 0 {
                    let around = self.each_list.replace(*number);
                    let out = self.block(body, depth + 1, Reach::Each);
                    self.each_list = around;
                    return out;
                }
                self.vals = values.iter().map(|v| (v.slot, v.value.clone())).collect();
                self.outer = Some(*list);
                self.each_list = Some(*number);
                let out = self.block(body, depth + 1, Reach::Each);
                self.vals.clear();
                self.outer = None;
                self.each_list = None;
                out
            }
            Stmt::Move {
                dim,
                sources,
                target,
                ..
            } if here && depth > 0 => {
                self.changed = true;
                let entity = self.tags;
                let from = test_expr(&TagExpr::Is(*dim, sources.clone()), &|d| {
                    Expr::Param(entity + d)
                })
                .expect("a test of one dimension");
                let to = FnStmt::Let {
                    slot: self.tag_slot(*dim),
                    value: Expr::Int(*target as i64),
                };
                match reach {
                    // The entity is in one of the sources, or the action
                    // fails (SPEC.md §7.14.3).
                    Reach::Key => {
                        let ok = self.build.ok;
                        vec![
                            FnStmt::Let {
                                slot: ok,
                                value: Expr::And(Box::new(Expr::Let(ok)), Box::new(from)),
                            },
                            to,
                        ]
                    }
                    // A filter: an entity in none of the sources is left
                    // as it is (SPEC.md §7.14.4).
                    Reach::Each => vec![FnStmt::If {
                        cond: from,
                        then: vec![to],
                        otherwise: Vec::new(),
                    }],
                }
            }
            Stmt::Set { field, value } if here && depth > 0 => {
                // A value worked out for each entity of a loop is its
                // expression on the entity before the step (SPEC.md
                // §7.12.13).
                let value = match value {
                    Val::Param(p) => Some(Expr::Param(1 + p)),
                    Val::Let(slot) => Some(Expr::Let(*slot)),
                    Val::Some(p) => Some(Expr::Some(Box::new(Expr::Param(1 + p)))),
                    // Of a loop at any depth (0 for a loop over an owned
                    // list of the aggregate), reading only its own entity
                    // (`ECtx.loopExpr`).
                    Val::Each(slot) => {
                        let ty = self.shape().decl.fields[*field].ty.clone();
                        self.each_list.and_then(|l| self.loop_value(l, *slot, ty))
                    }
                    Val::Appended(_) | Val::Removed(_) => None,
                };
                match value {
                    Some(value) => {
                        self.changed = true;
                        vec![FnStmt::Let {
                            slot: self.field_slot(*field),
                            value,
                        }]
                    }
                    None => vec![self.unknown_field(*field)],
                }
            }
            // Changes of the aggregate itself, of other lists, and of the
            // entities along the path: the entity of the step keeps its
            // values.
            _ => Vec::new(),
        }
    }
}

/// The owned lists of an aggregate at any depth whose entities have
/// invariants that read data, in order: a list, then the lists of its
/// entity (SPEC.md §7.45.3). Each as its path and its entity.
pub fn entity_paths(
    top: &[(usize, usize)],
    entities: &[EntityShape<'_>],
    has_rules: &dyn Fn(usize) -> bool,
) -> Vec<(Vec<usize>, usize)> {
    fn walk(
        prefix: &[usize],
        lists: &[(usize, usize)],
        entities: &[EntityShape<'_>],
        has_rules: &dyn Fn(usize) -> bool,
        out: &mut Vec<(Vec<usize>, usize)>,
    ) {
        for (l, (_, entity)) in lists.iter().enumerate() {
            let mut path = prefix.to_vec();
            path.push(l);
            if has_rules(*entity) {
                out.push((path.clone(), *entity));
            }
            walk(&path, &entities[*entity].lists, entities, has_rules, out);
        }
    }
    let mut out = Vec::new();
    walk(&[], top, entities, has_rules, &mut out);
    out
}

/// The steps of the change actions of an aggregate for the invariants of
/// entities that read data (SPEC.md §7.45.3): per change action and per
/// owned list in `paths`, one when the action changes an entity there.
pub fn entity_steps<'r>(
    aggregate: &Aggregate,
    field_types: &[Ty],
    entities: &[EntityShape<'_>],
    rules: &dyn Fn(usize) -> &'r [crate::run::DataInvariant],
    paths: &[(Vec<usize>, usize)],
    declared: &HashMap<&str, Declared>,
) -> Vec<crate::run::EntityStep> {
    let mut out = Vec::new();
    for action in aggregate.actions.iter().filter(|a| !a.delete) {
        for (path, entity) in paths {
            let step = entity_action_step(
                aggregate,
                field_types,
                entities,
                rules(*entity),
                action,
                path,
                *entity,
                declared,
            );
            if let Some(step) = step {
                out.push(crate::run::EntityStep {
                    entity: *entity,
                    path: path.clone(),
                    step,
                });
            }
        }
    }
    out
}

/// The step of a change action for one entity of the owned list at
/// `path`: the entity before the step keeps the invariants; after the
/// action (when it does not fail) it keeps them. `None` when the action
/// changes no entity there.
#[allow(clippy::too_many_arguments)]
fn entity_action_step(
    aggregate: &Aggregate,
    field_types: &[Ty],
    entities: &[EntityShape<'_>],
    rules: &[crate::run::DataInvariant],
    action: &Action,
    path: &[usize],
    entity: usize,
    declared: &HashMap<&str, Declared>,
) -> Option<ProofStep> {
    let (step_path, site, own_types) = place(declared, &action.name);
    let own = 1 + action.params.len();
    let (mut params, mut refined, lets) = match &action.data {
        Some(data) => {
            // The entities of loops are the data's own (SPEC.md §7.12.13).
            let n = data
                .params
                .iter()
                .position(|p| p.name.starts_with(EACH))
                .unwrap_or(data.params.len());
            (
                data.params[..n].to_vec(),
                data.refined.params[..n].to_vec(),
                each_types(&action.body, data.let_types.clone()),
            )
        }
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
    let mut states = Vec::new();
    // The aggregate's states, then the entity's fields and states.
    let tags = params.len();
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
    // The entity is shown by the names of the lists to it.
    let mut lists = Vec::new();
    let top = top_lists(aggregate, entities);
    let mut owner: &[(usize, usize)] = &top;
    let mut owner_fields: &[Field] = &aggregate.fields;
    for &l in path {
        let (field, e) = owner[l];
        lists.push(owner_fields[field].name.clone());
        owner = &entities[e].lists;
        owner_fields = &entities[e].decl.fields;
    }
    let shape = &entities[entity];
    let name = lists.join(".");
    let fields = params.len();
    for (field, ty) in shape.decl.fields.iter().zip(&shape.field_types) {
        params.push(Field {
            name: format!("#{name}.{}", field.name),
            ty: field.ty.clone(),
        });
        refined.push(ty.clone());
        // Its owned lists are entities of their own: not shown.
        shown.push(match &field.ty {
            Ty::List(element) if matches!(element.as_ref(), Ty::EntityRef(_)) => String::new(),
            _ => format!("{name}.{}", field.name),
        });
    }
    let entity_tags = params.len();
    for (d, dim) in shape.decl.dims.iter().enumerate() {
        states.push((
            entity_tags + d,
            dim.states.iter().map(|s| s.name.clone()).collect(),
        ));
        params.push(Field {
            name: format!("#{name}.{}", dim.name),
            ty: Ty::Int,
        });
        refined.push(Ty::Int);
        shown.push(format!("{name}.{}", dim.name));
    }
    // The entity before the step as a whole, its states those of the
    // parameters above (SPEC.md §7.12.13): what a loop's value reads.
    let whole = params.len();
    params.push(Field {
        name: format!("#{name} before"),
        ty: Ty::EntityRef(shape.decl.name.clone()),
    });
    refined.push(Ty::EntityRef(shape.decl.name.clone()));
    shown.push(String::new());
    let ok = lets.len();
    let mut build = EntityBuild {
        build: Build {
            aggregate,
            field_types,
            params,
            refined,
            shown,
            tags,
            ok,
            entities: &[],
            each: HashMap::new(),
        },
        entities,
        path,
        entity,
        tags: entity_tags,
        changed: false,
        fields,
        whole,
        vals: HashMap::new(),
        top,
        outer: None,
        each_list: None,
    };
    let before_tag = |d: usize| Expr::Param(tags + d);
    let entity_tag = |d: usize| Expr::Param(entity_tags + d);
    let range = |tag: Expr, count: usize| {
        let order = |op, right: i64| Expr::Order {
            op,
            dec: false,
            left: Box::new(tag.clone()),
            right: Box::new(Expr::Int(right)),
        };
        Expr::And(
            Box::new(order(OrderOp::Ge, 0)),
            Box::new(order(OrderOp::Lt, count as i64)),
        )
    };
    let mut requires = Vec::new();
    for (d, dim) in aggregate.dims.iter().enumerate() {
        requires.push(range(before_tag(d), dim.states.len()));
    }
    for (d, dim) in shape.decl.dims.iter().enumerate() {
        requires.push(range(entity_tag(d), dim.states.len()));
    }
    for d in 0..shape.decl.dims.len() {
        requires.push(Expr::Equal {
            ty: Ty::Int,
            left: Box::new(Expr::EntityState {
                of: Box::new(Expr::Param(whole)),
                entity: shape.decl.name.clone(),
                dim: d,
            }),
            right: Box::new(entity_tag(d)),
        });
    }
    for (k, test) in action.tests.iter().enumerate() {
        if let Some(test) = test_expr(test, &before_tag) {
            requires.push(Expr::Equal {
                ty: Ty::Bool,
                left: Box::new(Expr::Param(own + k)),
                right: Box::new(test),
            });
        }
    }
    // Each part on data is the rule's value (SPEC.md §7.7.1).
    for rule in &action.guards {
        requires.extend(test_values(&rule.cond, &before_tag, &|k| {
            action.rules.get(k).cloned()
        }));
    }
    for invariant in &aggregate.invariants {
        requires.extend(test_expr(&invariant.expr, &before_tag));
    }
    let field_count = shape.decl.fields.len();
    let before: Vec<Expr> = (0..field_count).map(|k| Expr::Param(fields + k)).collect();
    let holds = rules_at(rules, &before, &entity_tag);
    let mut body = vec![FnStmt::Let {
        slot: ok,
        value: Expr::Bool(true),
    }];
    for k in 0..field_count {
        body.push(FnStmt::Let {
            slot: build.field_slot(k),
            value: Expr::Param(fields + k),
        });
    }
    for d in 0..shape.decl.dims.len() {
        body.push(FnStmt::Let {
            slot: build.tag_slot(d),
            value: entity_tag(d),
        });
    }
    body.extend(build.block(&action.body, 0, Reach::Key));
    if !build.changed {
        return None;
    }
    let after: Vec<Expr> = (0..field_count)
        .map(|k| Expr::Let(build.field_slot(k)))
        .collect();
    let after_tag = |d: usize| Expr::Let(ok + 1 + field_count + d);
    let goals = rules_at(rules, &after, &after_tag);
    let mut let_types = lets;
    let_types.push(Ty::Bool);
    let_types.extend(shape.decl.fields.iter().map(|f| f.ty.clone()));
    let_types.extend(shape.decl.dims.iter().map(|_| Ty::Int));
    Some(ProofStep {
        action: action.name.clone(),
        create: false,
        params: build.build.params,
        requires,
        holds,
        let_types,
        body,
        ok,
        goals,
        refined: build.build.refined,
        shown: build.build.shown,
        states,
        path: step_path,
        site,
    })
}

/// The owned lists of an aggregate: the field that holds each, and its
/// entity by its index.
pub fn top_lists(aggregate: &Aggregate, entities: &[EntityShape<'_>]) -> Vec<(usize, usize)> {
    aggregate
        .lists
        .iter()
        .map(|&f| {
            let Ty::List(element) = &aggregate.fields[f].ty else {
                unreachable!("an owned list")
            };
            let Ty::EntityRef(name) = element.as_ref() else {
                unreachable!("an owned list")
            };
            let e = entities
                .iter()
                .position(|e| &e.decl.name == name)
                .expect("a declared entity");
            (f, e)
        })
        .collect()
}
