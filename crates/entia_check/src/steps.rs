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
        entity_holds: Vec::new(),
        entity_goals: Vec::new(),
        refined,
        shown,
        states: Vec::new(),
        path,
        site,
    }
}

/// The position, inside `base` maps, of the entity of `list` whose identity
/// is the action's parameter `key`; -1 when there is none
/// (`Entia.Verify.byPos`).
fn by_position(entity: &EntityDecl, list: Expr, key: usize, base: usize) -> Expr {
    Expr::ListFind {
        of: Box::new(list),
        element: Ty::EntityRef(entity.name.clone()),
        field: Some(entity.key),
        key: Box::new(Expr::Param(base + 1 + key)),
    }
}

/// `position` is one of an item (`Entia.Verify.byFound`).
fn found(position: Expr) -> Expr {
    Expr::Order {
        op: OrderOp::Ge,
        dec: false,
        left: Box::new(position),
        right: Box::new(Expr::Int(0)),
    }
}

/// `list` without its first item that is `item`; `otherwise` when no item is
/// (`Entia.Verify.removed`).
fn removed(list: Expr, element: Ty, item: Expr, otherwise: Expr) -> Expr {
    let position = Expr::ListFind {
        of: Box::new(list.clone()),
        element,
        field: None,
        key: Box::new(item),
    };
    Expr::Choose {
        cond: Box::new(found(position.clone())),
        then: Box::new(Expr::ListRemoveAt {
            of: Box::new(list),
            position: Box::new(position),
        }),
        otherwise: Box::new(otherwise),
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
    each: HashMap<usize, crate::run::EachValue>,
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

    /// A value given to a field of an entity inside `depth` maps over
    /// lists (0 outside any): there parameter `depth` is the aggregate
    /// before the step, the action's parameters follow it, and parameters
    /// 0 to `depth - 1` are the entities of the loops around, the innermost
    /// first; inside loops, `path` (see `each_at`). `None` for one the
    /// steps do not follow.
    fn value(&self, value: &Val, depth: usize, path: Option<&[usize]>) -> Option<Expr> {
        match value {
            Val::Param(p) => Some(Expr::Param(depth + 1 + p)),
            Val::Let(slot) => Some(Expr::Let(*slot)),
            Val::Each(slot) => path.and_then(|path| self.each_at(*slot, path)),
            Val::Some(p) => Some(Expr::Some(Box::new(Expr::Param(depth + 1 + p)))),
            Val::Appended(_) | Val::Removed(_) => unreachable!("a list edit, `set_value`"),
        }
    }

    /// The value in let slot `slot` that a loop works out for each of its
    /// entities (SPEC.md §7.12.13), for the entity of the innermost of the
    /// loops around, which walk the lists in the fields `path` from the
    /// outermost loop's entity in. Per entity of the outermost loop the
    /// value is a map over the list of each loop nested in it; inside the
    /// maps, the entities of the loops are parameters 0 (the innermost) to
    /// `path.len()`, each as it is before the step, as they are here.
    /// `None` when the value is not one of these loops'.
    fn each_at(&self, slot: usize, path: &[usize]) -> Option<Expr> {
        let mut value = &self.each.get(&slot)?.value;
        for field in path {
            let Expr::ListMap { of, item } = value else {
                return None;
            };
            match of.as_ref() {
                Expr::EntityField { of, field: f, .. }
                    if f == field && matches!(of.as_ref(), Expr::Param(0)) => {}
                _ => return None,
            }
            value = item;
        }
        Some(value.clone())
    }

    /// The value a field is given inside `depth` maps (see `value`): a
    /// value, or the list of the field before the step, `before` (of type
    /// `ty`), with a parameter appended or removed (SPEC.md §7.14.3, as
    /// `Entia.Run.Val.eval` makes it). `None` for one the steps do not
    /// follow.
    fn set_value(
        &self,
        ty: &Ty,
        before: Expr,
        value: &Val,
        depth: usize,
        path: Option<&[usize]>,
    ) -> Option<Expr> {
        let element = || match ty {
            Ty::List(element) => (**element).clone(),
            other => unreachable!("a list edit of a field of type {other:?}"),
        };
        match value {
            Val::Appended(p) => Some(Expr::ListAppend {
                element: element(),
                of: Box::new(before),
                item: Box::new(Expr::Param(depth + 1 + p)),
            }),
            Val::Removed(p) => Some(removed(
                before.clone(),
                element(),
                Expr::Param(depth + 1 + p),
                before,
            )),
            other => self.value(other, depth, path),
        }
    }

    /// The entity `item` with its field `field` made `value`.
    fn with_field(entity: &EntityDecl, item: Expr, field: usize, value: Expr) -> Expr {
        Expr::EntityWith {
            of: Box::new(item),
            entity: entity.name.clone(),
            fields: vec![(field, value)],
        }
    }

    /// The owned lists of an entity: the field that holds each and its
    /// entity.
    fn lists_of(&self, entity: &EntityDecl) -> Vec<(usize, &'a EntityDecl)> {
        let entities: &'a [EntityDecl] = self.entities;
        entity
            .fields
            .iter()
            .enumerate()
            .filter_map(|(k, f)| match &f.ty {
                Ty::List(element) => match element.as_ref() {
                    Ty::EntityRef(name) => {
                        entities.iter().find(|e| &e.name == name).map(|e| (k, e))
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// What the members of a `for each` make of the entity `item` of the
    /// innermost of the loops around, which walk the lists in the fields
    /// `path` from the outermost loop's entity in (see `each_at`), inside
    /// as many maps over lists and one more (the entity before the step
    /// being parameter 0, see `value`; SPEC.md
    /// §7.45.9): a set field, a move where the entity is in a source (a
    /// filter), `append` to one of its own lists, a deletion or a change
    /// by identity in one of them, a `for each` over one of them (the list
    /// made anew the same way, at any depth), and `if`, whose condition on
    /// data (SPEC.md §7.56) is the loop's value for the entity. `None` for
    /// a member the steps do not follow.
    fn each_item(
        &self,
        entity: &EntityDecl,
        body: &[Stmt],
        item: Expr,
        path: &[usize],
    ) -> Option<Expr> {
        let depth = path.len() + 1;
        let mut item = item;
        let name = entity.name.clone();
        let state = |d: usize| Expr::EntityState {
            of: Box::new(Expr::Param(0)),
            entity: name.clone(),
            dim: d,
        };
        let field = |item: &Expr, field: usize| Expr::EntityField {
            of: Box::new(item.clone()),
            entity: entity.name.clone(),
            field,
        };
        let field_of = field;
        for stmt in body {
            item = match stmt {
                Stmt::Set { field, value } => Self::with_field(
                    entity,
                    item,
                    *field,
                    self.set_value(
                        &entity.fields[*field].ty,
                        field_of(&Expr::Param(0), *field),
                        value,
                        depth,
                        Some(path),
                    )?,
                ),
                // The fields of states are not read by invariants (SPEC.md
                // §7.44.5): what a move fills them with is not followed.
                Stmt::Move {
                    dim,
                    sources,
                    target,
                    ..
                } => Expr::Choose {
                    cond: Box::new(test_expr(&TagExpr::Is(*dim, sources.clone()), &state)?),
                    then: Box::new(Expr::EntityMove {
                        of: Box::new(item.clone()),
                        entity: entity.name.clone(),
                        dim: *dim,
                        target: *target,
                        fields: Vec::new(),
                    }),
                    otherwise: Box::new(item),
                },
                Stmt::Add { list, param } => {
                    let (f, inner) = *self.lists_of(entity).get(*list)?;
                    Expr::EntityWith {
                        of: Box::new(item.clone()),
                        entity: entity.name.clone(),
                        fields: vec![(
                            f,
                            Expr::ListAppend {
                                element: Ty::EntityRef(inner.name.clone()),
                                of: Box::new(field(&Expr::Param(0), f)),
                                item: Box::new(Expr::Param(depth + 1 + param)),
                            },
                        )],
                    }
                }
                // A deletion or a change by identity in one of its own
                // lists. Where what is named is not found, or a move's
                // entity is in none of its sources, the action fails, and
                // the entity is as good as any.
                Stmt::Drop { list, key, .. } => {
                    let (f, inner) = *self.lists_of(entity).get(*list)?;
                    let of = field(&Expr::Param(0), f);
                    let position = by_position(inner, of.clone(), *key, depth);
                    let without = Expr::ListRemoveAt {
                        of: Box::new(of),
                        position: Box::new(position.clone()),
                    };
                    Expr::Choose {
                        cond: Box::new(found(position)),
                        then: Box::new(Self::with_field(entity, item.clone(), f, without)),
                        otherwise: Box::new(item),
                    }
                }
                Stmt::At { list, key, change } => {
                    let (f, inner) = *self.lists_of(entity).get(*list)?;
                    let (all_found, from, position, changed) =
                        self.by_identity(inner, field(&Expr::Param(0), f), *key, change, depth, 1)?;
                    let updated = Expr::ListUpdate {
                        of: Box::new(field(&item, f)),
                        position: Box::new(position),
                        item: Box::new(changed),
                    };
                    Expr::Choose {
                        cond: Box::new(match from {
                            Some(from) => Expr::And(Box::new(all_found), Box::new(from)),
                            None => all_found,
                        }),
                        then: Box::new(Self::with_field(entity, item.clone(), f, updated)),
                        otherwise: Box::new(item),
                    }
                }
                Stmt::ForEach { list, body, .. } => {
                    let (f, inner) = *self.lists_of(entity).get(*list)?;
                    let inner_path = [path, &[f]].concat();
                    let each = self.each_item(inner, body, Expr::Param(0), &inner_path)?;
                    Expr::EntityWith {
                        of: Box::new(item.clone()),
                        entity: entity.name.clone(),
                        fields: vec![(
                            f,
                            Expr::ListMap {
                                of: Box::new(field(&Expr::Param(0), f)),
                                item: Box::new(each),
                            },
                        )],
                    }
                }
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let tags = self.tags;
                    let data = |_: usize, slot: usize| self.each_at(slot, path);
                    // A test over an owned list of the aggregate, or of
                    // the loop's entity, before the step: whether every
                    // entity (or one) is in one of the states.
                    let quant = |test: &TagExpr| {
                        let (all, of, child, dim, states) = match test {
                            TagExpr::All(l, d, states) | TagExpr::Any(l, d, states) => {
                                let (field, child) = self.owned(*l);
                                let of = Expr::AggregateField {
                                    of: Box::new(Expr::Param(depth)),
                                    aggregate: self.aggregate.name.clone(),
                                    field,
                                };
                                (matches!(test, TagExpr::All(..)), of, child, *d, states)
                            }
                            TagExpr::Sub(all, l, d, states) => {
                                let (field, child) = *self.lists_of(entity).get(*l)?;
                                (*all, field_of(&Expr::Param(0), field), child, *d, states)
                            }
                            _ => return None,
                        };
                        let name = child.name.clone();
                        let is =
                            test_expr(&TagExpr::Is(dim, states.clone()), &|d| Expr::EntityState {
                                of: Box::new(Expr::Param(0)),
                                entity: name.clone(),
                                dim: d,
                            })?;
                        let every = |is: Expr| Expr::ListAll {
                            element: Ty::EntityRef(name.clone()),
                            of: Box::new(of.clone()),
                            item: Box::new(is),
                        };
                        Some(match all {
                            true => every(is),
                            false => Expr::Not(Box::new(every(Expr::Not(Box::new(is))))),
                        })
                    };
                    let cond = member_test(
                        cond,
                        &|d| Expr::Param(depth + tags + d),
                        Some(&state),
                        &data,
                        &quant,
                    )?;
                    Expr::Choose {
                        cond: Box::new(cond),
                        then: Box::new(self.each_item(entity, then, item.clone(), path)?),
                        otherwise: Box::new(self.each_item(entity, otherwise, item, path)?),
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
            Stmt::Drop { key, .. } => {
                let position = by_position(entity, self.before(field), *key, 0);
                vec![FnStmt::If {
                    cond: found(position.clone()),
                    then: vec![FnStmt::Let {
                        slot,
                        value: Expr::ListRemoveAt {
                            of: Box::new(self.before(field)),
                            position: Box::new(position),
                        },
                    }],
                    otherwise: vec![self.fails()],
                }]
            }
            Stmt::At { key, change, .. } => {
                match self.by_identity(entity, self.before(field), *key, change, 0, 1) {
                    Some((all_found, from, position, item)) => {
                        let mut then = Vec::new();
                        if let Some(from) = from {
                            then.push(FnStmt::Let {
                                slot: self.ok,
                                value: Expr::And(Box::new(Expr::Let(self.ok)), Box::new(from)),
                            });
                        }
                        then.push(update(position, item));
                        vec![FnStmt::If {
                            cond: all_found,
                            then,
                            otherwise: vec![self.fails()],
                        }]
                    }
                    None => vec![self.unknown_field(field)],
                }
            }
            Stmt::ForEach { body, values, .. } => {
                // Read where the loop gives them (SPEC.md §7.12.13).
                for v in values {
                    self.each.insert(v.slot, v.clone());
                }
                match self.each_item(entity, body, Expr::Param(0), &[]) {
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

    /// A change of the entity of `list` (its entities `entity`'s) whose
    /// identity is the parameter `key`, at any depth (`lines[line].parcels
    /// [parcel].weight := w`, SPEC.md §7.45.9): the entity is found in the
    /// list before the step and changed where it is in the list as it is
    /// so far. Gives that every entity along the way is found, that a move
    /// finds its entity in a source (the action fails otherwise), the
    /// position of the entity in `list`, and the entity made of it inside
    /// `depth` more maps (parameter 0 the entity as it is so far; `list`,
    /// the tests and the position are read outside them, inside `base`
    /// maps, those of the `for each`es around). `None` for a change the
    /// steps do not follow.
    fn by_identity(
        &self,
        entity: &EntityDecl,
        list: Expr,
        key: usize,
        change: &Stmt,
        base: usize,
        depth: usize,
    ) -> Option<(Expr, Option<Expr>, Expr, Expr)> {
        let position = by_position(entity, list.clone(), key, base);
        let one = Expr::ListAt {
            element: Ty::EntityRef(entity.name.clone()),
            of: Box::new(list),
            position: Box::new(position.clone()),
        };
        let is_found = found(position.clone());
        let deeper = |e: &Expr| e.map_params(&|k| k + depth);
        let (is_found, from, item) = match change {
            Stmt::Set { field, value } => (
                is_found,
                None,
                Self::with_field(
                    entity,
                    Expr::Param(0),
                    *field,
                    self.set_value(
                        &entity.fields[*field].ty,
                        Expr::EntityField {
                            of: Box::new(deeper(&one)),
                            entity: entity.name.clone(),
                            field: *field,
                        },
                        value,
                        base + depth,
                        None,
                    )?,
                ),
            ),
            Stmt::Move {
                dim,
                sources,
                target,
                ..
            } => {
                let name = entity.name.clone();
                let from = test_expr(&TagExpr::Is(*dim, sources.clone()), &|d| {
                    Expr::EntityState {
                        of: Box::new(one.clone()),
                        entity: name.clone(),
                        dim: d,
                    }
                })
                .expect("a test of one dimension");
                (
                    is_found,
                    Some(from),
                    Expr::EntityMove {
                        of: Box::new(Expr::Param(0)),
                        entity: entity.name.clone(),
                        dim: *dim,
                        target: *target,
                        fields: Vec::new(),
                    },
                )
            }
            Stmt::Add { list, param } => {
                let (field, inner) = *self.lists_of(entity).get(*list)?;
                // The list before the step with the entity appended, as
                // `Entia.Run.execE` makes it.
                let of = Expr::EntityField {
                    of: Box::new(deeper(&one)),
                    entity: entity.name.clone(),
                    field,
                };
                (
                    is_found,
                    None,
                    Expr::EntityWith {
                        of: Box::new(Expr::Param(0)),
                        entity: entity.name.clone(),
                        fields: vec![(
                            field,
                            Expr::ListAppend {
                                element: Ty::EntityRef(inner.name.clone()),
                                of: Box::new(of),
                                item: Box::new(Expr::Param(base + depth + 1 + param)),
                            },
                        )],
                    },
                )
            }
            Stmt::Drop { list, key, .. } => {
                let (field, inner) = *self.lists_of(entity).get(*list)?;
                let of = |e: Expr| Expr::EntityField {
                    of: Box::new(e),
                    entity: entity.name.clone(),
                    field,
                };
                let at = by_position(inner, of(one.clone()), *key, base);
                (
                    Expr::And(Box::new(is_found), Box::new(found(at.clone()))),
                    None,
                    Expr::EntityWith {
                        of: Box::new(Expr::Param(0)),
                        entity: entity.name.clone(),
                        fields: vec![(
                            field,
                            Expr::ListRemoveAt {
                                of: Box::new(of(deeper(&one))),
                                position: Box::new(deeper(&at)),
                            },
                        )],
                    },
                )
            }
            Stmt::At { list, key, change } => {
                let (field, inner) = *self.lists_of(entity).get(*list)?;
                let of = |e: Expr| Expr::EntityField {
                    of: Box::new(e),
                    entity: entity.name.clone(),
                    field,
                };
                let (inner_found, from, position, item) =
                    self.by_identity(inner, of(one.clone()), *key, change, base, depth + 1)?;
                (
                    Expr::And(Box::new(is_found), Box::new(inner_found)),
                    from,
                    Expr::EntityWith {
                        of: Box::new(Expr::Param(0)),
                        entity: entity.name.clone(),
                        fields: vec![(
                            field,
                            Expr::ListUpdate {
                                of: Box::new(of(Expr::Param(0))),
                                position: Box::new(deeper(&position)),
                                item: Box::new(item),
                            },
                        )],
                    },
                )
            }
            _ => return None,
        };
        Some((is_found, from, position, item))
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
                    let ty = &self.aggregate.fields[*field].ty;
                    let value = self.set_value(ty, self.before(*field), value, 0, None);
                    out.push(match value {
                        Some(value) => FnStmt::Let {
                            slot: self.field_slot(*field),
                            value,
                        },
                        None => self.unknown_field(*field),
                    });
                }
                Stmt::Append { field, param } | Stmt::Remove { field, param } => {
                    let slot = self.field_slot(*field);
                    let Ty::List(element) = &self.aggregate.fields[*field].ty else {
                        unreachable!("a list edit of a field that is no list")
                    };
                    let element = (**element).clone();
                    let (before, item) = (self.before(*field), Expr::Param(1 + param));
                    let value = match stmt {
                        Stmt::Append { .. } => Expr::ListAppend {
                            element,
                            of: Box::new(before),
                            item: Box::new(item),
                        },
                        _ => removed(before, element, item, Expr::Let(slot)),
                    };
                    out.push(FnStmt::Let { slot, value });
                }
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
        entity_holds: Vec::new(),
        entity_goals: Vec::new(),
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
        entity_holds: Vec::new(),
        entity_goals: Vec::new(),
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
        // A test over one of the loop entity's own lists: as `quant` reads
        // it, where it does.
        TagExpr::Sub(..) => Expr::Equal {
            ty: Ty::Bool,
            left: Box::new(quant(test)?),
            right: Box::new(Expr::Bool(true)),
        },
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

/// The invariants of the entities of owned lists at any depth (SPEC.md
/// §7.45.3) in the step of a change action: per list of the aggregate the
/// step changes, and per entity with invariants that read data at any
/// depth below it, that every such entity keeps them before the step
/// (`entity_holds`) and after it (`entity_goals`). The whole aggregate
/// after the step is what its body makes, so one step proves them all.
pub fn entity_goals<'r>(
    aggregate: &Aggregate,
    entities: &[EntityShape<'_>],
    rules: &dyn Fn(usize) -> &'r [crate::run::DataInvariant],
    paths: &[(Vec<usize>, usize)],
    step: &mut ProofStep,
) {
    let top = top_lists(aggregate, entities);
    // The body after the lets that start every field and state as it is
    // before the step.
    let start = 1 + aggregate.fields.len() + aggregate.dims.len();
    for (path, entity) in paths {
        let field = top[path[0]].0;
        let slot = step.ok + 1 + field;
        if !assigns(&step.body[start..], slot) {
            continue;
        }
        for rule in 0..rules(*entity).len() {
            step.entity_holds.push(crate::run::EntityRuleAt {
                entity: *entity,
                rule,
                path: path.clone(),
                list: Expr::AggregateField {
                    of: Box::new(Expr::Param(0)),
                    aggregate: aggregate.name.clone(),
                    field,
                },
            });
            step.entity_goals.push(crate::run::EntityRuleAt {
                entity: *entity,
                rule,
                path: path.clone(),
                list: Expr::Let(slot),
            });
        }
    }
}

/// Whether the statements give let slot `slot` a value.
fn assigns(body: &[FnStmt], slot: usize) -> bool {
    body.iter().any(|s| match s {
        FnStmt::Let { slot: k, .. } => *k == slot,
        FnStmt::If {
            then, otherwise, ..
        } => assigns(then, slot) || assigns(otherwise, slot),
        _ => false,
    })
}

/// What an `EntityRuleAt` says, as one expression of the step: `ListAll`
/// over its list, and down its path over the list of every entity there,
/// of the invariant on the entity's fields and states. `entities` are the
/// program's, `rules` those of the entity of `at`, `top` the entity of
/// each owned list of the aggregate.
pub fn entity_rule_holds(
    entities: &[EntityDecl],
    rules: &[crate::run::DataInvariant],
    top: &[usize],
    at: &crate::run::EntityRuleAt,
) -> Expr {
    let lists = |e: usize| -> Vec<(usize, usize)> {
        entities[e]
            .fields
            .iter()
            .enumerate()
            .filter_map(|(k, f)| match &f.ty {
                Ty::List(inner) => match inner.as_ref() {
                    Ty::EntityRef(name) => entities
                        .iter()
                        .position(|x| &x.name == name)
                        .map(|c| (k, c)),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    };
    let rule = &rules[at.rule];
    fn every(
        entities: &[EntityDecl],
        lists: &dyn Fn(usize) -> Vec<(usize, usize)>,
        entity: usize,
        path: &[usize],
        list: Expr,
        holds: &dyn Fn(Expr) -> Expr,
    ) -> Expr {
        let item = match path.split_first() {
            None => holds(Expr::Param(0)),
            Some((l, rest)) => {
                let (field, inner) = lists(entity)[*l];
                every(
                    entities,
                    lists,
                    inner,
                    rest,
                    Expr::EntityField {
                        of: Box::new(Expr::Param(0)),
                        entity: entities[entity].name.clone(),
                        field,
                    },
                    holds,
                )
            }
        };
        Expr::ListAll {
            element: Ty::EntityRef(entities[entity].name.clone()),
            of: Box::new(list),
            item: Box::new(item),
        }
    }
    let decl = &entities[at.entity];
    let on = |of: Expr| {
        let name = decl.name.clone();
        let fields = decl.fields.len();
        let tag = |d: usize| Expr::EntityState {
            of: Box::new(of.clone()),
            entity: name.clone(),
            dim: d,
        };
        rule.expr.substitute(
            &|k| match k < fields {
                true => Expr::EntityField {
                    of: Box::new(of.clone()),
                    entity: name.clone(),
                    field: k,
                },
                false => test_expr(&rule.tests[k - fields], &tag)
                    .expect("a test of the entity's own states"),
            },
            &Expr::Let,
        )
    };
    every(
        entities,
        &lists,
        top[at.path[0]],
        &at.path[1..],
        at.list.clone(),
        &on,
    )
}
