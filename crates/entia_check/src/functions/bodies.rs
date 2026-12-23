//! Actions, constructors and deletions as function bodies (SPEC.md
//! §7.12.11): the aggregate is in a let slot, a line that changes a place
//! puts the changed aggregate there, and what may refuse is a `Check`. So
//! every line reads the aggregate as the lines above left it.

use super::{ArithOp, Checker, Cx, Expect, Expr, Place as Slot, RunFunction, Scope, Stmt, Typed};
use crate::core::{Field, Ty};
use crate::run::{Bodies, CheckedRule, OrderOp, OwnRule, Pasted, Refined};
use entia_diagnostics::Span;
use entia_syntax::ast::{
    Action, ActionKind, Change, ChangeOp, Decl, DeclKind, Expr as AstExpr, Name, NewState,
    PlaceStep, Statement, ValueExpr, ValueExprKind, rule_expr,
};
use std::collections::{HashMap, HashSet};

/// What the scope of a body knows of the aggregate or entity whose fields
/// and dimensions are read by their bare names (`Scope::fields`).
#[derive(Clone)]
pub(super) struct Acting {
    /// It, as it is now.
    pub(super) own: Expr,
    /// Per dimension, the states it can be in here; `None` when nothing
    /// says so (SPEC.md §7.12.12).
    standing: Vec<Option<Vec<usize>>>,
    /// The loops around this line whose entity is a place.
    loops: Vec<Round>,
    /// The entities looked up by an identity that still are where they
    /// were found.
    found: Vec<Found>,
}

#[derive(Clone)]
struct Round {
    /// The let slot of its entity, as it is now.
    slot: usize,
    path: Vec<Item>,
}

/// An entity of an owned list: field `field` of the `owner` around it, at
/// the position in let slot `position`.
#[derive(Clone, PartialEq, Eq)]
struct Item {
    owner: String,
    field: usize,
    entity: String,
    position: usize,
}

#[derive(Clone, PartialEq, Eq)]
struct Found {
    /// The entity that owns the list.
    path: Vec<Item>,
    field: usize,
    key: Slot,
    position: usize,
}

/// What a line changes: a field or dimension of the entity at `path`, or of
/// the aggregate itself (an empty path).
struct Target<'a> {
    path: Vec<Item>,
    owner: String,
    /// The field or dimension; `None` for the entity itself.
    name: Option<&'a Name>,
    /// The identity the entity was found by.
    key: Option<Expr>,
}

fn let_(slot: usize) -> Expr {
    Expr::Let(slot)
}

fn not(e: Expr) -> Expr {
    Expr::Not(Box::new(e))
}

fn equal(left: Expr, right: Expr) -> Expr {
    Expr::Equal {
        ty: Ty::Int,
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// Whether `of` is in state `state` of dimension `dim`.
fn is_state(of: &Expr, entity: &str, dim: usize, state: usize) -> Expr {
    equal(
        Expr::EntityState {
            of: Box::new(of.clone()),
            entity: entity.to_string(),
            dim,
        },
        Expr::Int(state as i64),
    )
}

pub(super) fn in_states(of: &Expr, entity: &str, dim: usize, states: &[usize]) -> Expr {
    states
        .iter()
        .map(|s| is_state(of, entity, dim, *s))
        .reduce(|a, b| Expr::Or(Box::new(a), Box::new(b)))
        .unwrap_or(Expr::Bool(false))
}

fn check(failure: &str, key: Option<Expr>, rules: Vec<CheckedRule>) -> Stmt {
    Stmt::Check {
        failure: failure.to_string(),
        fields: key.map(|k| ("key".to_string(), k)).into_iter().collect(),
        rules,
    }
}

fn plain(cond: Expr) -> CheckedRule {
    CheckedRule {
        cond,
        names: Vec::new(),
    }
}

fn text(name: &str, value: &str) -> (String, Expr) {
    (name.to_string(), Expr::Text(value.to_string()))
}

/// What a condition on states says of the dimensions of `decl` where it is
/// true, and where it is false.
type Said = Vec<(usize, Vec<usize>)>;

fn says(decl: &Decl, e: &AstExpr) -> (Said, Said) {
    match e {
        AstExpr::Is { dimension, states } => {
            let Some(d) = decl
                .dimensions
                .iter()
                .position(|d| d.name.text == dimension.text)
            else {
                return Default::default();
            };
            let all = &decl.dimensions[d].states;
            let (yes, no) = (0..all.len())
                .partition(|s| states.iter().any(|n| n.text == all[*s].name.text));
            (vec![(d, yes)], vec![(d, no)])
        }
        AstExpr::And(a, b) => {
            let mut yes = says(decl, a).0;
            yes.extend(says(decl, b).0);
            (yes, Vec::new())
        }
        AstExpr::Or(a, b) => {
            let mut no = says(decl, a).1;
            no.extend(says(decl, b).1);
            (Vec::new(), no)
        }
        AstExpr::Not(a) => {
            let (yes, no) = says(decl, a);
            (no, yes)
        }
        _ => Default::default(),
    }
}

impl Acting {
    pub(super) fn of(own: Expr, decl: &Decl) -> Acting {
        Acting {
            own,
            standing: vec![None; decl.dimensions.len()],
            loops: Vec::new(),
            found: Vec::new(),
        }
    }

    fn narrow(&mut self, said: Said) {
        for (d, states) in said {
            self.standing[d] = Some(match self.standing[d].take() {
                None => states,
                Some(old) => old.into_iter().filter(|s| states.contains(s)).collect(),
            });
        }
    }

    /// What holds after either of two ways here.
    fn meet(&mut self, other: &Acting) {
        for (a, b) in self.standing.iter_mut().zip(&other.standing) {
            *a = match (a.take(), b) {
                (Some(mut a), Some(b)) => {
                    a.extend(b.iter().filter(|s| !a.contains(s)).copied().collect::<Vec<_>>());
                    Some(a)
                }
                _ => None,
            };
        }
        self.found.retain(|f| other.found.contains(f));
    }
}

/// Every dimension by name a block moves, and whether it calls an action
/// or drops an entity.
fn moves_in(block: &[Statement], names: &mut HashSet<String>, unknown: &mut bool) {
    for statement in block {
        match statement {
            Statement::Change(Change { place, op, .. }) => match op {
                ChangeOp::Move { .. } if place.steps.is_empty() => {
                    names.insert(place.root.text.clone());
                }
                ChangeOp::Delete(_) => *unknown = true,
                _ => {}
            },
            Statement::Do(_) => *unknown = true,
            Statement::If {
                then, otherwise, ..
            } => {
                moves_in(then, names, unknown);
                moves_in(otherwise.as_deref().unwrap_or_default(), names, unknown);
            }
            Statement::For { body, .. } | Statement::ForList { body, .. } => {
                moves_in(body, names, unknown)
            }
            Statement::When { arms, .. } => {
                arms.iter().for_each(|a| moves_in(&a.body, names, unknown))
            }
            _ => {}
        }
    }
}

type LetTypes = Vec<Option<Ty>>;

impl<'a> Checker<'a> {
    fn decl_of(&self, name: &str) -> Option<&'a Decl> {
        self.declared.get(name).map(|d| d.decl)
    }

    /// Field `field` of the aggregate or entity `of`.
    fn field_of(&self, of: Expr, owner: &str, field: usize) -> Expr {
        let of = Box::new(of);
        match self.decl_of(owner).map(|d| d.kind) {
            Some(DeclKind::Entity) => Expr::EntityField {
                of,
                entity: owner.to_string(),
                field,
            },
            _ => Expr::AggregateField {
                of,
                aggregate: owner.to_string(),
                field,
            },
        }
    }

    /// The type of the aggregate or entity `name`.
    pub(super) fn whole(&self, name: &str) -> Ty {
        match self.decl_of(name).map(|d| d.kind) {
            Some(DeclKind::Entity) => Ty::EntityRef(name.to_string()),
            _ => Ty::Aggregate(name.to_string()),
        }
    }

    /// The entity at `path` as it is now.
    fn at_path(&self, own: &Expr, path: &[Item]) -> Expr {
        path.iter().fold(own.clone(), |of, item| Expr::ListAt {
            element: Ty::EntityRef(item.entity.clone()),
            of: Box::new(self.field_of(of, &item.owner, item.field)),
            position: Box::new(let_(item.position)),
        })
    }

    /// `of` with `change` made to the entity at `path` in it.
    fn with_change(&self, of: Expr, path: &[Item], change: &dyn Fn(Expr) -> Expr) -> Expr {
        let Some((item, rest)) = path.split_first() else {
            return change(of);
        };
        // In the item, parameter 0 is the entity there and the parameters
        // around it come after it.
        const HERE: usize = usize::MAX;
        let changed = self
            .with_change(let_(HERE), rest, change)
            .map_params(&|p| p + 1)
            .substitute(&Expr::Param, &|k| match k {
                HERE => Expr::Param(0),
                k => let_(k),
            });
        let list = Expr::ListUpdate {
            of: Box::new(self.field_of(of.clone(), &item.owner, item.field)),
            position: Box::new(let_(item.position)),
            item: Box::new(changed),
        };
        Expr::EntityWith {
            of: Box::new(of),
            entity: item.owner.clone(),
            fields: vec![(item.field, list)],
        }
    }

    /// A new let slot no name reads.
    fn hidden_slot(&self, scope: &mut Scope<'a>, let_types: &mut LetTypes, ty: Ty) -> usize {
        let slot = scope.lets.len();
        scope.lets.push(("", Some(ty.clone())));
        let_types.push(Some(ty));
        slot
    }

    /// Puts `value` in a slot of its own, unless it can be read again.
    fn kept(
        &self,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        ty: Ty,
        value: Expr,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        if super::unchanging(&value, &scope.vars) || matches!(value, Expr::Int(_) | Expr::Text(_)) {
            return value;
        }
        let slot = self.hidden_slot(scope, let_types, ty);
        out.push(Stmt::Let { slot, value });
        let_(slot)
    }

    /// Makes `change` to the entity at `path`, and reads the loops' entities
    /// it is in again.
    fn put(
        &self,
        scope: &Scope<'a>,
        path: &[Item],
        site: Option<usize>,
        change: &dyn Fn(Expr) -> Expr,
        out: &mut Vec<Stmt>,
    ) {
        let acting = scope.acting.as_ref().expect("a change is in an action");
        let Expr::Let(slot) = acting.own else {
            unreachable!("an action's aggregate is in a slot")
        };
        let mut value = self.with_change(acting.own.clone(), path, change);
        if let Some(site) = site {
            value = Expr::At {
                site,
                of: Box::new(value),
            };
        }
        out.push(Stmt::Let { slot, value });
        for round in &acting.loops {
            if path.starts_with(&round.path) {
                out.push(Stmt::Let {
                    slot: round.slot,
                    value: self.at_path(&acting.own, &round.path),
                });
            }
        }
    }

    /// The field of the state a dimension is known to be in that `name`
    /// reads here (SPEC.md §7.12.12).
    pub(super) fn state_field(&self, scope: &Scope<'_>, name: &str) -> Option<(Ty, Expr)> {
        let acting = scope.acting.as_ref()?;
        let owner = scope.fields?;
        let decl = self.decl_of(owner)?;
        let mut held = acting.standing.iter().enumerate().filter_map(|(d, states)| {
            let states = states.as_ref()?;
            states
                .iter()
                .any(|s| decl.dimensions[d].states[*s].fields.iter().any(|f| f.name.text == name))
                .then_some((d, states))
        });
        let (d, states) = held.next()?;
        if held.next().is_some() {
            return None;
        }
        let read = self.held_by(&acting.own, owner, d, states, name)?;
        let every = read.iter().all(|(_, r)| matches!(r, Some((_, false))));
        let inner = read.iter().find_map(|(ty, _)| ty.clone())?;
        if read.iter().any(|(ty, _)| ty.as_ref().is_some_and(|t| *t != inner)) {
            return None;
        }
        let ty = match every {
            true => inner.clone(),
            false => Ty::Option(Box::new(inner.clone())),
        };
        let values = states.iter().zip(read).map(|(s, (_, r))| {
            let value = match r {
                None => Expr::None { of: inner.erased() },
                Some((e, option)) if every || option => e,
                Some((e, _)) => Expr::Some(Box::new(e)),
            };
            (*s, value)
        });
        Some((ty, by_state(&acting.own, owner, d, values.collect())))
    }

    /// Per state of `states`: the type field `name` has there without its
    /// `Option`, the field, and whether it is an option.
    #[allow(clippy::type_complexity)]
    fn held_by(
        &self,
        of: &Expr,
        owner: &str,
        dim: usize,
        states: &[usize],
        name: &str,
    ) -> Option<Vec<(Option<Ty>, Option<(Expr, bool)>)>> {
        let decl = self.decl_of(owner)?;
        states
            .iter()
            .map(|s| {
                let fields = &decl.dimensions[dim].states[*s].fields;
                let Some(index) = fields.iter().position(|f| f.name.text == name) else {
                    return Some((None, None));
                };
                let read = Expr::StateField {
                    of: Box::new(of.clone()),
                    entity: owner.to_string(),
                    dim,
                    state: *s,
                    index,
                };
                Some(match self.resolve(&fields[index].ty)? {
                    Ty::Option(inner) => (Some(*inner), Some((read, true))),
                    ty => (Some(ty), Some((read, false))),
                })
            })
            .collect()
    }

    /// The position of the entity of `owner`'s list `field` with identity
    /// `key`, found once per name.
    #[allow(clippy::too_many_arguments)]
    fn find(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        path: &[Item],
        owner: &str,
        field: usize,
        key: &'a ValueExpr,
        out: &mut Vec<Stmt>,
    ) -> Option<(Item, Expr)> {
        let decl = self.decl_of(owner)?;
        let entity = self.field_entity(owner, &decl.fields[field].name.text)?;
        let inner = self.decl_of(&entity)?;
        let identity = inner.fields.iter().position(|f| f.identity.is_some())?;
        let ty = Ty::Identity {
            entity: entity.clone(),
            base: Box::new(self.resolve(&inner.fields[identity].ty)?),
        };
        let typed = self.expr(cx, scope, key, Expect::Type(&ty)).expr?;
        let key = self.kept(scope, let_types, ty, typed, out);
        let place = match key {
            Expr::Param(k) => Some(Slot::Param(k)),
            Expr::Let(k) => Some(Slot::Let(k)),
            _ => None,
        };
        let item = |position| Item {
            owner: owner.to_string(),
            field,
            entity: entity.clone(),
            position,
        };
        let acting = scope.acting.as_ref()?;
        if let Some(found) = acting.found.iter().find(|f| {
            f.path == path && f.field == field && Some(f.key) == place
        }) {
            return Some((item(found.position), key));
        }
        let own = self.at_path(&acting.own, path);
        let position = self.hidden_slot(scope, let_types, Ty::Int);
        out.push(Stmt::Let {
            slot: position,
            value: Expr::ListFind {
                of: Box::new(self.field_of(own, owner, field)),
                element: Ty::EntityRef(entity.clone()),
                field: Some(identity),
                key: Box::new(key.clone()),
            },
        });
        out.push(check(
            "NotFound",
            Some(key.clone()),
            vec![plain(not(equal(let_(position), Expr::Int(-1))))],
        ));
        if let (Some(key), Some(acting)) = (place, scope.acting.as_mut()) {
            acting.found.push(Found {
                path: path.to_vec(),
                field,
                key,
                position,
            });
        }
        Some((item(position), key))
    }

    /// The place `change` names.
    fn target(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        place: &'a entia_syntax::ast::Place,
        out: &mut Vec<Stmt>,
    ) -> Option<Target<'a>> {
        let owner = scope.fields?.to_string();
        let round = scope.named(&place.root.text).and_then(|(at, _)| {
            let loops = &scope.acting.as_ref()?.loops;
            loops.iter().find(|l| at == Slot::Let(l.slot)).cloned()
        });
        let mut target = match round {
            Some(round) => Target {
                owner: round.path.last()?.entity.clone(),
                path: round.path,
                name: None,
                key: None,
            },
            None => Target {
                path: Vec::new(),
                owner,
                name: Some(&place.root),
                key: None,
            },
        };
        for step in &place.steps {
            match step {
                PlaceStep::Field(name) => target.name = Some(name),
                PlaceStep::Identity(key) => {
                    let decl = self.decl_of(&target.owner)?;
                    let list = target.name.take()?;
                    let field = decl.fields.iter().position(|f| f.name.text == list.text)?;
                    let path = target.path.clone();
                    let (item, key) =
                        self.find(cx, scope, let_types, &path, &target.owner, field, key, out)?;
                    target.owner = item.entity.clone();
                    target.path.push(item);
                    target.key = Some(key);
                }
            }
        }
        Some(target)
    }

    /// A change of a place (SPEC.md §7.12.11).
    pub(super) fn change(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        change: &'a Change,
    ) -> Option<Vec<Stmt>> {
        let mut out = Vec::new();
        // A change that a private action makes is told so in the reports.
        let site = (!self.within.is_empty()).then(|| {
            self.sites.push(change.place.root.span);
            self.sites.len() - 1
        });
        let target = self.target(cx, scope, let_types, &change.place, &mut out)?;
        let decl = self.decl_of(&target.owner)?;
        let own = scope.acting.as_ref()?.own.clone();
        let now = self.at_path(&own, &target.path);
        let owner = target.owner.as_str();
        let field = target
            .name
            .and_then(|n| decl.fields.iter().position(|f| f.name.text == n.text));
        let set = |value: Expr| {
            let owner = owner.to_string();
            let field = field.expect("a field");
            move |of: Expr| Expr::EntityWith {
                of: Box::new(of),
                entity: owner.clone(),
                fields: vec![(field, value.clone())],
            }
        };
        match &change.op {
            ChangeOp::Set(value) => {
                let ty = self.resolve(&decl.fields[field?].ty)?;
                let value = self.expr(cx, scope, value, Expect::Type(&ty)).expr?;
                let value = self.kept(scope, let_types, ty, value, &mut out);
                self.put(scope, &target.path, site, &set(value), &mut out);
            }
            ChangeOp::Append(value) => {
                let Ty::List(element) = self.resolve(&decl.fields[field?].ty)? else {
                    return None;
                };
                let item = self.expr(cx, scope, value, Expect::Type(&element)).expr?;
                let item = self.kept(scope, let_types, (*element).clone(), item, &mut out);
                let list = self.field_of(now, owner, field?);
                if let Ty::EntityRef(entity) = &*element {
                    let identity = self
                        .decl_of(entity)?
                        .fields
                        .iter()
                        .position(|f| f.identity.is_some())?;
                    let key = self.field_of(item.clone(), entity, identity);
                    let find = Expr::ListFind {
                        of: Box::new(list),
                        element: (*element).clone(),
                        field: Some(identity),
                        key: Box::new(key.clone()),
                    };
                    let free = plain(equal(find, Expr::Int(-1)));
                    out.push(check("DuplicateKey", Some(key), vec![free]));
                }
                let (owner, field) = (owner.to_string(), field?);
                let append = |of: Expr| Expr::EntityWith {
                    fields: vec![(
                        field,
                        Expr::ListAppend {
                            element: element.erased(),
                            of: Box::new(self.field_of(of.clone(), &owner, field)),
                            item: Box::new(item.clone()),
                        },
                    )],
                    of: Box::new(of),
                    entity: owner.clone(),
                };
                self.put(scope, &target.path, site, &append, &mut out);
            }
            ChangeOp::Remove(value) => {
                let Ty::List(element) = self.resolve(&decl.fields[field?].ty)? else {
                    return None;
                };
                let key = self.expr(cx, scope, value, Expect::Type(&element)).expr?;
                let key = self.kept(scope, let_types, (*element).clone(), key, &mut out);
                let position = self.hidden_slot(scope, let_types, Ty::Int);
                out.push(Stmt::Let {
                    slot: position,
                    value: Expr::ListFind {
                        of: Box::new(self.field_of(now, owner, field?)),
                        element: element.erased(),
                        field: None,
                        key: Box::new(key),
                    },
                });
                let mut then = Vec::new();
                let remove = self.without(owner, field?, position);
                self.put(scope, &target.path, site, &remove, &mut then);
                out.push(Stmt::If {
                    cond: Expr::Order {
                        op: OrderOp::Ge,
                        dec: false,
                        left: Box::new(let_(position)),
                        right: Box::new(Expr::Int(0)),
                    },
                    then,
                    otherwise: Vec::new(),
                });
            }
            ChangeOp::Move {
                sources,
                target: to,
                fields,
            } => {
                let name = target.name?;
                let dim = decl.dimensions.iter().position(|d| d.name.text == name.text)?;
                let states = &decl.dimensions[dim].states;
                let state = |n: &Name| states.iter().position(|s| s.name.text == n.text);
                let from = sources.iter().map(state).collect::<Option<Vec<_>>>()?;
                let to = state(to)?;
                let cond = in_states(&now, owner, dim, &from);
                // Of a loop's entity the move is a filter (SPEC.md §7.14.4).
                let filter = !target.path.is_empty() && change.place.steps.len() == 1;
                let mut then = Vec::new();
                if !filter {
                    let joined: Vec<&str> = sources.iter().map(|s| s.text.as_str()).collect();
                    let said = format!(
                        "{}: {} to {}",
                        name.text,
                        joined.join(" or "),
                        states[to].name.text
                    );
                    let mut names = vec![text("move", &said)];
                    names.extend(target.key.clone().map(|k| ("key".to_string(), k)));
                    out.push(check("NotEnabled", None, vec![CheckedRule { cond: cond.clone(), names }]));
                }
                let before = scope.acting.clone()?;
                if target.path.is_empty() {
                    scope.acting.as_mut()?.narrow(vec![(dim, from.clone())]);
                }
                let held = self.move_fields(
                    cx, scope, let_types, owner, &now, dim, &from, to, fields, &mut then,
                )?;
                let acting = scope.acting.as_mut()?;
                acting.standing = before.standing;
                if target.path.is_empty() {
                    acting.standing[dim] = Some(vec![to]);
                }
                let owner = owner.to_string();
                let mv = |of: Expr| Expr::EntityMove {
                    of: Box::new(of),
                    entity: owner.clone(),
                    dim,
                    target: to,
                    fields: held.clone(),
                };
                self.put(scope, &target.path, site, &mv, &mut then);
                match filter {
                    true => out.push(Stmt::If {
                        cond,
                        then,
                        otherwise: Vec::new(),
                    }),
                    false => out.extend(then),
                }
            }
            ChangeOp::Delete(name) => {
                let (item, path) = target.path.split_last()?;
                let entity = self.hidden_slot(scope, let_types, Ty::EntityRef(item.entity.clone()));
                out.push(Stmt::Let {
                    slot: entity,
                    value: now,
                });
                let deletion = self.action_named(&item.entity, &name.text)?;
                let rules = self.rules_on(cx, deletion, self.decl_of(&item.entity)?, let_(entity), scope, |rule| {
                    let mut names = vec![text("rule", rule), text("deletion", &format!("{}.{}", item.entity, name.text))];
                    names.extend(target.key.clone().map(|k| ("key".to_string(), k)));
                    names
                })?;
                if !rules.is_empty() {
                    out.push(check("NotEnabled", None, rules));
                }
                let remove = self.without(&item.owner, item.field, item.position);
                self.put(scope, path, site, &remove, &mut out);
                // The others may have moved up.
                let (path, field) = (path.to_vec(), item.field);
                scope.acting.as_mut()?.found.retain(|f| {
                    !(f.path == path && f.field == field)
                        && !(f.path.starts_with(&path)
                            && f.path.get(path.len()).is_some_and(|i| i.field == field))
                });
            }
        }
        Some(out)
    }

    /// `of` without the item at `position` of its list `field`.
    fn without(&self, owner: &str, field: usize, position: usize) -> impl Fn(Expr) -> Expr {
        let owner = owner.to_string();
        let read = self.field_of(Expr::Param(0), &owner, field);
        move |of| Expr::EntityWith {
            fields: vec![(
                field,
                Expr::ListRemoveAt {
                    of: Box::new(read.substitute(&|_| of.clone(), &let_)),
                    position: Box::new(let_(position)),
                },
            )],
            of: Box::new(of),
            entity: owner.clone(),
        }
    }

    /// The fields of the state a move goes to, in order (SPEC.md §7.12.3):
    /// given in the braces, or carried from the state it leaves.
    #[allow(clippy::too_many_arguments)]
    fn move_fields(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        owner: &str,
        now: &Expr,
        dim: usize,
        from: &[usize],
        to: usize,
        fields: &'a [(Name, ValueExpr)],
        out: &mut Vec<Stmt>,
    ) -> Option<Vec<Expr>> {
        let decl = self.decl_of(owner)?;
        let mut held = Vec::new();
        for f in &decl.dimensions[dim].states[to].fields {
            let ty = self.resolve(&f.ty)?;
            let before = self.held_by(now, owner, dim, from, &f.name.text)?;
            let given = fields.iter().find(|(n, _)| n.text == f.name.text);
            let some = before.iter().any(|(_, r)| r.is_some());
            let option = matches!(ty, Ty::Option(_));
            let value = match given {
                Some((_, value)) => match otherwise(value, &f.name.text) {
                    // `f := f else e` (SPEC.md §7.12.3.2).
                    Some(e) if some && self.names_state(scope, &f.name.text) => {
                        let e = self.expr(cx, scope, e, Expect::Type(&ty)).expr?;
                        let e = self.kept(scope, let_types, ty.clone(), e, out);
                        let values = before.into_iter().map(|(_, r)| match r {
                            None => e.clone(),
                            Some((read, false)) if option => Expr::Some(Box::new(read)),
                            Some((read, false)) => read,
                            Some((read, true)) => Expr::Else {
                                of: Box::new(read),
                                otherwise: Box::new(e.clone()),
                                keep: option,
                            },
                        });
                        by_state(now, owner, dim, from.iter().copied().zip(values).collect())
                    }
                    _ => self.expr(cx, scope, value, Expect::Type(&ty)).expr?,
                },
                None => {
                    let of = match &ty {
                        Ty::Option(of) => of.erased(),
                        ty => ty.erased(),
                    };
                    let values = before.into_iter().map(|(_, r)| match r {
                        None => Expr::None { of: of.clone() },
                        Some((read, false)) if option => Expr::Some(Box::new(read)),
                        Some((read, _)) => read,
                    });
                    by_state(now, owner, dim, from.iter().copied().zip(values).collect())
                }
            };
            held.push(self.kept(scope, let_types, ty, value, out));
        }
        Some(held)
    }

    /// Whether `name` reads nothing but a field of a state here.
    fn names_state(&self, scope: &Scope<'_>, name: &str) -> bool {
        scope.named(name).is_none()
            && scope
                .fields
                .and_then(|o| self.decl_of(o))
                .is_none_or(|d| d.fields.iter().all(|f| f.name.text != name))
    }

    fn action_named(&self, owner: &str, name: &str) -> Option<(&'a str, &'a Action)> {
        self.actions
            .iter()
            .copied()
            .find(|(_, a)| a.aggregate.text == owner && a.name.text == name)
    }

    /// The `requires` rules of `action`, read on `own`.
    fn rules_on(
        &mut self,
        cx: &Cx<'_, 'a>,
        (path, action): (&'a str, &'a Action),
        decl: &'a Decl,
        own: Expr,
        around: &Scope<'a>,
        names: impl Fn(&str) -> Vec<(String, Expr)>,
    ) -> Option<Vec<CheckedRule>> {
        let mut scope = around.clone();
        for (name, _) in &mut scope.lets {
            *name = "";
        }
        scope.path = path;
        scope.fields = Some(action.aggregate.text.as_str());
        scope.acting = Some(Acting::of(own, decl));
        action
            .requires
            .iter()
            .map(|rule| {
                let cond = self.expr(cx, &scope, &rule.expr, Expect::Type(&Ty::Bool)).expr?;
                Some(CheckedRule {
                    cond,
                    names: names(&rule.name.text),
                })
            })
            .collect()
    }

    /// `for each x in list` over an owned list (SPEC.md §7.14.4): `None`
    /// when `list` is not one.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn each_owned(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut LetTypes,
        name: &'a Name,
        list: &'a ValueExpr,
        body: &'a [Statement],
    ) -> Option<Option<Vec<Stmt>>> {
        let acting = scope.acting.as_ref()?;
        let (path, owner, field) = match &list.ungrouped().kind {
            ValueExprKind::Name(n) if scope.named(n).is_none() => {
                (Vec::new(), scope.fields?.to_string(), n)
            }
            ValueExprKind::Field { of, field } => {
                let ValueExprKind::Name(n) = &of.ungrouped().kind else {
                    return None;
                };
                let (Slot::Let(slot), _) = scope.named(n)? else {
                    return None;
                };
                let round = acting.loops.iter().find(|l| l.slot == slot)?;
                let owner = round.path.last()?.entity.clone();
                (round.path.clone(), owner, &field.text)
            }
            _ => return None,
        };
        let entity = self.field_entity(&owner, field)?;
        let decl = self.decl_of(&owner)?;
        let index = decl.fields.iter().position(|f| f.name.text == *field)?;
        let items = self.field_of(self.at_path(&acting.own, &path), &owner, index);
        let position = self.hidden_slot(scope, let_types, Ty::Int);
        self.fresh_name(scope, first, name);
        let ty = Ty::EntityRef(entity.clone());
        let slot = self.hidden_slot(scope, let_types, ty);
        scope.lets[slot].0 = name.text.as_str();
        // A round changes it.
        scope.vars.insert(slot);
        let mut inner = path;
        inner.push(Item {
            owner,
            field: index,
            entity,
            position,
        });
        // What the rounds before may have changed is not known.
        let mut moved = HashSet::new();
        let mut unknown = false;
        moves_in(body, &mut moved, &mut unknown);
        let own = self.decl_of(scope.fields?)?;
        let acting = scope.acting.as_mut()?;
        for (d, dim) in own.dimensions.iter().enumerate() {
            if unknown || moved.contains(&dim.name.text) {
                acting.standing[d] = None;
            }
        }
        if unknown {
            acting.found.clear();
        }
        let before = acting.clone();
        acting.loops.push(Round {
            slot,
            path: inner.clone(),
        });
        let read = self.at_path(&acting.own, &inner);
        let block = self.block(cx, scope, first, let_types, None, body);
        first.remove(name.text.as_str());
        scope.lets[slot].0 = "";
        scope.acting = Some(before);
        Some(block.map(|block| {
            let mut rounds = vec![Stmt::Let { slot, value: read }];
            rounds.extend(block);
            vec![Stmt::For {
                slot: position,
                from: Expr::Int(0),
                to: Expr::Arith {
                    op: ArithOp::Sub,
                    dec: false,
                    left: Box::new(Expr::ListCount(Box::new(items))),
                    right: Box::new(Expr::Int(1)),
                },
                invariants: Vec::new(),
                body: rounds,
            }]
        }))
    }

    /// What `cond` says of the aggregate's states where it is true, and
    /// where it is false.
    pub(super) fn said(&self, scope: &Scope<'_>, cond: &ValueExpr) -> Option<(Said, Said)> {
        scope.acting.as_ref()?;
        Some(says(self.decl_of(scope.fields?)?, &rule_expr(cond)))
    }

    pub(super) fn told(scope: &mut Scope<'_>, said: Option<Said>) {
        if let (Some(acting), Some(said)) = (scope.acting.as_mut(), said) {
            acting.narrow(said);
        }
    }

    pub(super) fn meet(scope: &mut Scope<'_>, other: Option<Acting>) {
        if let (Some(acting), Some(other)) = (scope.acting.as_mut(), other) {
            acting.meet(&other);
        }
    }

    /// The end of a block: what was looked up in it is not known after it.
    pub(super) fn leave(scope: &mut Scope<'_>, before: Option<Acting>) {
        if let (Some(acting), Some(before)) = (scope.acting.as_mut(), before) {
            acting.found.retain(|f| before.found.contains(f));
        }
    }

    /// A call of a private action (SPEC.md §7.13.3): its rules on the
    /// aggregate as it is now, then its body. `None` for any other call.
    pub(super) fn private_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        call: &'a ValueExpr,
    ) -> Option<Option<Vec<Stmt>>> {
        scope.acting.as_ref()?;
        let ValueExprKind::Call { name, args, .. } = &call.kind else {
            return None;
        };
        let owner = scope.fields?;
        let callee = self.action_named(owner, &name.text)?;
        Some(self.inlined(cx, scope, let_types, callee, args))
    }

    fn inlined(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        (path, callee): (&'a str, &'a Action),
        args: &'a [ValueExpr],
    ) -> Option<Vec<Stmt>> {
        let mut out = Vec::new();
        let mut slots = Vec::new();
        for (param, arg) in callee.params.iter().zip(args) {
            let ty = self.resolve(&param.ty)?;
            let value = self.expr(cx, scope, arg, Expect::Type(&ty)).expr?;
            let slot = self.hidden_slot(scope, let_types, ty);
            out.push(Stmt::Let { slot, value });
            slots.push(slot);
        }
        // Its names are its own.
        let params: Vec<&'a str> = scope.params.iter().map(|(n, _)| *n).collect();
        let lets: Vec<&'a str> = scope.lets.iter().map(|(n, _)| *n).collect();
        scope.params.iter_mut().for_each(|(n, _)| *n = "");
        scope.lets.iter_mut().for_each(|(n, _)| *n = "");
        for (slot, param) in slots.iter().zip(&callee.params) {
            scope.lets[*slot].0 = param.name.text.as_str();
        }
        let around = std::mem::replace(&mut scope.path, path);
        let first = self.sites.len();
        self.within.push(callee.dotted_name());
        let block = self.whole_body(cx, scope, let_types, callee, Some(&callee.name.text));
        self.pasted.push(Pasted {
            sites: first..self.sites.len(),
            path: path.to_string(),
            via: self.within.clone(),
        });
        self.within.pop();
        scope.path = around;
        for (at, name) in scope.params.iter_mut().zip(params) {
            at.0 = name;
        }
        scope.lets.iter_mut().for_each(|(n, _)| *n = "");
        for (at, name) in scope.lets.iter_mut().zip(lets) {
            at.0 = name;
        }
        // It may have changed the loops' entities.
        out.extend(block?);
        let acting = scope.acting.as_ref()?;
        for round in &acting.loops {
            out.push(Stmt::Let {
                slot: round.slot,
                value: self.at_path(&acting.own, &round.path),
            });
        }
        Some(out)
    }

    /// The rules of `action`, then its body.
    fn whole_body(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        action: &'a Action,
        within: Option<&str>,
    ) -> Option<Vec<Stmt>> {
        let mut rules = Vec::new();
        for rule in &action.requires {
            let cond = self.expr(cx, scope, &rule.expr, Expect::Type(&Ty::Bool)).expr?;
            let mut names = vec![text("rule", &rule.name.text)];
            names.extend(
                within.map(|a| text("action", &format!("{}.{a}", action.aggregate.text))),
            );
            rules.push(CheckedRule { cond, names });
        }
        for rule in &action.requires {
            let said = self.said(scope, &rule.expr).map(|s| s.0);
            Self::told(scope, said);
        }
        let mut out = Vec::new();
        if !rules.is_empty() {
            out.push(check("NotEnabled", None, rules));
        }
        let mut first: HashMap<&'a str, Span> = action
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        // The statements live as long as the program: the parser gives
        // them itself once every body is written in them.
        let statements: &'a [Statement] = Box::leak(action.statements().into_boxed_slice());
        out.extend(self.block(cx, scope, &mut first, let_types, None, statements)?);
        Some(out)
    }

    /// `return Order { ... }` (SPEC.md §7.25.1).
    pub(super) fn new_entity(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        fields: &[(Name, ValueExpr)],
        start: &[NewState],
    ) -> Option<Expr> {
        let decl = self.decl_of(&name.text)?;
        let mut held = Vec::new();
        for f in &decl.fields {
            let mut ty = self.resolve(&f.ty)?;
            if f.identity.is_some() {
                ty = Ty::Identity {
                    entity: name.text.clone(),
                    base: Box::new(ty),
                };
            }
            held.push(match fields.iter().find(|(n, _)| n.text == f.name.text) {
                Some((_, value)) => self.expr(cx, scope, value, Expect::Type(&ty)).expr?,
                // The identity of an `Unidentified` (SPEC.md §7.34.2).
                None => Expr::None { of: ty.erased() },
            });
        }
        let mut states = Vec::new();
        for d in &decl.dimensions {
            let s = start.iter().find(|s| s.dimension.text == d.name.text)?;
            let state = d.states.iter().position(|c| c.name.text == s.state.text)?;
            let mut inner = Vec::new();
            for f in &d.states[state].fields {
                let ty = self.resolve(&f.ty)?;
                let (_, value) = s.fields.iter().find(|(n, _)| n.text == f.name.text)?;
                inner.push(self.expr(cx, scope, value, Expect::Type(&ty)).expr?);
            }
            states.push((state, inner));
        }
        Some(Expr::Entity {
            entity: name.text.clone(),
            fields: held,
            start: states,
        })
    }

    /// An action, a constructor or a deletion as a function.
    fn body_of(&mut self, cx: &Cx<'_, 'a>, path: &'a str, action: &'a Action) -> Option<RunFunction> {
        let owner = action.aggregate.text.as_str();
        let decl = self.decl_of(owner)?;
        let creates = action.kind == ActionKind::New;
        let whole = self.whole(owner);
        let mut params: Vec<(&'a str, Option<Ty>)> = Vec::new();
        if !creates {
            params.push(("", Some(whole.clone())));
        }
        for p in &action.params {
            params.push((p.name.text.as_str(), Some(self.resolve(&p.ty)?)));
        }
        let mut scope = Scope {
            path,
            names: "a parameter, a let or a field of the aggregate",
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: HashSet::new(),
            cases: HashMap::new(),
            fields: None,
            acting: None,
            functions: Vec::new(),
        };
        let mut let_types = Vec::new();
        let mut body = Vec::new();
        self.sites.clear();
        self.refine_sites.clear();
        self.pasted.clear();
        self.run_name = Some(format!("{owner}.{}.body", action.name.text));
        if !creates {
            let slot = self.hidden_slot(&mut scope, &mut let_types, whole.clone());
            scope.vars.insert(slot);
            scope.fields = Some(owner);
            scope.acting = Some(Acting::of(let_(slot), decl));
            body.push(Stmt::Let {
                slot,
                value: Expr::Param(0),
            });
        }
        let made = self.whole_body(cx, &mut scope, &mut let_types, action, None);
        self.run_name = None;
        body.extend(made?);
        if !creates {
            body.push(Stmt::Return(let_(0)));
        }
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        Some(RunFunction {
            name: action.name.text.clone(),
            params: scope
                .params
                .iter()
                .map(|(name, ty)| {
                    Some(Field {
                        name: name.to_string(),
                        ty: ty.as_ref()?.erased(),
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            result: whole.erased(),
            requires: Vec::new(),
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body,
            commits: Vec::new(),
            pasted: std::mem::take(&mut self.pasted),
            refined: Refined {
                params: scope.params.iter().filter_map(|(_, ty)| ty.clone()).collect(),
                result: Some(whole),
                lets: let_types,
                sites: std::mem::take(&mut self.refine_sites),
                ensures: Vec::new(),
            },
        })
    }

    /// For an aggregate or an entity without a constructor: one for every
    /// state it may start in, given every field.
    fn starts(&self, owner: &str, decl: &Decl, path: &str) -> Vec<RunFunction> {
        let whole = self.whole(owner);
        let Some(types) = (decl.fields.iter())
            .map(|f| self.resolve(&f.ty))
            .collect::<Option<Vec<_>>>()
        else {
            return Vec::new();
        };
        let params: Vec<Field> = (decl.fields.iter().zip(&types))
            .map(|(f, ty)| Field {
                name: f.name.text.clone(),
                ty: ty.erased(),
            })
            .collect();
        let mut starts: Vec<Vec<(usize, Vec<Expr>)>> = vec![Vec::new()];
        for d in &decl.dimensions {
            let states = d.states.iter().enumerate().filter(|(_, s)| s.start.is_some());
            starts = states
                .flat_map(|(at, _)| {
                    starts.iter().map(move |before| {
                        let mut next = before.clone();
                        next.push((at, Vec::new()));
                        next
                    })
                })
                .collect();
        }
        let fields: Vec<Expr> = (0..decl.fields.len()).map(Expr::Param).collect();
        (starts.into_iter())
            .map(|start| RunFunction {
                name: String::new(),
                params: params.clone(),
                result: whole.erased(),
                requires: Vec::new(),
                path: path.to_string(),
                sites: Vec::new(),
                let_types: Vec::new(),
                body: vec![Stmt::Return(Expr::Entity {
                    entity: owner.to_string(),
                    fields: fields.clone(),
                    start,
                })],
                commits: Vec::new(),
                pasted: Vec::new(),
                refined: Refined {
                    params: types.clone(),
                    result: Some(whole.clone()),
                    ..Refined::default()
                },
            })
            .collect()
    }

    /// The bodies of every aggregate's and entity's actions, and its
    /// invariants.
    pub(super) fn bodies(&mut self, cx: &Cx<'_, 'a>) {
        let mut owners: Vec<(&'a str, &'a str, &'a Decl)> = self
            .declared
            .iter()
            .filter(|(_, d)| matches!(d.decl.kind, DeclKind::Aggregate | DeclKind::Entity))
            .map(|(name, d)| (*name, d.path, d.decl))
            .collect();
        owners.sort_by_key(|(_, path, _)| *path);
        for (owner, path, decl) in owners {
            let lists = (0..decl.fields.len())
                .filter(|f| self.field_entity(owner, &decl.fields[*f].name.text).is_some())
                .collect();
            let mut out = Bodies {
                owner: owner.to_string(),
                lists,
                creates: Vec::new(),
                drafts: Vec::new(),
                actions: Vec::new(),
                deletions: Vec::new(),
                invariants: Vec::new(),
                places: Vec::new(),
                states: (decl.dimensions.iter())
                    .map(|d| {
                        let file = d.from.clone().unwrap_or_else(|| path.to_string());
                        (file, d.states.iter().map(|s| s.name.span).collect())
                    })
                    .collect(),
                unused: Vec::new(),
            };
            let mut called: HashSet<String> = HashSet::new();
            let actions: Vec<(&'a str, &'a Action)> = self
                .actions
                .iter()
                .filter(|(_, a)| a.aggregate.text == owner && a.private.is_none())
                .copied()
                .collect();
            for (path, action) in actions {
                let Some(made) = self.body_of(cx, path, action) else {
                    eprintln!("NO BODY {}", action.dotted_name());
                    continue;
                };
                out.places.push((action.name.text.clone(), action.name.span));
                called.extend(made.pasted.iter().flat_map(|p| p.via.iter().cloned()));
                match action.kind {
                    ActionKind::New if action.wrapper.is_some() => out.drafts.push(made),
                    ActionKind::New => out.creates.push(made),
                    ActionKind::Delete => out.deletions.push(made),
                    _ => out.actions.push(made),
                }
            }
            for (path, action) in &self.actions {
                if action.aggregate.text == owner
                    && action.private.is_some()
                    && !called.contains(&action.dotted_name())
                {
                    let name = action.name.text.clone();
                    out.unused.push((name, path.to_string(), action.name.span));
                }
            }
            if out.creates.is_empty() && out.drafts.is_empty() {
                out.creates = self.starts(owner, decl, path);
            }
            let scope = Scope {
                path,
                names: "a field of this aggregate",
                params: vec![("", Some(self.whole(owner)))],
                lets: Vec::new(),
                vars: HashSet::new(),
                known: HashSet::new(),
                cases: HashMap::new(),
                fields: Some(owner),
                acting: Some(Acting::of(Expr::Param(0), decl)),
                functions: Vec::new(),
            };
            for invariant in &decl.invariants {
                self.run_name = Some(format!("{owner}.{}.rule", invariant.name.text));
                self.sites.clear();
                self.refine_sites.clear();
                let typed = self.expr(cx, &scope, &invariant.expr, Expect::Type(&Ty::Bool));
                self.run_name = None;
                match typed {
                    Typed { expr: Some(e), .. } => out.invariants.push(OwnRule {
                        name: invariant.name.text.clone(),
                        expr: e,
                        data: false,
                        at: invariant.name.span,
                        path: path.to_string(),
                        sites: std::mem::take(&mut self.sites),
                        refine_sites: std::mem::take(&mut self.refine_sites),
                    }),
                    _ => eprintln!("NO RULE {owner}.{}", invariant.name.text),
                }
            }
            self.bodies.push(out);
            for d in self.out.drain(..) {
                eprintln!("BODY {owner}: {:?} {}", d.code, d.message);
            }
        }
    }
}

/// `e` of `name else e`.
fn otherwise<'e>(value: &'e ValueExpr, name: &str) -> Option<&'e ValueExpr> {
    match &value.ungrouped().kind {
        ValueExprKind::Else { of, otherwise } => match &of.ungrouped().kind {
            ValueExprKind::Name(n) if n == name => Some(otherwise),
            _ => None,
        },
        _ => None,
    }
}

/// The value of the state `of` is in: one of `values`, by state.
fn by_state(of: &Expr, owner: &str, dim: usize, values: Vec<(usize, Expr)>) -> Expr {
    let mut values = values.into_iter().rev();
    let (_, last) = values.next().expect("a move leaves some state");
    values.fold(last, |rest, (s, value)| Expr::Choose {
        cond: Box::new(is_state(of, owner, dim, s)),
        then: Box::new(value),
        otherwise: Box::new(rest),
    })
}
