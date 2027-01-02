//! Actions, constructors and deletions as function bodies (SPEC.md
//! §7.12.11): the aggregate is in a let slot, a line that changes a place
//! puts the changed aggregate there, and what may refuse is a `Check`. So
//! every line reads the aggregate as the lines above left it.

use super::few::Told;
use super::known::{Fact, Known, Step, finds_by, reads};
use super::{ArithOp, Checker, Cx, Expect, Expr, Place as Slot, RunFunction, Scope, Stmt, returns};
use crate::actions::{directory, in_directory};
use crate::commands::action_stem;
use crate::core::{Field, Ty};
use crate::generics::type_text;
use crate::run::{
    Bodies, LoopInvariant, Need, Needed, OrderOp, OwnRule, Pasted, Places, Refined, Role, Written,
};
use crate::{steps, suggestion};
use entia_diagnostics::{Code, Diagnostic, Fix, Position, Span, written};
use entia_syntax::ast::{
    Action, ActionKind, Decl, DeclKind, Dimension, Field as Declared, Name, OWN, StateCase,
    Statement, TypeRef, ValueExpr, ValueExprKind,
};
use std::collections::{HashMap, HashSet};

/// What the scope of a body knows of the aggregate or entity it is of:
/// `self` in an action and a deletion; in a declaration, what its rules
/// read by bare names (`Scope::fields`).
#[derive(Clone)]
pub(crate) struct Acting {
    /// Its name.
    pub(super) owner: String,
    /// It, as it is now.
    pub(super) own: Expr,
    /// The loops around this line whose entity is a place.
    loops: Vec<Round>,
    /// The entities looked up by an identity that still are where they
    /// were found.
    found: Vec<Found>,
    /// In a deletion: what is gone after it does not change.
    ends: bool,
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
    /// A slot or a literal.
    key: Expr,
    position: usize,
}

/// What a line changes: a field or dimension of the entity at `path`, or of
/// the aggregate itself (an empty path).
struct Target {
    path: Vec<Item>,
    owner: String,
    /// The field or dimension; `None` for the entity itself.
    name: Option<Name>,
    /// The entity, or the aggregate itself, as an expression there reads it:
    /// what is known of it is known of that.
    read: Expr,
}

/// What an assignment gives a value.
enum Spot {
    /// The let slot of a `var`.
    Var(usize),
    /// Field `field`, of type `ty`, of the entity at `path`.
    Field {
        path: Vec<Item>,
        owner: String,
        field: usize,
        ty: Ty,
        /// The field, as an expression there reads it.
        read: Expr,
    },
    /// The state of dimension `dim` of the entity at `path`.
    State {
        path: Vec<Item>,
        owner: String,
        dim: usize,
        /// The entity, as an expression there reads it.
        read: Expr,
    },
}

/// What a place gets in an assignment.
enum Gets {
    Value(Expr),
    /// One of these states.
    State(Vec<Way>),
}

/// A state that a dimension is set to.
struct Way {
    /// That it is this one, where it is not written here.
    when: Option<Expr>,
    state: usize,
    /// What its fields hold.
    fields: Vec<Expr>,
    /// Where the state is written, and each of its fields.
    written: Places,
}

/// The name a place starts with, and where it is.
pub(super) fn root(place: &ValueExpr) -> Option<Name> {
    match &place.ungrouped().kind {
        ValueExprKind::Name(name) => Some(Name {
            text: name.clone(),
            span: place.ungrouped().span,
        }),
        ValueExprKind::Field { of, .. } | ValueExprKind::Index { of, .. } => root(of),
        _ => None,
    }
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

/// Every statement of a body and of the blocks in it.
pub(super) fn each_statement<'s>(block: &'s [Statement], visit: &mut dyn FnMut(&'s Statement)) {
    for statement in block {
        visit(statement);
        match statement {
            Statement::If {
                then, otherwise, ..
            } => {
                each_statement(then, visit);
                each_statement(otherwise.as_deref().unwrap_or_default(), visit);
            }
            Statement::When { arms, .. } => {
                arms.iter().for_each(|a| each_statement(&a.body, visit))
            }
            Statement::For { body, .. }
            | Statement::ForList { body, .. }
            | Statement::Repeat { body, .. }
            | Statement::LetMany(body) => each_statement(body, visit),
            _ => {}
        }
    }
}

/// What a line changes.
enum Change {
    /// What the let slot holds.
    Name(usize),
    /// What the option in the let slot, which holds something, holds.
    Held(usize),
    /// Of the aggregate: a part of the entities at this path of lists, or
    /// all of them.
    Own(Vec<(String, usize)>, Option<Step>),
}

/// `part` of the entity at `path` of the aggregate changed, or all of it.
fn changed(scope: &mut Scope<'_>, path: &[(&str, usize)], part: Option<Step>) {
    for (slot, steps) in changed_in(scope, path, part) {
        scope.known.forget(slot, &steps);
    }
}

/// The slots in which a change of `part` of the entity at `path` of the
/// aggregate, or of all of it, is seen, and what changes in each.
fn changed_in(
    scope: &Scope<'_>,
    path: &[(&str, usize)],
    part: Option<Step>,
) -> Vec<(usize, Vec<Step>)> {
    let Some(acting) = &scope.acting else {
        return Vec::new();
    };
    let mut steps: Vec<Step> = (path.iter())
        .flat_map(|(_, field)| [Step::Field(*field), Step::Item])
        .collect();
    steps.extend(part);
    let mut slots = Vec::new();
    if let Expr::Let(own) = acting.own {
        slots.push((own, steps.clone()));
    }
    for round in &acting.loops {
        let around: Vec<Step> = (round.path.iter())
            .flat_map(|item| [Step::Field(item.field), Step::Item])
            .collect();
        // The change is in the round's entity, or the entity is in what
        // changed.
        if (around.iter().zip(&steps)).all(|(a, b)| a == b || *b == Step::Part) {
            let inner = steps.get(around.len()..).unwrap_or_default();
            slots.push((round.slot, inner.to_vec()));
        }
    }
    slots
}

/// The type of an aggregate without the identity a store gives it.
const UNIDENTIFIED: &str = "Unidentified";

/// `body` without a `return` before its end, as actions, constructors and
/// deletions are read (SPEC.md §7.12.11): what follows an `if` whose block
/// returned is its other side; elsewhere the let slot `ended` tells that
/// nothing more is done. Whether every way through it, and whether some way
/// through it, returned.
fn to_the_end(body: Vec<Stmt>, ended: usize) -> (Vec<Stmt>, bool, bool) {
    let mut out = Vec::new();
    let mut rest = body.into_iter();
    while let Some(statement) = rest.next() {
        let (statement, all, some) = match statement {
            Stmt::Stop => {
                out.push(Stmt::Let {
                    slot: ended,
                    value: Expr::Bool(true),
                });
                return (out, true, true);
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let (mut then, all, some) = to_the_end(then, ended);
                let (mut otherwise, all2, some2) = to_the_end(otherwise, ended);
                if all && !some2 || all2 && !some {
                    let (after, all, _) = to_the_end(rest.collect(), ended);
                    match all2 {
                        true => then.extend(after),
                        false => otherwise.extend(after),
                    }
                    out.push(Stmt::If {
                        cond,
                        then,
                        otherwise,
                    });
                    return (out, all, true);
                }
                let statement = Stmt::If {
                    cond,
                    then,
                    otherwise,
                };
                (statement, all && all2, some || some2)
            }
            Stmt::Match { of, arms } => {
                let arms: Vec<_> = arms.into_iter().map(|a| to_the_end(a, ended)).collect();
                let all = arms.iter().all(|(_, all, _)| *all);
                let some = arms.iter().any(|(_, _, some)| *some);
                let arms = arms.into_iter().map(|(a, ..)| a).collect();
                (Stmt::Match { of, arms }, all, some)
            }
            Stmt::For {
                slot,
                from,
                to,
                invariants,
                keeps,
                written,
                body,
            } => {
                let (mut body, _, some) = to_the_end(body, ended);
                if some {
                    body = vec![unless(ended, body)];
                }
                let statement = Stmt::For {
                    slot,
                    from,
                    to,
                    invariants,
                    keeps,
                    written,
                    body,
                };
                (statement, false, some)
            }
            other => (other, false, false),
        };
        out.push(statement);
        if all {
            return (out, true, true);
        }
        if some {
            let (after, all, _) = to_the_end(rest.collect(), ended);
            if !after.is_empty() {
                out.push(unless(ended, after));
            }
            return (out, all, true);
        }
    }
    (out, false, false)
}

/// `body` as `to_the_end` gives it, with the slot `ended` only where
/// something reads it.
fn read_to_the_end(body: Vec<Stmt>, ended: usize) -> Vec<Stmt> {
    fn blocks(statement: &mut Stmt) -> Vec<&mut Vec<Stmt>> {
        match statement {
            Stmt::If {
                then, otherwise, ..
            } => vec![then, otherwise],
            Stmt::Match { arms, .. } => arms.iter_mut().collect(),
            Stmt::For { body, .. } => vec![body],
            _ => Vec::new(),
        }
    }
    fn read(body: &mut [Stmt], ended: usize) -> bool {
        body.iter_mut().any(|s| {
            matches!(s, Stmt::If { cond, .. } if *cond == let_(ended))
                || blocks(s).into_iter().any(|b| read(b, ended))
        })
    }
    fn drop_slot(body: &mut Vec<Stmt>, ended: usize) {
        body.retain(|s| !matches!(s, Stmt::Let { slot, .. } if *slot == ended));
        for statement in body {
            blocks(statement)
                .into_iter()
                .for_each(|b| drop_slot(b, ended));
        }
    }
    let (mut body, ..) = to_the_end(body, ended);
    match read(&mut body, ended) {
        true => {
            let start = Stmt::Let {
                slot: ended,
                value: Expr::Bool(false),
            };
            body.insert(0, start);
        }
        false => drop_slot(&mut body, ended),
    }
    body
}

/// `then` where nothing returned yet.
fn unless(ended: usize, then: Vec<Stmt>) -> Stmt {
    Stmt::If {
        cond: let_(ended),
        then: Vec::new(),
        otherwise: then,
    }
}

/// Whether an action is called in `block`, at any depth.
fn calls_action(block: &[Stmt]) -> bool {
    block.iter().any(|s| match s {
        Stmt::Check { need, .. } => matches!(need.what, Needed::Kept { .. }),
        s => s.blocks().into_iter().any(calls_action),
    })
}

/// Says in the loops of `block` that call an action what their rounds may
/// keep: `rules`, the invariants of the aggregate (SPEC.md §7.13.5).
fn may_keep(block: &mut [Stmt], rules: &[LoopInvariant]) {
    for s in block {
        if let Stmt::For { body, keeps, .. } = s
            && calls_action(body)
        {
            *keeps = rules.to_vec();
        }
        for inner in s.blocks_mut() {
            may_keep(inner, rules);
        }
    }
}

/// `body` with a `Check` in front of each line that reads `list[identity]`:
/// that the entity is there is what the body needs, read or changed, and
/// the caller may be the one who knows it (SPEC.md §7.15.1). `pasted` says
/// which places are in the actions it calls. And one that nothing comes to
/// where an aggregate starts in a state it may not, the `starts`.
fn with_look_ups(body: Vec<Stmt>, pasted: &[Pasted], starts: &[(usize, String)]) -> Vec<Stmt> {
    crate::needs::before_each(body, &|e| {
        let Expr::At { site, of } = e else {
            return Vec::new();
        };
        if let Some((_, dimension)) = starts.iter().find(|(at, _)| at == site) {
            let need = Need {
                what: Needed::Starts(dimension.clone()),
                of: None,
                within: None,
                site: *site,
            };
            return vec![(need, Expr::Bool(false))];
        }
        let Expr::ListAt { position, .. } = &**of else {
            return Vec::new();
        };
        if !matches!(**position, Expr::ListFind { field: Some(_), .. }) {
            return Vec::new();
        }
        // The innermost one is pasted first.
        let around = pasted.iter().find(|p| p.sites.contains(site));
        let need = Need {
            what: Needed::Found,
            of: None,
            within: around.and_then(|p| p.via.last().cloned()),
            site: *site,
        };
        vec![(need, not(equal((**position).clone(), Expr::Int(-1))))]
    })
}

/// The names of `states` of `dimension`, as a transition writes them.
fn names_of(dimension: &Dimension, states: &[usize]) -> String {
    let names = states
        .iter()
        .map(|s| dimension.states[*s].name.text.as_str());
    names.collect::<Vec<_>>().join(" or ")
}

/// How a state of `dimension` is written: the first it may start in.
fn example_state(dimension: &Dimension) -> String {
    let start = dimension.states.iter().find(|s| s.start.is_some());
    let state = start.or(dimension.states.first());
    state.map_or("State", |s| s.name.text.as_str()).to_string()
}

/// The last name of a place: `status` of `self.lines[key].status`.
fn own_part_name(place: &ValueExpr) -> Option<&Name> {
    match &place.ungrouped().kind {
        ValueExprKind::Field { field, .. } => Some(field),
        _ => None,
    }
}

/// What a report calls a state whose fields are given.
fn state_text(state: &StateCase) -> String {
    format!("state `{}`", state.name.text)
}

/// `status` of `self.status`.
fn own_field(e: &ValueExpr) -> Option<&Name> {
    match &e.ungrouped().kind {
        ValueExprKind::Field { of, field } if of.is_own() => Some(field),
        _ => None,
    }
}

/// `lines` of a place that starts with `self.lines`.
fn own_part(place: &ValueExpr) -> Option<&Name> {
    own_field(place).or_else(|| match &place.ungrouped().kind {
        ValueExprKind::Field { of, .. } | ValueExprKind::Index { of, .. } => own_part(of),
        _ => None,
    })
}

/// The names of the lists from the aggregate to one: two walks of one list
/// have the same.
fn chain(path: &[Item]) -> Vec<(&str, usize)> {
    path.iter().map(|i| (i.owner.as_str(), i.field)).collect()
}

/// `E0225` for `name.something` where `name` is not a loop's entity.
fn not_a_loops_entity(path: &str, name: &Name, loops: &[&str]) -> Diagnostic {
    let message = match loops.last() {
        Some(line) => format!(
            "`{}` is not the entity of a `for each` around this line; that is `{line}`",
            name.text
        ),
        None => format!(
            "`{}` is not the entity of a `for each`; outside a loop, change an entity with \
             `self.list[identity]`",
            name.text
        ),
    };
    Diagnostic::new(Code::UnknownParameter, path, name.span, message)
        .with_expected("the entity of an enclosing `for each`")
        .with_found(name.text.clone())
        .with_fix(suggestion(name, loops.iter().copied()))
}

impl Acting {
    /// What a lambda written here knows, which reads the aggregate as
    /// `own`.
    pub(super) fn inside(&self, own: Expr) -> Acting {
        Acting {
            owner: self.owner.clone(),
            own,
            loops: Vec::new(),
            found: Vec::new(),
            ends: false,
        }
    }

    pub(super) fn of(own: Expr, owner: &str) -> Acting {
        Acting {
            owner: owner.to_string(),
            own,
            loops: Vec::new(),
            found: Vec::new(),
            ends: false,
        }
    }

    /// What holds after either of two ways here.
    pub(super) fn or(&mut self, other: &Acting) {
        self.found.retain(|f| other.found.contains(f));
    }
}

type LetTypes = Vec<Option<Ty>>;

/// The type of a value that is a start state, the states it may be, and the
/// site of what asks that it is one of them.
type GivenStart = (Ty, Vec<usize>, Option<usize>);

/// What a dimension of a new aggregate or entity starts in.
#[derive(Clone)]
enum Start {
    /// A state, by its index, and the values of its fields, with where it and
    /// each of them is written.
    State(usize, Vec<(Position, Ty, Expr)>, Places),
    /// The state that a value is: one of `cases`, which are `start` states,
    /// if the value is no other (`site` then asks it).
    Given {
        value: (Position, Ty, Expr),
        written: usize,
        cases: Vec<usize>,
        site: Option<usize>,
    },
}

impl<'a> Checker<'a> {
    pub(super) fn decl_of(&self, name: &str) -> Option<&'a Decl> {
        self.declared.get(name).map(|d| d.decl)
    }

    /// Field `field` of the aggregate or entity `of`.
    pub(super) fn field_of(&self, of: Expr, owner: &str, field: usize) -> Expr {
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
            written: Places::default(),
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
            written: Places::default(),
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
        self.put_in(scope, slot, Some(&value));
        out.push(Stmt::Let { slot, value });
        let_(slot)
    }

    /// Makes `change` to `part` of the entity at `path`, and reads the
    /// loops' entities it is in again.
    fn put(
        &self,
        scope: &mut Scope<'a>,
        path: &[Item],
        part: Step,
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
            if chain(path).starts_with(&chain(&round.path)) {
                out.push(Stmt::Let {
                    slot: round.slot,
                    value: self.at_path(&acting.own, &round.path),
                });
            }
        }
        changed(scope, &chain(path), Some(part));
    }

    /// Field `name` of the state a dimension of `of` is known to be in
    /// (SPEC.md §7.12.12): `of` is an `owner`, which has no field of that
    /// name itself.
    pub(super) fn state_field(
        &self,
        scope: &Scope<'_>,
        owner: &str,
        of: Expr,
        name: &str,
    ) -> Option<(Ty, Expr)> {
        let decl = self.decl_of(owner)?;
        if let Some(dim) = decl.dimensions.iter().position(|d| d.name.text == name) {
            return self.state_value(owner, of, dim);
        }
        let place = self.place(&of)?;
        let mut held = decl.dimensions.iter().enumerate().filter_map(|(d, dim)| {
            let states = scope.known.left(&Expr::EntityState {
                of: Box::new(place.clone()),
                entity: owner.to_string(),
                dim: d,
            })?;
            let has = |s: &usize| dim.states[*s].fields.iter().any(|f| f.name.text == name);
            states.iter().any(has).then_some((d, states))
        });
        let (d, states) = held.next()?;
        if held.next().is_some() {
            return None;
        }
        read_once(&self.whole(owner), of, |of| {
            let read = self.held_by(of, owner, d, states, name)?;
            let (ty, values) = one_type(states, read)?;
            Some((ty, by_state(of, owner, d, values)))
        })
    }

    /// Field `name` of the case `of`, of the choice `choice`, is known to be
    /// of (SPEC.md §7.61.3), as [`Self::state_field`] reads one of a state.
    pub(super) fn case_field(
        &self,
        scope: &Scope<'_>,
        choice: &str,
        of: Expr,
        name: &str,
    ) -> Option<(Ty, Expr)> {
        let place = self.place(&of)?;
        let left = scope.known.left(&place)?;
        let cases = self.choice_cases(choice);
        let whole = Ty::Choice(choice.to_string());
        let choice = self.choice_index(choice);
        read_once(&whole, of, |of| {
            let read = left.iter().map(|case| {
                let ty = cases[*case].as_ref()?;
                let Ty::ValueRef(value) = ty.plain() else {
                    return Some((None, None));
                };
                let fields = &self.declared.get(value.as_str())?.decl.fields;
                let Some(field) = fields.iter().position(|f| f.name.text == name) else {
                    return Some((None, None));
                };
                let read = Expr::Field {
                    of: Box::new(Expr::CaseOf {
                        of: Box::new(of.clone()),
                        choice,
                        case: *case,
                    }),
                    value: self.value_index(value),
                    field,
                };
                Some(match self.resolve(&fields[field].ty)? {
                    Ty::Option(inner) => (Some(*inner), Some((read, true))),
                    ty => (Some(ty), Some((read, false))),
                })
            });
            let (ty, values) = one_type(left, read.collect::<Option<_>>()?)?;
            let cond = |case| Expr::IsCase {
                choice,
                case,
                of: Box::new(of.clone()),
            };
            Some((ty, by_which(values, &cond)))
        })
    }

    /// The state dimension `dim` of `of` is in, as a value (SPEC.md §7.1.3):
    /// the case of its `state` that it is, with the fields that state has.
    fn state_value(&self, owner: &str, of: Expr, dim: usize) -> Option<(Ty, Expr)> {
        let dimension = &self.decl_of(owner)?.dimensions[dim];
        let from = dimension.from.as_deref()?;
        let (name, _) =
            (self.declared.iter()).find(|(_, d)| d.kind == DeclKind::State && d.path == from)?;
        let ty = self.state_type(name)?;
        let choice = self.choice_index(name);
        read_once(&self.whole(owner), of, |of| {
            let held = |state: usize| {
                let decl = &dimension.states[state];
                let field = |index| Expr::StateField {
                    of: Box::new(of.clone()),
                    entity: owner.to_string(),
                    dim,
                    state,
                    index,
                };
                let value = crate::generics::state_value(name, &decl.name.text);
                Expr::Record {
                    value: self.value_index(&value),
                    fields: (0..decl.fields.len()).map(field).collect(),
                    written: Places::default(),
                }
            };
            let values = (0..dimension.states.len()).map(|state| {
                let value = Expr::Case {
                    choice,
                    case: state,
                    of: Box::new(held(state)),
                };
                (state, value)
            });
            Some((ty, by_state(of, owner, dim, values.collect())))
        })
    }

    /// Per state of `states`: the type field `name` has there without its
    /// `Option`, the field, and whether it is an option.
    fn held_by(
        &self,
        of: &Expr,
        owner: &str,
        dim: usize,
        states: &[usize],
        name: &str,
    ) -> Option<Read> {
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
    /// `key`, found once per name or literal; the field that is that identity,
    /// and `key` as it is written there.
    #[allow(clippy::too_many_arguments)]
    fn find(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        path: &[Item],
        owner: &str,
        list: &Name,
        key: &'a ValueExpr,
        out: &mut Vec<Stmt>,
    ) -> Option<(Item, usize, Expr)> {
        let key_at = key.span;
        let (field, entity) = self.owned_list(scope, owner, list)?;
        let inner = self.decl_of(&entity)?;
        let identity = inner.fields.iter().position(|f| f.identity.is_some())?;
        let ty = Ty::Identity {
            entity: entity.clone(),
            base: Box::new(self.resolve(&inner.fields[identity].ty)?),
        };
        let typed = self.expr(cx, scope, key, Expect::Type(&ty)).expr?;
        let written = typed.clone();
        // The places of one line are found before it changes anything, so
        // the same identity written twice in it is one.
        let known = out.iter().find_map(|s| match s {
            Stmt::Let { slot, value } if *value == typed => Some(let_(*slot)),
            _ => None,
        });
        let key = match known {
            Some(known) => {
                // What is written twice is worked out twice.
                if !typed.still() {
                    let slot = self.hidden_slot(scope, let_types, ty);
                    out.push(Stmt::Let { slot, value: typed });
                }
                known
            }
            None => self.kept(scope, let_types, ty, typed, out),
        };
        let item = |position| Item {
            owner: owner.to_string(),
            field,
            entity: entity.clone(),
            position,
        };
        let acting = scope.acting.as_ref()?;
        if let Some(found) = acting
            .found
            .iter()
            .find(|f| f.path == path && f.field == field && f.key == key)
        {
            return Some((item(found.position), identity, written));
        }
        let own = self.at_path(&acting.own, path);
        let site = self.site(key_at);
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
        out.push(Stmt::Check {
            cond: not(equal(let_(position), Expr::Int(-1))),
            need: self.need(Needed::Found, site),
        });
        scope.acting.as_mut()?.found.push(Found {
            path: path.to_vec(),
            field,
            key: key.clone(),
            position,
        });
        Some((item(position), identity, written))
    }

    /// `return value` in a body: what a constructor makes has no two
    /// entities of one type with one identity (SPEC.md §7.14.1).
    pub(super) fn made(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        (at, ty): (Span, Option<&Ty>),
        value: Expr,
    ) -> Vec<Stmt> {
        let making = self.making.map(|action| action.aggregate.text.as_str());
        let owns = |of: &str| {
            let fields = self.decl_of(of).map(|d| d.fields.as_slice());
            (fields.unwrap_or_default().iter())
                .any(|f| self.field_entity(of, &f.name.text).is_some())
        };
        let (Some(ty), true) = (ty, making.is_some_and(owns)) else {
            return vec![Stmt::Return(value)];
        };
        let slot = self.hidden_slot(scope, let_types, ty.clone());
        let site = self.site(at);
        vec![
            Stmt::Let { slot, value },
            Stmt::Check {
                cond: Expr::Distinct {
                    entity: making.unwrap_or_default().to_string(),
                    of: Box::new(let_(slot)),
                },
                need: self.need(Needed::Different, site),
            },
            Stmt::Return(let_(slot)),
        ]
    }

    /// What is needed at `site` of the body being read.
    pub(super) fn need(&self, what: Needed, site: usize) -> Need {
        Need {
            what,
            of: None,
            within: self.within.last().cloned(),
            site,
        }
    }

    /// `span` as one of the places of the body being read.
    pub(super) fn site(&mut self, span: Span) -> usize {
        self.sites.push(span);
        self.sites.len() - 1
    }

    /// What `of` calls the names of `owner`: `the aggregate` or ``entity `X` ``.
    fn owner_text(&self, owner: &str) -> String {
        match self.decl_of(owner).map(|d| d.kind) {
            Some(DeclKind::Entity) => format!("entity `{owner}`"),
            _ => "the aggregate".to_string(),
        }
    }

    /// Field `name` of `owner`, or `E0224`.
    fn field_index(&mut self, scope: &Scope<'_>, owner: &str, name: &Name) -> Option<usize> {
        let decl = self.decl_of(owner)?;
        let found = decl.fields.iter().position(|f| f.name.text == name.text);
        if found.is_none() && !decl.has_broken_members {
            let of = self.owner_text(owner);
            let message = match decl.dimensions.iter().any(|d| d.name.text == name.text) {
                true => {
                    let own = scope.acting.as_ref().is_some_and(|a| a.owner == owner);
                    let of = if own { "self." } else { "" };
                    format!(
                        "`{0}` is a state; it changes by setting it, `{of}{0} := State`",
                        name.text
                    )
                }
                false => format!("`{}` is not a field of {of}", name.text),
            };
            self.report(
                Diagnostic::new(Code::UnknownField, scope.path, name.span, message)
                    .with_expected(format!("a field of {of}"))
                    .with_found(name.text.clone())
                    .with_fix(suggestion(
                        name,
                        (decl.fields.iter().map(|f| &f.name))
                            .chain(decl.dimensions.iter().map(|d| &d.name))
                            .map(|n| n.text.as_str()),
                    )),
            );
        }
        found
    }

    /// The owned list `name` of `owner` and its entity, or `E0224`.
    fn owned_list(
        &mut self,
        scope: &Scope<'_>,
        owner: &str,
        name: &Name,
    ) -> Option<(usize, String)> {
        let decl = self.decl_of(owner)?;
        if let Some(entity) = self.field_entity(owner, &name.text) {
            let field = decl.fields.iter().position(|f| f.name.text == name.text)?;
            return Some((field, entity));
        }
        if !decl.has_broken_members {
            let lists: Vec<&str> = (decl.fields.iter())
                .map(|f| f.name.text.as_str())
                .filter(|f| self.field_entity(owner, f).is_some())
                .collect();
            let of = self.owner_text(owner);
            self.report(
                Diagnostic::new(
                    Code::UnknownField,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is not an owned list of {of} (a `List` field whose element is an \
                         entity)",
                        name.text
                    ),
                )
                .with_expected(format!("an owned list of {of}"))
                .with_found(name.text.clone())
                .with_fix(suggestion(name, lists)),
            );
        }
        None
    }

    /// The entity of the owned list field `list` of an aggregate or entity.
    pub(super) fn field_entity(&self, owner: &str, list: &str) -> Option<String> {
        let decl = self.decl_of(owner)?;
        let field = decl.fields.iter().find(|f| f.name.text == list)?;
        match self.resolve(&field.ty)? {
            Ty::List(element) => match *element {
                Ty::EntityRef(entity) => Some(entity),
                _ => None,
            },
            _ => None,
        }
    }

    /// Dimension `name` of `decl`, or `E0205`.
    pub(super) fn dimension_index(
        &mut self,
        scope: &Scope<'_>,
        decl: &'a Decl,
        name: &Name,
    ) -> Option<usize> {
        let found = (decl.dimensions.iter()).position(|d| d.name.text == name.text);
        if found.is_none() && !decl.has_broken_members {
            let of = self.owner_text(decl.name.as_ref()?.text.as_str());
            let (code, message) = match decl.fields.iter().any(|f| f.name.text == name.text) {
                true => (
                    Code::TypeMismatch,
                    format!("`{}` is a field, not a state dimension", name.text),
                ),
                false => (
                    Code::UnknownDimension,
                    format!("unknown state dimension `{}` of {of}", name.text),
                ),
            };
            self.report(
                Diagnostic::new(code, scope.path, name.span, message)
                    .with_expected(format!("a state dimension of {of}"))
                    .with_found(name.text.clone())
                    .with_fix(suggestion(
                        name,
                        decl.dimensions.iter().map(|d| d.name.text.as_str()),
                    )),
            );
        }
        found
    }

    /// The states `names` of `dimension`, or `E0206`.
    pub(super) fn state_indices<'n>(
        &mut self,
        scope: &Scope<'_>,
        dimension: &Dimension,
        names: impl IntoIterator<Item = &'n Name>,
    ) -> Option<Vec<usize>> {
        let mut found = Some(Vec::new());
        for name in names {
            let at = (dimension.states.iter()).position(|s| s.name.text == written(&name.text));
            if at.is_none() && !dimension.has_broken_states {
                self.report(
                    Diagnostic::new(
                        Code::UnknownState,
                        scope.path,
                        name.span,
                        format!(
                            "`{}` is not a state of dimension `{}`",
                            name.text, dimension.name.text
                        ),
                    )
                    .with_expected(format!("a state of `{}`", dimension.name.text))
                    .with_found(name.text.clone())
                    .with_fix(suggestion(
                        name,
                        dimension.states.iter().map(|s| s.name.text.as_str()),
                    )),
                );
            }
            match (&mut found, at) {
                (Some(found), Some(at)) => found.push(at),
                _ => found = None,
            }
        }
        found
    }

    /// Nothing is added to or taken from a list, nor an entity of it
    /// changed by its identity, while a loop goes through it: the loop's
    /// entity would be another one, or gone (`E0235`, SPEC.md §7.14.4).
    fn walked(
        &mut self,
        scope: &Scope<'_>,
        path: &[Item],
        field: usize,
        name: &Name,
    ) -> Option<()> {
        let mut list = chain(path);
        let owner = match path.last() {
            Some(item) => item.entity.as_str(),
            None => &scope.acting.as_ref()?.owner,
        };
        list.push((owner, field));
        let loops = &scope.acting.as_ref()?.loops;
        if !loops.iter().any(|l| chain(&l.path) == list) {
            return Some(());
        }
        // In an action that another one calls: where that one does.
        let (at, span) = self.called_at.unwrap_or((scope.path, name.span));
        self.report(Diagnostic::new(
            Code::NotAllowedInForEach,
            at,
            span,
            format!(
                "a `for each` around this line goes through `{}`; add to it, take from it or \
                 change an entity of it by its identity before or after the loop",
                name.text
            ),
        ));
        None
    }

    /// The loop over an owned list whose entity `name` is here.
    fn round_of<'s>(&self, scope: &'s Scope<'_>, name: &str) -> Option<&'s Round> {
        let (at, _) = scope.named(name)?;
        let loops = &scope.acting.as_ref()?.loops;
        loops.iter().find(|l| at == Slot::Let(l.slot))
    }

    /// Whether a line that changes `place` changes what an action is of:
    /// the place starts with `self` or with the entity of a loop over a
    /// list of it.
    fn owns(&self, scope: &Scope<'_>, place: &ValueExpr) -> bool {
        scope.acting.is_some()
            && root(place)
                .is_some_and(|root| root.text == OWN || self.round_of(scope, &root.text).is_some())
    }

    /// The report of `name`, which is nothing here: where the aggregate or
    /// entity a body is of has it, it is written with `self`.
    pub(super) fn unknown_name(&self, scope: &Scope<'_>, name: &Name) -> Diagnostic {
        let code = match &scope.acting {
            Some(_) => Code::UnknownParameter,
            None => Code::UnknownName,
        };
        let report = |message: String| {
            Diagnostic::new(code, scope.path, name.span, message)
                .with_expected(scope.names)
                .with_found(name.text.clone())
        };
        if name.text == OWN {
            return report(match scope.fields {
                Some(owner) => format!(
                    "`self` is for actions and deletions; the rules of `{owner}` read its \
                     fields by their names alone"
                ),
                None => "`self` is the aggregate or entity that an action or a deletion is of; \
                         here there is none"
                    .to_string(),
            });
        }
        // In a declaration its fields are read by their names.
        let owner = scope.acting.as_ref().filter(|_| scope.fields.is_none());
        if let Some(decl) = owner.and_then(|a| self.decl_of(&a.owner)) {
            let of_states = decl.dimensions.iter().flat_map(|d| &d.states);
            let mut names = (decl.fields.iter().map(|f| &f.name))
                .chain(decl.dimensions.iter().map(|d| &d.name))
                .chain(of_states.flat_map(|s| s.fields.iter().map(|f| &f.name)));
            if names.any(|n| n.text == name.text) {
                let written = format!("{OWN}.{}", name.text);
                return report(format!(
                    "`{}` is not {}; what is of the {} is written `{written}`",
                    name.text,
                    scope.names,
                    match decl.kind {
                        DeclKind::Entity => "entity",
                        _ => "aggregate",
                    },
                ))
                .with_fix(Some(Fix::replace(name.span, &written)));
            }
        }
        let names = (scope.params.iter().chain(&scope.lets))
            .map(|(n, _)| *n)
            .filter(|n| !n.is_empty() && *n != OWN);
        let constants = self.names().constants_alone(scope.path);
        report(format!("`{}` is not {}", name.text, scope.names))
            .with_fix(suggestion(name, names.chain(constants).collect::<Vec<_>>()))
    }

    /// The type of the field `self.field` that `place` goes on from, with
    /// how that is written.
    fn own_field_of(&self, scope: &Scope<'_>, place: &ValueExpr) -> Option<(String, Option<Ty>)> {
        let field = own_part(place)?;
        let decl = self.decl_of(&scope.acting.as_ref()?.owner)?;
        let found = decl.fields.iter().find(|f| f.name.text == field.text)?;
        Some((format!("{OWN}.{}", field.text), self.resolve(&found.ty)))
    }

    /// A change of a place that this body does not own: `E0252`, or in an
    /// action `E0225` for a name that should be a loop's.
    pub(super) fn not_owned(&mut self, scope: &Scope<'_>, place: &ValueExpr) {
        if let Some(constant) = place.constant() {
            self.report(
                Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    place.span,
                    format!("`{constant}` is a constant, which never changes"),
                )
                .with_expected("a `var` in scope")
                .with_found(constant),
            );
            return;
        }
        let root = root(place).unwrap_or(Name {
            text: "value".to_string(),
            span: place.span,
        });
        let (name, ty) = match self.own_field_of(scope, place) {
            Some((name, ty)) => (name, Some(ty)),
            None => {
                if let (Some(field), Some(acting)) = (own_part(place), &scope.acting) {
                    let owner = acting.owner.clone();
                    self.field_index(scope, &owner, field);
                    return;
                }
                let named = scope.named(&root.text).map(|(_, ty)| ty);
                (root.text.clone(), named)
            }
        };
        let message = match ty {
            // Told already.
            Some(None) => return,
            Some(Some(_)) if name == OWN => {
                "`self` changes field by field, `self.total := 1`, and state by state, \
                 `self.status := Closed`"
                    .to_string()
            }
            Some(Some(Ty::Aggregate(of) | Ty::Unidentified(of))) => {
                format!("only an action of `{of}` changes a `{of}`; call one in a command")
            }
            Some(Some(Ty::EntityRef(of))) => format!(
                "only an action of the aggregate that holds a `{of}` changes it: \
                 `self.list[identity].field := ...`"
            ),
            Some(Some(Ty::ValueRef(_))) => format!(
                "a value never changes; put a new one in its place: `{name} := {name} with {{ \
                 field := ... }}`"
            ),
            Some(Some(ty)) => format!(
                "`{name}` has the type `{}`, which has nothing in it to change",
                super::ty_text(&ty)
            ),
            None if scope.acting.is_some() => {
                let unknown = self.unknown_name(scope, &root);
                if unknown.fix.is_some() {
                    self.report(unknown);
                    return;
                }
                let loops: Vec<&str> = (scope.acting.iter())
                    .flat_map(|a| &a.loops)
                    .map(|l| scope.lets[l.slot].0)
                    .collect();
                self.report(not_a_loops_entity(scope.path, &root, &loops));
                return;
            }
            None if name == OWN => {
                self.report(self.unknown_name(scope, &root));
                return;
            }
            None => format!("`{name}` is not a `var` here"),
        };
        self.report(
            Diagnostic::new(Code::NotAVar, scope.path, place.span, message)
                .with_found(name.clone()),
        );
    }

    /// Whether the aggregate may change here; a deletion changes nothing
    /// (`E0243`, SPEC.md §7.25.2).
    fn may_change(&mut self, scope: &Scope<'_>, at: Span) -> Option<()> {
        if !scope.acting.as_ref()?.ends {
            return Some(());
        }
        self.report(
            Diagnostic::new(
                Code::ActionFormMismatch,
                scope.path,
                at,
                "a deletion changes nothing: what it is of is gone after it; make the change \
                 in an action",
            )
            .with_found("a change in a deletion"),
        );
        None
    }

    /// The place `place` names, whose first name `owns` took.
    fn target(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        place: &'a ValueExpr,
        out: &mut Vec<Stmt>,
    ) -> Option<Target> {
        match &place.ungrouped().kind {
            ValueExprKind::Name(name) => match self.round_of(scope, name) {
                Some(round) => Some(Target {
                    owner: round.path.last()?.entity.clone(),
                    path: round.path.clone(),
                    name: None,
                    read: let_(round.slot),
                }),
                None if name == OWN => Some(Target {
                    path: Vec::new(),
                    owner: scope.acting.as_ref()?.owner.clone(),
                    name: None,
                    read: scope.acting.as_ref()?.own.clone(),
                }),
                None => None,
            },
            ValueExprKind::Field { of, field } => {
                let mut target = self.target(cx, scope, let_types, of, out)?;
                if target.name.is_some() {
                    self.not_owned(scope, place);
                    return None;
                }
                target.name = Some(field.clone());
                Some(target)
            }
            ValueExprKind::Index { of, key } => {
                let mut target = self.target(cx, scope, let_types, of, out)?;
                let Some(list) = target.name.take() else {
                    self.not_owned(scope, place);
                    return None;
                };
                let path = target.path.clone();
                let (item, identity, key) =
                    self.find(cx, scope, let_types, &path, &target.owner, &list, key, out)?;
                self.walked(scope, &path, item.field, &list)?;
                let field = item.field;
                let owner = std::mem::replace(&mut target.owner, item.entity.clone());
                target.path.push(item);
                let entities = self.field_of(target.read, &owner, field);
                target.read = super::by_identity(&target.owner, identity, entities, key);
                Some(target)
            }
            _ => None,
        }
    }

    /// The entity that `place` names in a list, whatever its identity is, or
    /// what `self` is.
    fn entity_at(&self, scope: &Scope<'_>, place: &ValueExpr) -> Option<String> {
        match &place.ungrouped().kind {
            ValueExprKind::Name(name) if name == OWN => Some(scope.acting.as_ref()?.owner.clone()),
            ValueExprKind::Name(name) => {
                Some(self.round_of(scope, name)?.path.last()?.entity.clone())
            }
            ValueExprKind::Index { of, .. } => self.list_at(scope, of).map(|(.., entity)| entity),
            _ => None,
        }
    }

    /// The owned list that `place` names: whose it is, its field, and the
    /// entity it is of.
    fn list_at(&self, scope: &Scope<'_>, place: &ValueExpr) -> Option<(String, String, String)> {
        let (owner, name) = match &place.ungrouped().kind {
            ValueExprKind::Field { of, field } => (self.entity_at(scope, of)?, &field.text),
            _ => return None,
        };
        let entity = self.field_entity(&owner, name)?;
        Some((owner, name.clone(), entity))
    }

    /// The place in the reports of a change that an action called here makes,
    /// which are told so.
    fn change_site(&mut self, place: &ValueExpr) -> Option<usize> {
        (!self.within.is_empty()).then(|| {
            self.sites.push(root(place).map_or(place.span, |n| n.span));
            self.sites.len() - 1
        })
    }

    /// The slot of the `var` that `place` names; anything else is reported
    /// (SPEC.md §7.17.2).
    pub(super) fn assigned(&mut self, scope: &Scope<'_>, place: &ValueExpr) -> Option<usize> {
        let ValueExprKind::Name(name) = &place.ungrouped().kind else {
            self.not_owned(scope, place);
            return None;
        };
        let slot = scope.lets.iter().rposition(|(n, _)| n == name);
        let Some(slot) = slot else {
            let is_param = scope.params.iter().any(|(n, _)| n == name);
            let as_name = Name {
                text: name.clone(),
                span: place.span,
            };
            let unknown = self.unknown_name(scope, &as_name);
            self.report(match is_param {
                true => Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    place.span,
                    format!("`{name}` is a parameter; only a `var` gets a new value"),
                ),
                false if scope.acting.is_some() => unknown,
                false => Diagnostic::new(
                    Code::UnknownName,
                    scope.path,
                    place.span,
                    format!("`{name}` is not a `var` here"),
                )
                .with_expected("a `var` in scope")
                .with_found(name.clone()),
            });
            return None;
        };
        if !scope.vars.contains(&slot) {
            self.report(Diagnostic::new(
                Code::NotAVar,
                scope.path,
                place.span,
                format!(
                    "`{name}` is not a `var`; only a `var` gets a new value (declare it with \
                     `var {name} := ...`)"
                ),
            ));
        }
        Some(slot)
    }

    /// What `place := value` gives the value: a `var`, or in an action a
    /// field.
    fn spot(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        place: &'a ValueExpr,
        out: &mut Vec<Stmt>,
    ) -> Option<Spot> {
        if !self.owns(scope, place) {
            return self.assigned(scope, place).map(Spot::Var);
        }
        self.may_change(scope, place.span)?;
        let target = self.target(cx, scope, let_types, place, out)?;
        let owner = target.owner;
        let Some(name) = target.name else {
            if target.path.is_empty() {
                self.not_owned(scope, place);
                return None;
            }
            self.report(
                Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    place.span,
                    "an entity gets no new value whole; change its fields, `line.quantity := 1`",
                )
                .with_expected("a field of the entity"),
            );
            return None;
        };
        let decl = self.decl_of(&owner)?;
        if let Some(dim) = (decl.dimensions.iter()).position(|d| d.name.text == name.text) {
            return Some(Spot::State {
                path: target.path,
                owner,
                dim,
                read: target.read,
            });
        }
        let field = self.field_index(scope, &owner, &name)?;
        let refused = match decl.fields[field].identity {
            Some(_) => Some((
                "assign identity",
                "an identity is set once, by a constructor, and never changes",
            )),
            None if self.field_entity(&owner, &name.text).is_some() => Some((
                "assign owned list",
                "replacing an owned list is not supported yet; use `append`, a deletion, \
                 `list[identity]` or `for each`",
            )),
            None => None,
        };
        if let Some((found, message)) = refused {
            self.report(
                Diagnostic::new(Code::NotYetSupported, scope.path, name.span, message)
                    .with_found(found),
            );
            return None;
        }
        Some(Spot::Field {
            path: target.path,
            ty: self.resolve(&decl.fields[field].ty)?,
            read: self.field_of(target.read, &owner, field),
            owner,
            field,
        })
    }

    /// `place := value`, or several at once: every value is worked out
    /// before a place gets one (SPEC.md §7.12.11, §7.17.2).
    pub(super) fn assign(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        places: &'a [ValueExpr],
        values: &'a [ValueExpr],
    ) -> Option<Vec<Stmt>> {
        let mut out = Vec::new();
        let mut sound = true;
        let mut spots: Vec<Option<Spot>> = Vec::new();
        for place in places {
            let mut spot = self.spot(cx, scope, let_types, place, &mut out);
            let same = |a: &Spot| match (a, &spot) {
                (Spot::Var(a), Some(Spot::Var(b))) => a == b,
                (
                    Spot::Field { path, field, .. },
                    Some(Spot::Field {
                        path: path2,
                        field: field2,
                        ..
                    }),
                ) => path == path2 && field == field2,
                (
                    Spot::State { path, dim, .. },
                    Some(Spot::State {
                        path: path2,
                        dim: dim2,
                        ..
                    }),
                ) => path == path2 && dim == dim2,
                _ => false,
            };
            let first = spots.iter().position(|s| s.as_ref().is_some_and(same));
            if let Some(first) = first {
                let named = match root(place).filter(|_| matches!(spot, Some(Spot::Var(_)))) {
                    Some(name) => name.text,
                    None => "this place".to_string(),
                };
                let text = match named.as_str() {
                    "this place" => "this place gets two values here".to_string(),
                    name => format!("`{name}` gets two values here"),
                };
                self.report(
                    Diagnostic::new(Code::DuplicateLet, scope.path, place.span, text)
                        .with_found(named)
                        .with_related(scope.path, places[first].span, "first named here"),
                );
                spot = None;
            }
            sound &= spot.is_some();
            spots.push(spot);
        }
        let mut held = Vec::new();
        for ((spot, place), value) in spots.into_iter().zip(places).zip(values) {
            let written = self.site(value.span);
            let ty = match &spot {
                Some(Spot::Var(slot)) => scope.lets[*slot].1.clone(),
                Some(Spot::Field { ty, .. }) => Some(ty.clone()),
                Some(Spot::State { .. }) | None => None,
            };
            let gets = match &spot {
                Some(Spot::State {
                    path,
                    owner,
                    dim,
                    read,
                }) => {
                    let of = (read, path.as_slice(), owner.as_str(), *dim);
                    let next = self.next_state(cx, scope, let_types, of, (place, value), &mut out);
                    let (states, ways) = next.unzip();
                    if states.is_none() {
                        changed(scope, &chain(path), Some(Step::Dimension(*dim)));
                    }
                    if let Some(None) = ways {
                        // Reported; the lines after it are read as if it was set.
                        let part = Step::Dimension(*dim);
                        changed(scope, &chain(path), Some(part));
                        let known = self.place(read).zip(states).map(|(of, states)| {
                            let of = Expr::EntityState {
                                of: Box::new(of),
                                entity: owner.clone(),
                                dim: *dim,
                            };
                            Fact::told(of, states)
                        });
                        scope.known.tell(known.as_slice());
                    }
                    ways.flatten().map(Gets::State)
                }
                None if self.may_be_a_state(value) => {
                    self.without_place(cx, scope, value);
                    None
                }
                _ => {
                    let typed = self.expr(cx, scope, value, Self::expect_of(&ty));
                    // Several: each goes to a slot of its own first, as the
                    // fields of a state do, in the order written.
                    let value = match typed.expr {
                        Some(value) if places.len() > 1 => {
                            let slot = scope.lets.len();
                            scope.lets.push(("", ty.clone()));
                            let_types.push(ty.clone());
                            self.put_in(scope, slot, Some(&value));
                            out.push(Stmt::Let { slot, value });
                            Some(let_(slot))
                        }
                        value => value,
                    };
                    value.map(Gets::Value)
                }
            };
            match (spot, gets) {
                (Some(spot), Some(gets)) => held.push((spot, (place, written), ty, gets)),
                _ => sound = false,
            }
        }
        if !sound {
            return None;
        }
        for (spot, (place, written), ty, gets) in held {
            match (spot, gets) {
                (Spot::Var(slot), Gets::Value(value)) => {
                    self.put_in(scope, slot, Some(&value));
                    let holds = matches!(ty, Some(Ty::Aggregate(_) | Ty::Unidentified(_)));
                    out.push(match self.effects.is_some() && holds {
                        true => Stmt::Make {
                            slot,
                            value,
                            site: self.site(place.span),
                        },
                        false => Stmt::Let { slot, value },
                    });
                }
                (
                    Spot::Field {
                        path,
                        owner,
                        field,
                        read,
                        ..
                    },
                    Gets::Value(value),
                ) => {
                    let value = self.kept(scope, let_types, ty?, value, &mut out);
                    let part = Step::Field(field);
                    let told = self.told_by_change(scope, &path, part, [(&read, &value)]);
                    let site = self.change_site(place);
                    let set = |of: Expr| Expr::EntityWith {
                        of: Box::new(of),
                        entity: owner.clone(),
                        fields: vec![(field, value.clone())],
                        written: Places(vec![written]),
                    };
                    self.put(scope, &path, part, site, &set, &mut out);
                    Self::set(scope, told);
                }
                (
                    Spot::State {
                        path,
                        owner,
                        dim,
                        read,
                    },
                    Gets::State(ways),
                ) => {
                    let site = self.change_site(place);
                    self.put_state(scope, (&read, &path, &owner, dim), &ways, site, &mut out);
                }
                _ => unreachable!("a state for a dimension, a value for the rest"),
            }
        }
        Some(out)
    }

    /// Puts dimension `dim` of the entity at `path` in the state of the one of
    /// `ways` that it is, which is known after the line.
    fn put_state(
        &self,
        scope: &mut Scope<'a>,
        (read, path, owner, dim): (&Expr, &[Item], &str, usize),
        ways: &[Way],
        site: Option<usize>,
        out: &mut Vec<Stmt>,
    ) {
        let part = Step::Dimension(dim);
        let told = match ways {
            [Way { state, fields, .. }] => {
                let set: Vec<(Expr, &Expr)> = (fields.iter().enumerate())
                    .map(|(index, value)| {
                        let read = Expr::StateField {
                            of: Box::new(read.clone()),
                            entity: owner.to_string(),
                            dim,
                            state: *state,
                            index,
                        };
                        (read, value)
                    })
                    .collect();
                self.told_by_change(scope, path, part, set.iter().map(|(p, v)| (p, *v)))
            }
            // Which one it is hangs on the run, and so does what its fields hold.
            _ => Told::default(),
        };
        let place = self.place(read);
        let mv = |of: Expr| {
            let one = |way: &Way| {
                let mv = Expr::EntityMove {
                    of: Box::new(of.clone()),
                    entity: owner.to_string(),
                    dim,
                    target: way.state,
                    fields: way.fields.clone(),
                    written: way.written.clone(),
                };
                (way.state, mv)
            };
            by_which(ways.iter().map(one).collect(), &|state| {
                let way = ways.iter().find(|way| way.state == state);
                let when = way.and_then(|way| way.when.clone());
                when.expect("one of several")
            })
        };
        self.put(scope, path, part, site, &mv, out);
        // Where the line changed what a key in the place reads, the place is
        // another entity now.
        let stays = place.as_ref().is_none_or(|place| {
            (changed_in(scope, &chain(path), Some(part)).iter())
                .all(|(slot, at)| !finds_by(place, *slot, at))
        });
        if stays {
            let known = place.map(|of| Expr::EntityState {
                of: Box::new(of),
                entity: owner.to_string(),
                dim,
            });
            let states: Vec<usize> = ways.iter().map(|way| way.state).collect();
            let facts: Vec<Fact> = (known.into_iter())
                .map(|of| Fact::told(of, states.clone()))
                .collect();
            scope.known.tell(&facts);
            Self::set(scope, told);
        }
    }

    /// What a change of `part` of the entity at `path` tells of the places it
    /// sets, each given with its value; it is asked before the change.
    fn told_by_change<'e>(
        &self,
        scope: &Scope<'_>,
        path: &[Item],
        part: Step,
        set: impl IntoIterator<Item = (&'e Expr, &'e Expr)>,
    ) -> Told {
        let slots = changed_in(scope, &chain(path), Some(part));
        let changed = |e: &Expr| slots.iter().any(|(slot, at)| reads(e, *slot, at));
        let mut told = Told::default();
        for (place, value) in set {
            // Where a key in the place reads what changes, the place is
            // another entity after it.
            if !(slots.iter()).any(|(slot, at)| finds_by(place, *slot, at)) {
                told.extend(self.tells(scope, place, value, &changed));
            }
        }
        told
    }

    /// The states that `place := value` may put a dimension in (SPEC.md
    /// §7.12.3), and per state what its fields hold, or `None` where that is
    /// reported. `out` first asks that the change from the state it is in to
    /// that one is a transition.
    fn next_state(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        (read, path, owner, dim): (&Expr, &[Item], &str, usize),
        (place, value): (&ValueExpr, &'a ValueExpr),
        out: &mut Vec<Stmt>,
    ) -> Option<(Vec<usize>, Option<Vec<Way>>)> {
        let dimension = &self.decl_of(owner)?.dimensions[dim];
        let written = super::state_written(value.ungrouped());
        // The states it may be set to, and how to ask for each, where the
        // state is not written here.
        let mut asked = None;
        // What no run comes to is not reported.
        let mut never = false;
        let to = match &written {
            Some((named, _)) => {
                self.means_a_state(scope, named);
                vec![self.state_indices(scope, dimension, [named])?[0]]
            }
            None => {
                let ty = self.state_of(dimension)?;
                let given = self
                    .expr(cx, scope, value, Self::expect_of(&Some(ty.clone())))
                    .expr?;
                let slot = scope.lets.len();
                scope.lets.push(("", Some(ty.clone())));
                let_types.push(Some(ty.clone()));
                self.put_in(scope, slot, Some(&given));
                out.push(Stmt::Let { slot, value: given });
                let left = scope.known.left(&let_(slot)).map(<[usize]>::to_vec);
                asked = Some((ty, let_(slot)));
                never = left.as_ref().is_some_and(Vec::is_empty);
                (left.filter(|left| !left.is_empty()))
                    .unwrap_or_else(|| (0..dimension.states.len()).collect())
            }
        };
        // The states it can be in here, and those of them it may leave.
        let known = self.place(read).map(|of| Expr::EntityState {
            of: Box::new(of),
            entity: owner.to_string(),
            dim,
        });
        let all: Vec<usize> = (0..dimension.states.len()).collect();
        let now = (known.as_ref().and_then(|e| scope.known.left(e))).unwrap_or(&all);
        let now = now.to_vec();
        let never = never || now.is_empty();
        let leads = |to: usize| -> Vec<usize> {
            // One that is missing is reported at the declaration.
            let Some(transitions) = &dimension.transitions else {
                return all.clone();
            };
            let leads = |s: &usize| {
                transitions.iter().any(|t| {
                    t.target.text == dimension.states[to].name.text
                        && (t.sources.iter()).any(|n| n.text == dimension.states[*s].name.text)
                })
            };
            all.iter().copied().filter(leads).collect()
        };
        let from: Vec<(usize, Vec<usize>)> = to.iter().map(|to| (*to, leads(*to))).collect();
        let may = |from: &[usize]| never || now.iter().any(|s| from.contains(s));
        let reached: Vec<usize> = (from.iter())
            .filter(|(_, from)| may(from))
            .map(|(to, _)| *to)
            .collect();
        let allowed = !reached.is_empty();
        let left: Vec<usize> = (now.iter().copied())
            .filter(|s| from.iter().any(|(_, from)| from.contains(s)))
            .collect();
        if !allowed && !dimension.has_broken_states {
            let mut any: Vec<usize> = from.iter().flat_map(|(_, from)| from.clone()).collect();
            any.sort_unstable();
            any.dedup();
            let span = written.as_ref().map_or(value.span, |(named, _)| named.span);
            self.not_a_transition(
                scope,
                dimension,
                &now,
                &any,
                (&names_of(dimension, &to), span),
            );
        }
        let own = scope.acting.as_ref()?.own.clone();
        let at = own_part_name(place)?;
        let site = self.site(at.span);
        let at_value = self.site(value.span);
        let is = |to: usize| {
            asked.as_ref().map(|(ty, value)| {
                let Ty::Choice(choice) = ty else {
                    unreachable!("the state of a dimension")
                };
                Expr::IsCase {
                    choice: self.choice_index(choice),
                    case: to,
                    of: Box::new(value.clone()),
                }
            })
        };
        let now_in = self.at_path(&own, path);
        let need = match &written {
            Some(_) => Needed::Move {
                dimension: at.text.clone(),
                from: names_of(dimension, &from[0].1),
                to: names_of(dimension, &to),
            },
            None => Needed::Set {
                dimension: at.text.clone(),
            },
        };
        let conds = from.iter().map(|(to, from)| {
            let may = in_states(&now_in, owner, dim, from);
            match is(*to) {
                Some(is) => Expr::Implies(Box::new(is), Box::new(may)),
                None => may,
            }
        });
        let cond = conds
            .reduce(|a, b| Expr::And(Box::new(a), Box::new(b)))
            .expect("a state it is set to");
        out.push(Stmt::Check {
            cond,
            need: self.need(need, site),
        });
        // From here on it is known to be in one that may, until it is set.
        if allowed {
            let known = known.filter(|_| !never);
            let old = known.map(|known| Fact::told(known, left));
            let new = asked
                .as_ref()
                .map(|(_, value)| Fact::told(value.clone(), reached.clone()));
            scope
                .known
                .tell(&old.into_iter().chain(new).collect::<Vec<_>>());
        }
        let Some((named, fields)) = written else {
            let way = |state: usize| {
                let (ty, value) = asked.as_ref().expect("asked for above");
                Way {
                    when: is(state),
                    state,
                    fields: self.fields_kept(ty, value, dimension, state),
                    written: Places(vec![at_value]),
                }
            };
            let ways = reached.iter().map(|state| way(*state)).collect();
            return Some(match allowed {
                true => (reached, Some(ways)),
                false => (to, None),
            });
        };
        let state = &dimension.states[to[0]];
        let given = self.given(cx, scope, &state_text(state), &state.fields, true, fields);
        let mut held: Vec<Option<Expr>> = vec![None; state.fields.len()];
        let mut written = vec![self.site(named.span); state.fields.len() + 1];
        for (k, value) in &given {
            written[*k + 1] = self.site(value.span);
            let ty = self.resolve(&state.fields[*k].ty);
            let typed = self.expr(cx, scope, value, Self::expect_of(&ty)).expr;
            held[*k] = (ty.zip(typed)).map(|(ty, e)| self.kept(scope, let_types, ty, e, out));
        }
        let missing: Vec<String> = (state.fields.iter().enumerate())
            .filter(|(k, _)| !given.iter().any(|(i, _)| i == k))
            .map(|(_, f)| format!("`{}`", f.name.text))
            .collect();
        self.missing_of_state(scope, &named, state, &missing);
        let held = held.into_iter().collect::<Option<Vec<Expr>>>();
        let way = held.filter(|_| allowed).map(|fields| {
            vec![Way {
                when: None,
                state: to[0],
                fields,
                written: Places(written),
            }]
        });
        Some((to, way))
    }

    /// The fields of `state` of `dimension`, which `value`, of the type `ty` of
    /// its states, is.
    fn fields_kept(&self, ty: &Ty, value: &Expr, dimension: &Dimension, state: usize) -> Vec<Expr> {
        let Ty::Choice(name) = ty else {
            unreachable!("the state of a dimension")
        };
        let decl = &dimension.states[state];
        let held = self.value_index(&crate::generics::state_value(name, &decl.name.text));
        (0..decl.fields.len())
            .map(|field| Expr::Field {
                of: Box::new(Expr::CaseOf {
                    of: Box::new(value.clone()),
                    choice: self.choice_index(name),
                    case: state,
                }),
                value: held,
                field,
            })
            .collect()
    }

    /// Whether `value` writes out what may be a state: some `state` has it, or
    /// nothing has that name, so that it may be of what is missing.
    fn may_be_a_state(&self, value: &ValueExpr) -> bool {
        super::state_written(value.ungrouped()).is_some_and(|(named, _)| {
            !self.declared.contains_key(named.text.as_str())
                || (self.declared.keys())
                    .any(|of| self.state_names(of).contains(&written(&named.text)))
        })
    }

    /// Reads `value` where what it is given to is reported: of a state that is
    /// written there only its fields, since no place says whose it is.
    pub(super) fn without_place(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, value: &ValueExpr) {
        match super::state_written(value.ungrouped()) {
            Some((named, fields)) if self.may_be_a_state(value) => {
                self.chose(scope.path, named.span, &named.text, "");
                for (_, field) in fields {
                    self.without_place(cx, scope, field);
                }
            }
            _ => {
                self.infer(cx, scope, value, true);
            }
        }
    }

    /// `named` says a state: no type of that name is meant, so none is
    /// imported.
    fn means_a_state(&mut self, scope: &Scope<'_>, named: &Name) {
        self.chose(scope.path, named.span, &named.text, "");
    }

    /// The type of the states of `dimension`, as values.
    fn state_of(&self, dimension: &Dimension) -> Option<Ty> {
        let from = dimension.from.as_deref()?;
        let (name, _) =
            (self.declared.iter()).find(|(_, d)| d.kind == DeclKind::State && d.path == from)?;
        self.state_type(name)
    }

    /// `E0294`: from none of the states `now`, which it can be in, does a
    /// transition lead to `to`; one does from those in `from` (SPEC.md
    /// §7.1.1).
    fn not_a_transition(
        &mut self,
        scope: &Scope<'_>,
        dimension: &Dimension,
        now: &[usize],
        from: &[usize],
        (to, span): (&str, Span),
    ) {
        let state = (dimension.from.as_deref())
            .map(|f| f.rsplit('/').next().unwrap_or(f))
            .and_then(|f| f.strip_suffix(".state.entia"))
            .unwrap_or(dimension.name.text.as_str());
        let found = format!("{} to {}", names_of(dimension, now), to);
        let (message, expected) = match from.is_empty() {
            true => (
                format!(
                    "no transition of `{state}` leads to `{to}`; add one to its `transitions` \
                     block to set `{to}`"
                ),
                format!("no transition to `{to}`"),
            ),
            false => (
                format!(
                    "`{found}` is not a transition of `{state}`; add it to its `transitions` block"
                ),
                format!("`{} to {}`", names_of(dimension, from), to),
            ),
        };
        self.report(
            Diagnostic::new(Code::TransitionNotAllowed, scope.path, span, message)
                .with_expected(expected)
                .with_found(found),
        );
    }

    /// A line that is a call and changes the aggregate: `x.append(e)` and
    /// `x.remove(e)` of a list, a deletion of an entity (SPEC.md §7.12.11,
    /// §7.25.2), another action (§7.13.3). `None` for any other call.
    pub(super) fn own_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        call: &'a ValueExpr,
    ) -> Option<Option<Vec<Stmt>>> {
        let ValueExprKind::FieldCall {
            of,
            field,
            args,
            close,
        } = &call.ungrouped().kind
        else {
            return self.called_bare(scope, call).then_some(None);
        };
        if !self.owns(scope, of) {
            return None;
        }
        if of.is_own() {
            return Some(self.own_action_call(cx, scope, let_types, call.span, field, args));
        }
        if self.may_change(scope, call.span).is_none() {
            return Some(None);
        }
        let mut out = Vec::new();
        let site = self.change_site(of);
        let Some(target) = self.target(cx, scope, let_types, of, &mut out) else {
            if let Some(entity) = self.entity_at(scope, of) {
                self.deletion(scope, &entity, field);
            }
            return Some(None);
        };
        let made = match &target.name {
            Some(list) => {
                let list = list.clone();
                let items = args.as_slice();
                self.list_change(
                    cx, scope, let_types, call.span, target, &list, field, items, *close, site, out,
                )
            }
            None => self.drop_entity(
                cx, scope, let_types, of, target, field, args, *close, site, out,
            ),
        };
        Some(made)
    }

    /// `append` or `remove`, on the list `list` of `target`.
    #[allow(clippy::too_many_arguments)]
    fn list_change(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        at: Span,
        target: Target,
        list: &Name,
        operation: &Name,
        args: &'a [ValueExpr],
        close: Span,
        site: Option<usize>,
        mut out: Vec<Stmt>,
    ) -> Option<Vec<Stmt>> {
        let owner = target.owner.as_str();
        let decl = self.decl_of(owner)?;
        let field = self.field_index(scope, owner, list)?;
        let now = self.at_path(&scope.acting.as_ref()?.own.clone(), &target.path);
        let owned = self.field_entity(owner, &list.text).is_some();
        if !matches!(operation.text.as_str(), "append" | "remove") {
            self.report(
                Diagnostic::new(
                    Code::UnknownOperation,
                    scope.path,
                    operation.span,
                    format!(
                        "unknown list operation `{}`; use `append` or `remove`",
                        operation.text
                    ),
                )
                .with_expected("`append` or `remove`")
                .with_found(operation.text.clone()),
            );
            return None;
        }
        let element = self.element(scope, list, &decl.fields[field])?;
        let [value] = args else {
            self.argument_count(scope.path, &operation.text, close, 1, args.len());
            return None;
        };
        if operation.text == "append" {
            if owned {
                self.walked(scope, &target.path, field, list)?;
            }
            let item = self.expr(cx, scope, value, Expect::Type(&element)).expr?;
            let item = self.kept(scope, let_types, (*element).clone(), item, &mut out);
            let owner = owner.to_string();
            // Where an entity that is not new is reported (SPEC.md §7.14.3).
            let site = site.or_else(|| Some(self.site(value.span)));
            let at = self.site(value.span);
            let append = |of: Expr| Expr::EntityWith {
                fields: vec![(
                    field,
                    Expr::ListAppend {
                        element: element.erased(),
                        of: Box::new(self.field_of(of.clone(), &owner, field)),
                        item: Box::new(item.clone()),
                        written: Places(vec![at]),
                    },
                )],
                of: Box::new(of),
                entity: owner.clone(),
                written: Places::default(),
            };
            if owned {
                let own = scope.acting.as_ref()?.own.clone();
                out.push(Stmt::Check {
                    cond: Expr::Distinct {
                        entity: scope.acting.as_ref()?.owner.clone(),
                        of: Box::new(self.with_change(own, &target.path, &append)),
                    },
                    need: self.need(Needed::New, at),
                });
            }
            self.put(
                scope,
                &target.path,
                Step::Field(field),
                site,
                &append,
                &mut out,
            );
        } else {
            if owned {
                self.needs_deletion(scope, owner, list, at);
                return None;
            }
            let at_value = self.site(value.span);
            let key = self.expr(cx, scope, value, Expect::Type(&element)).expr?;
            let key = self.kept(scope, let_types, (*element).clone(), key, &mut out);
            let position = self.hidden_slot(scope, let_types, Ty::Int);
            out.push(Stmt::Let {
                slot: position,
                value: Expr::ListFind {
                    of: Box::new(self.field_of(now, owner, field)),
                    element: element.erased(),
                    field: None,
                    key: Box::new(key),
                },
            });
            let mut then = Vec::new();
            let remove = self.without(owner, field, position, at_value);
            self.put(
                scope,
                &target.path,
                Step::Field(field),
                site,
                &remove,
                &mut then,
            );
            out.push(Stmt::If {
                cond: Expr::Order {
                    op: OrderOp::Ge,
                    dec: false,
                    left: Box::new(let_(position)),
                    right: Box::new(Expr::Int(0)),
                    written: Written::default(),
                },
                then,
                otherwise: Vec::new(),
            });
        }
        Some(out)
    }

    /// An entity leaves the list it is in through its deletion `name`
    /// (SPEC.md §7.25.2).
    #[allow(clippy::too_many_arguments)]
    fn drop_entity(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        place: &ValueExpr,
        target: Target,
        name: &Name,
        args: &'a [ValueExpr],
        close: Span,
        site: Option<usize>,
        mut out: Vec<Stmt>,
    ) -> Option<Vec<Stmt>> {
        let now = self.at_path(&scope.acting.as_ref()?.own.clone(), &target.path);
        let (item, path) = target.path.split_last()?;
        let entity = self.hidden_slot(scope, let_types, Ty::EntityRef(item.entity.clone()));
        out.push(Stmt::Let {
            slot: entity,
            value: now,
        });
        let deletion = self.deletion(scope, &item.entity, name)?;
        if args.len() != deletion.1.params.len() {
            let (name, takes) = (deletion.1.dotted_name(), deletion.1.params.len());
            self.argument_count(scope.path, &name, close, takes, args.len());
            return None;
        }
        let slots = self.arguments(cx, scope, let_types, deletion.1, args, &mut out)?;
        // Out of the list a loop goes through (SPEC.md §7.14.4).
        if matches!(place.ungrouped().kind, ValueExprKind::Name(_)) {
            let list = Name {
                text: self.decl_of(&item.owner)?.fields[item.field]
                    .name
                    .text
                    .clone(),
                span: place.span,
            };
            self.walked(scope, path, item.field, &list)?;
        }
        let mut own = Acting::of(let_(entity), &item.entity);
        own.ends = true;
        // Its body reads the entity, and nothing around it.
        let acting = scope.acting.replace(own);
        let body = self.pasted(cx, scope, let_types, deletion, &slots, (name.span, None));
        scope.acting = acting;
        out.extend(body?);
        let at = self.site(name.span);
        let remove = self.without(&item.owner, item.field, item.position, at);
        self.put(
            scope,
            path,
            Step::Field(item.field),
            site,
            &remove,
            &mut out,
        );
        // The others may have moved up, in this list and in every
        // list that may be this one: another identity can name the
        // same owner.
        let list = (item.owner.as_str(), item.field);
        let Acting { owner, found, .. } = scope.acting.as_mut()?;
        found.retain(|f| {
            let owner = f.path.last().map_or(owner.as_str(), |i| i.entity.as_str());
            (owner, f.field) != list && !chain(&f.path).contains(&list)
        });
        Some(out)
    }

    /// The type of the items of the list field `field`, or `E0226`.
    fn element(&mut self, scope: &Scope<'_>, name: &Name, field: &Declared) -> Option<Box<Ty>> {
        match self.resolve(&field.ty)? {
            Ty::List(element) => Some(element),
            _ => {
                let found = type_text(&field.ty);
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        name.span,
                        format!("`{}` has type `{found}`; this needs a list", name.text),
                    )
                    .with_expected("`List<T>`")
                    .with_found(found),
                );
                None
            }
        }
    }

    /// The names of the deletions of `entity`.
    pub(super) fn deletions(&self, entity: &str) -> Vec<&'a str> {
        (self.actions.iter())
            .filter(|(_, a)| a.kind == ActionKind::Delete && a.aggregate.text == entity)
            .map(|(_, a)| a.name.text.as_str())
            .collect()
    }

    /// An entity leaves an owned list only through one of its deletions
    /// (`E0269`, SPEC.md §7.25.2).
    fn needs_deletion(&mut self, scope: &Scope<'_>, owner: &str, list: &Name, at: Span) {
        let entity = self.field_entity(owner, &list.text).expect("an owned list");
        let names = self.deletions(&entity);
        let example = names.first().copied().unwrap_or("drop");
        let declare = match names.is_empty() {
            true => format!("; declare one, as in `deletion {entity}.{example}() {{ }}`"),
            false => String::new(),
        };
        self.report(
            Diagnostic::new(
                Code::RemoveNeedsDeletion,
                scope.path,
                at,
                format!(
                    "an entity leaves `{0}` only through one of its deletions: \
                     `list[identity].{example}()`{declare}",
                    list.text
                ),
            )
            .with_expected(format!("a deletion of `{entity}`"))
            .with_found("remove"),
        );
    }

    /// The deletion `name` of `entity`, or `E0228`.
    fn deletion(
        &mut self,
        scope: &Scope<'_>,
        entity: &str,
        name: &Name,
    ) -> Option<(&'a str, &'a Action)> {
        let found = self.action_named(entity, &name.text);
        if let Some((path, action)) = found.filter(|(_, a)| a.kind == ActionKind::Delete) {
            return (!self.unsound.contains(path)).then_some((path, action));
        }
        if !self.unread_action(entity, &name.text) {
            let names = self.deletions(entity);
            self.report(
                Diagnostic::new(
                    Code::UnknownAction,
                    scope.path,
                    name.span,
                    format!("`{entity}` has no deletion `{}`", name.text),
                )
                .with_expected(format!("a deletion of `{entity}`"))
                .with_found(name.text.clone())
                .with_fix(suggestion(name, names)),
            );
        }
        None
    }

    /// Whether there is a file for `owner.name` that no action was read
    /// from: it has a report of its own.
    fn unread_action(&self, owner: &str, name: &str) -> bool {
        self.declared.get(owner).is_some_and(|d| {
            let stem = in_directory(directory(d.path), &action_stem(owner, name));
            self.stems.contains(&stem) && !self.siblings.contains_key(&stem)
        })
    }

    /// `of` without the item at `position` of its list `field`, as is written at
    /// `site`.
    fn without(
        &self,
        owner: &str,
        field: usize,
        position: usize,
        site: usize,
    ) -> impl Fn(Expr) -> Expr {
        let owner = owner.to_string();
        let read = self.field_of(Expr::Param(0), &owner, field);
        move |of| Expr::EntityWith {
            fields: vec![(
                field,
                Expr::ListRemoveAt {
                    of: Box::new(read.substitute(&|_| of.clone(), &let_)),
                    position: Box::new(let_(position)),
                    written: Places(vec![site]),
                },
            )],
            of: Box::new(of),
            entity: owner.clone(),
            written: Places::default(),
        }
    }

    /// `E0223` for the fields of a state that nothing gives.
    fn missing_of_state(
        &mut self,
        scope: &Scope<'_>,
        at: &Name,
        state: &StateCase,
        missing: &[String],
    ) {
        if missing.is_empty() {
            return;
        }
        let missing = missing.join(", ");
        self.report(
            Diagnostic::new(
                Code::MissingField,
                scope.path,
                at.span,
                format!(
                    "state `{0}` needs {missing}: `{0} {{ field := value }}`",
                    state.name.text
                ),
            )
            .with_expected(missing),
        );
    }

    fn action_named(&self, owner: &str, name: &str) -> Option<(&'a str, &'a Action)> {
        self.actions
            .iter()
            .copied()
            .find(|(_, a)| a.aggregate.text == owner && a.name.text == name)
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
        invariants: &'a [(Name, ValueExpr)],
        body: &'a [Statement],
    ) -> Option<Option<Vec<Stmt>>> {
        if !self.each_changes(scope, list) {
            return None;
        }
        let (owner, field, entity) = self.list_at(scope, list)?;
        let mut out = Vec::new();
        let Some(target) = self.target(cx, scope, let_types, list, &mut out) else {
            return Some(None);
        };
        let path = target.path;
        let decl = self.decl_of(&owner)?;
        let index = decl.fields.iter().position(|f| f.name.text == field)?;
        let own = scope.acting.as_ref()?.own.clone();
        let items = self.field_of(self.at_path(&own, &path), &owner, index);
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
        let acting = scope.acting.as_mut()?;
        acting.loops.push(Round {
            slot,
            path: inner.clone(),
        });
        let read = self.at_path(&acting.own, &inner);
        let names = (first, let_types);
        let from = name.span.start;
        let (kept, block) = self.rounds(scope, names, from, body, |c, scope, names| {
            // They read what is in scope at the loop, not the entity, which
            // the first round names (SPEC.md §7.19.7).
            scope.lets[slot].0 = "";
            let kept = c.loop_invariants(cx, scope, invariants);
            scope.lets[slot].0 = name.text.as_str();
            let block = c.block(cx, scope, names.0, names.1, None, body);
            names.0.remove(name.text.as_str());
            scope.lets[slot].0 = "";
            (kept, block)
        });
        if let Some(acting) = &mut scope.acting {
            acting.loops.pop();
        }
        Some(block.zip(kept).map(|(block, kept)| {
            let mut rounds = vec![Stmt::Let { slot, value: read }];
            rounds.extend(block);
            out.push(Stmt::For {
                slot: position,
                from: Expr::Int(0),
                to: Expr::Arith {
                    op: ArithOp::Sub,
                    dec: false,
                    left: Box::new(Expr::ListCount(Box::new(items))),
                    right: Box::new(Expr::Int(1)),
                    written: Written::default(),
                },
                invariants: kept,
                keeps: Vec::new(),
                written: scope.looped(name, slot),
                body: rounds,
            });
            out
        }))
    }

    /// Whether the entities a loop over `list` goes through are places a
    /// round can change: it is an owned list of the aggregate, not through
    /// an entity of a list that a loop around goes through.
    fn each_changes(&self, scope: &Scope<'_>, list: &ValueExpr) -> bool {
        let Some(root) = root(list) else {
            return false;
        };
        let own = root.text == OWN || self.round_of(scope, &root.text).is_some();
        let loops: Vec<_> = (scope.acting.iter())
            .flat_map(|a| &a.loops)
            .filter_map(|l| l.path.last())
            .map(|i| (i.owner.clone(), i.field))
            .collect();
        let mut place = list.ungrouped();
        let mut free = true;
        while let ValueExprKind::Field { of, .. } | ValueExprKind::Index { of, .. } = &place.kind {
            if let ValueExprKind::Index { of, .. } = &place.kind {
                free &= self.list_at(scope, of).is_some_and(|(owner, field, _)| {
                    let at = self
                        .decl_of(&owner)
                        .and_then(|d| d.fields.iter().position(|f| f.name.text == field));
                    at.is_some_and(|at| !loops.contains(&(owner, at)))
                });
            }
            place = of.ungrouped();
        }
        own && free
    }

    /// Checks a loop: `work` its invariants and its `body`, from `from` on in
    /// the file. What its rounds may change is known at the start of each and
    /// after them where it is known before the loop and at the end of
    /// every round (SPEC.md §7.61.3). Whether it is, the rounds say: they are
    /// read with all that is known before the loop, and where one leaves less,
    /// again with that, until what they start with is what they leave.
    pub(super) fn rounds<T>(
        &mut self,
        scope: &mut Scope<'a>,
        (first, let_types): (&mut HashMap<&'a str, Span>, &mut LetTypes),
        from: Position,
        body: &'a [Statement],
        mut work: impl FnMut(
            &mut Self,
            &mut Scope<'a>,
            (&mut HashMap<&'a str, Span>, &mut LetTypes),
        ) -> T,
    ) -> T {
        let mut start = scope.known.clone();
        self.before_rounds(scope, body);
        let sure = scope.here();
        // Read again with a loop around it, it leaves no more than it did.
        let this = (
            self.run_name.clone(),
            body.as_ptr() as usize,
            scope.lets.len(),
        );
        if let Some(left) = self.left_by_rounds.get(&this) {
            start.or(left);
        }
        start = sure.known.and_set(start);
        self.loops_around += 1;
        let made = loop {
            let again = (start != sure.known).then(|| {
                let (line, column) = (u32::MAX, u32::MAX);
                let end = Position { line, column };
                let tried = self.try_out(scope.path, Span { start: from, end });
                (tried, scope.clone(), first.clone(), let_types.len())
            });
            scope.known = start.clone();
            let made = work(self, scope, (first, let_types));
            let Some((tried, at, names, lets)) = again.filter(|_| !returns(body)) else {
                break made;
            };
            let mut left = start.clone();
            left.or(&scope.known);
            left = sure.known.and_set(left);
            if left == start {
                break made;
            }
            start = left;
            self.take_back(tried);
            *scope = at;
            *first = names;
            let_types.truncate(lets);
        };
        self.loops_around -= 1;
        match self.loops_around {
            0 => self.left_by_rounds.clear(),
            _ => drop(self.left_by_rounds.insert(this, start.clone())),
        }
        scope.go_on(sure);
        scope.known = start;
        made
    }

    /// Forgets what a round of a loop may change.
    fn before_rounds(&self, scope: &mut Scope<'_>, body: &'a [Statement]) {
        let mut lists: HashMap<&str, &ValueExpr> = HashMap::new();
        let mut changes: Vec<Change> = Vec::new();
        let mut called = false;
        each_statement(body, &mut |statement| {
            let mut part = |place: &ValueExpr| changes.extend(self.part(scope, &lists, place));
            match statement {
                Statement::ForList { name, list, .. } => {
                    lists.insert(&name.text, list);
                }
                Statement::Assign { place, .. } => part(place),
                Statement::AssignMany { places, .. } => places.iter().for_each(part),
                Statement::Do(ValueExpr {
                    kind: ValueExprKind::FieldCall { of, field, .. },
                    ..
                }) if matches!(field.text.as_str(), "append" | "remove")
                    && matches!(of.ungrouped().kind, ValueExprKind::Field { .. }) =>
                {
                    part(of)
                }
                // An action or a deletion, which may change all of it.
                Statement::Do(_) if scope.acting.is_some() => called = true,
                other => {
                    let place = steps::worked_on(other, self.identifies(scope.path))
                        .and_then(|name| scope.named(name));
                    if let Some((Slot::Let(slot), _)) = place {
                        // It holds something still, as after the line itself.
                        changes.push(match self.held_option(scope, other) {
                            Some(_) => Change::Held(slot),
                            None => Change::Name(slot),
                        });
                    }
                }
            }
        });
        for change in changes {
            match change {
                Change::Name(slot) => scope.known.forget(slot, &[]),
                Change::Held(slot) => scope.known.forget_held(slot),
                Change::Own(path, part) => {
                    let path: Vec<_> = path.iter().map(|(o, f)| (o.as_str(), *f)).collect();
                    changed(scope, &path, part)
                }
            }
        }
        if called {
            changed(scope, &[], None);
            if let Some(acting) = &mut scope.acting {
                acting.found.clear();
            }
        }
    }

    /// What a line that changes `place` changes: where `place` is of the
    /// entity of a loop inside the one asked of, `lists` has what that goes
    /// through.
    fn part(
        &self,
        scope: &Scope<'_>,
        lists: &HashMap<&str, &ValueExpr>,
        place: &ValueExpr,
    ) -> Option<Change> {
        let of_owner = |owner: &str, field: &str| {
            let decl = self.decl_of(owner)?;
            let at = |f: &Declared| f.name.text == field;
            let dimension = || decl.dimensions.iter().position(|d| d.name.text == field);
            (decl.fields.iter().position(at).map(Step::Field))
                .or_else(|| dimension().map(Step::Dimension))
        };
        match &place.ungrouped().kind {
            ValueExprKind::Name(name) if scope.named(name).is_none() => {
                self.part(scope, lists, lists.get(name.as_str())?)
            }
            ValueExprKind::Name(name) => {
                if let Some(round) = self.round_of(scope, name) {
                    let path = round.path.iter().map(|i| (i.owner.clone(), i.field));
                    return Some(Change::Own(path.collect(), None));
                }
                match scope.named(name)?.0 {
                    Slot::Let(_) if name == OWN => Some(Change::Own(Vec::new(), None)),
                    Slot::Let(slot) => Some(Change::Name(slot)),
                    Slot::Param(_) => None,
                }
            }
            ValueExprKind::Field { of, field } => {
                let change = self.part(scope, lists, of)?;
                let Change::Own(path, None) = change else {
                    return Some(change);
                };
                let owner = match path.last() {
                    None => scope.acting.as_ref()?.owner.clone(),
                    Some((owner, field)) => {
                        let list = &self.decl_of(owner)?.fields[*field].name.text;
                        self.field_entity(owner, list)?
                    }
                };
                Some(Change::Own(path, of_owner(&owner, &field.text)))
            }
            ValueExprKind::Index { of, .. } => self.part(scope, lists, of),
            _ => None,
        }
    }

    /// The end of a block: what was looked up in it is not known after it.
    pub(super) fn leave(scope: &mut Scope<'_>, before: Option<Acting>) {
        if let (Some(acting), Some(before)) = (scope.acting.as_mut(), before) {
            acting.found.retain(|f| before.found.contains(f));
        }
    }

    /// `recount()` where the aggregate has an action of that name: it is
    /// called on `self` (`E0228`).
    fn called_bare(&mut self, scope: &Scope<'_>, call: &ValueExpr) -> bool {
        let (Some(acting), ValueExprKind::Call { name, .. }) =
            (&scope.acting, &call.ungrouped().kind)
        else {
            return false;
        };
        if self.action_named(&acting.owner, &name.text).is_none() {
            return false;
        }
        let written = format!("{OWN}.{}", name.text);
        self.report(
            Diagnostic::new(
                Code::UnknownAction,
                scope.path,
                name.span,
                format!("an action of the aggregate is called on it: `{written}(...)`"),
            )
            .with_expected(written.clone())
            .with_found(name.text.clone())
            .with_fix(Some(Fix::replace(name.span, &written))),
        );
        true
    }

    /// `self.name(args)`, a call of an action (SPEC.md §7.13.3): its rules
    /// on the aggregate as it is now, then its body, then that the
    /// invariants hold.
    fn own_action_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        at: Span,
        name: &Name,
        args: &'a [ValueExpr],
    ) -> Option<Vec<Stmt>> {
        self.may_change(scope, at)?;
        let owner = scope.acting.as_ref()?.owner.clone();
        let callee = self.called_action(scope, &owner, name)?;
        if callee.1.params.len() != args.len() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    at,
                    format!(
                        "`{}` takes {} argument(s), but {} are given",
                        name.text,
                        callee.1.params.len(),
                        args.len()
                    ),
                )
                .with_expected(callee.1.params.len().to_string())
                .with_found(args.len().to_string()),
            );
            return None;
        }
        let first = self.called_at.is_none();
        if first {
            self.called_at = Some((scope.path, at));
        }
        let made = self.inlined(cx, scope, let_types, callee, args, at);
        if first {
            self.called_at = None;
        }
        made
    }

    /// The action `name` of `owner`, or `E0228`, or `E0243` for a deletion;
    /// `None` also for one with a report of its own.
    fn called_action(
        &mut self,
        scope: &Scope<'_>,
        owner: &str,
        name: &Name,
    ) -> Option<(&'a str, &'a Action)> {
        let found = self.action_named(owner, &name.text);
        let (code, message, fix) = match found {
            Some((path, action)) if action.kind == ActionKind::Change => {
                return (!self.unsound.contains(path)).then_some((path, action));
            }
            Some((_, action)) => (
                Code::ActionFormMismatch,
                format!(
                    "`{owner}.{}` {}; an action changes its `{owner}` by its actions",
                    name.text,
                    match action.kind {
                        ActionKind::New => "makes a new one",
                        _ => "deletes it, which a command does",
                    }
                ),
                None,
            ),
            None if self.unread_action(owner, &name.text) => return None,
            None => {
                let actions: Vec<&str> = (self.actions.iter())
                    .filter(|(_, a)| a.kind == ActionKind::Change && a.aggregate.text == owner)
                    .map(|(_, a)| a.name.text.as_str())
                    .collect();
                (
                    Code::UnknownAction,
                    format!("`{owner}` has no action `{}`", name.text),
                    suggestion(name, actions),
                )
            }
        };
        self.report(
            Diagnostic::new(code, scope.path, name.span, message)
                .with_expected(format!("an action of `{owner}`"))
                .with_found(name.text.clone())
                .with_fix(fix),
        );
        None
    }

    fn inlined(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        (path, callee): (&'a str, &'a Action),
        args: &'a [ValueExpr],
        at: Span,
    ) -> Option<Vec<Stmt>> {
        let mut out = Vec::new();
        let slots = self.arguments(cx, scope, let_types, callee, args, &mut out)?;
        let begins = self.site(at);
        let body = self.pasted(
            cx,
            scope,
            let_types,
            (path, callee),
            &slots,
            (at, Some(begins)),
        )?;
        let acting = scope.acting.as_ref()?;
        let rules = self.rules_kept(&acting.owner);
        if !rules.is_empty() {
            out.push(Stmt::Check {
                cond: Expr::Bool(true),
                need: self.need(
                    Needed::Begins {
                        of: acting.own.clone(),
                        call: begins,
                        action: path.to_string(),
                        args: slots.iter().map(|(slot, _)| *slot).collect(),
                    },
                    begins,
                ),
            });
        }
        out.extend(body);
        for round in &acting.loops {
            out.push(Stmt::Let {
                slot: round.slot,
                value: self.at_path(&acting.own, &round.path),
            });
        }
        // The invariants hold after every action (SPEC.md §7.13.5).
        let (own, owner) = (acting.own.clone(), acting.owner.clone());
        for (rule, of, cond) in rules {
            let site = self.site(at);
            let what = Needed::Kept {
                whole: own.clone(),
                call: begins,
                rule,
                of,
                after: callee.dotted_name(),
                declared: (path.to_string(), callee.name.span),
            };
            out.push(Stmt::Check {
                cond: self.holds_of(&own, &owner, cond),
                need: self.need(what, site),
            });
        }
        Some(out)
    }

    /// `holds`, on parameter 0, of `own`, an `owner`.
    fn holds_of(&self, own: &Expr, owner: &str, holds: Expr) -> Expr {
        Expr::Once {
            ty: self.whole(owner).erased(),
            of: Box::new(own.clone()),
            item: Box::new(holds),
        }
    }

    /// The invariants of `owner` and of the entities in it, at any depth:
    /// the name of each, whose it is, and that it holds of `owner`,
    /// parameter 0. An entity that would hold its own type is refused
    /// (SPEC.md §7.14.10), and is gone into once.
    fn rules_kept(&self, owner: &str) -> Vec<(String, String, Expr)> {
        self.rules_within(owner, &mut Vec::new())
    }

    /// `rules_kept`, inside the entities `around`, from the outermost.
    fn rules_within(&self, owner: &str, around: &mut Vec<String>) -> Vec<(String, String, Expr)> {
        let mut out: Vec<(String, String, Expr)> = (self.own_rules.get(owner).into_iter())
            .flatten()
            .map(|rule| {
                let holds = rule.expr.without_places();
                (rule.name.clone(), owner.to_string(), holds)
            })
            .collect();
        let Some(decl) = self.decl_of(owner) else {
            return out;
        };
        around.push(owner.to_string());
        for (field, declared) in decl.fields.iter().enumerate() {
            let entity = self.field_entity(owner, &declared.name.text);
            let Some(entity) = entity.filter(|entity| !around.contains(entity)) else {
                continue;
            };
            for (rule, of, holds) in self.rules_within(&entity, around) {
                let list = self.field_of(Expr::Param(0), owner, field);
                out.push((rule, of, Expr::of_every_entity(list, &entity, holds)));
            }
        }
        around.pop();
        out
    }

    /// Works `args` out for the parameters of `callee`, each in a slot of
    /// its own: those, and where each is written.
    fn arguments(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        callee: &'a Action,
        args: &'a [ValueExpr],
        out: &mut Vec<Stmt>,
    ) -> Option<Vec<(usize, usize)>> {
        let mut values = Vec::new();
        for (param, arg) in callee.params.iter().zip(args) {
            let ty = self.resolve(&param.ty)?;
            let site = self.site(arg.span);
            values.push(
                self.expr(cx, scope, arg, Expect::Type(&ty))
                    .expr
                    .map(|v| (ty, v, site)),
            );
        }
        let mut slots = Vec::new();
        for (ty, value, site) in values.into_iter().collect::<Option<Vec<_>>>()? {
            let slot = self.hidden_slot(scope, let_types, ty);
            out.push(Stmt::Let { slot, value });
            slots.push((slot, site));
        }
        Some(slots)
    }

    /// The body of `callee`, of what `scope` acts on, with its parameters
    /// in `slots`, where another body calls it.
    fn pasted(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        (path, callee): (&'a str, &'a Action),
        slots: &[(usize, usize)],
        (at, call): (Span, Option<usize>),
    ) -> Option<Vec<Stmt>> {
        // Its names are its own.
        let params: Vec<&'a str> = scope.params.iter().map(|(n, _)| *n).collect();
        let lets: Vec<&'a str> = scope.lets.iter().map(|(n, _)| *n).collect();
        scope.params.iter_mut().for_each(|(n, _)| *n = "");
        scope.lets.iter_mut().for_each(|(n, _)| *n = "");
        for ((slot, _), param) in slots.iter().zip(&callee.params) {
            scope.lets[*slot].0 = param.name.text.as_str();
        }
        if let Expr::Let(own) = scope.acting.as_ref()?.own {
            scope.lets[own].0 = OWN;
        }
        let around = std::mem::replace(&mut scope.path, path);
        // It is checked once, on its own (`bodies`), so it reads no more
        // here than there.
        scope.known.enter();
        let at_call = self.site(at);
        let first = self.sites.len();
        let first_let = scope.lets.len();
        self.within.push(callee.dotted_name());
        let around_stops = std::mem::take(&mut self.stopped);
        let block = self.whole_body(cx, scope, let_types, callee);
        self.pasted.push(Pasted {
            sites: first..self.sites.len(),
            lets: first_let..scope.lets.len(),
            at: at_call,
            arguments: slots.to_vec(),
            path: path.to_string(),
            called: (around.to_string(), at),
            via: self.within.clone(),
            call,
        });
        self.within.pop();
        for stopped in std::mem::replace(&mut self.stopped, around_stops) {
            scope.or(&stopped);
        }
        scope.path = around;
        for (at, name) in scope.params.iter_mut().zip(params) {
            at.0 = name;
        }
        scope.lets.iter_mut().for_each(|(n, _)| *n = "");
        for (at, name) in scope.lets.iter_mut().zip(lets) {
            at.0 = name;
        }
        scope.known.leave();
        block
    }

    /// The rules of `action`, then its body.
    fn whole_body(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut LetTypes,
        action: &'a Action,
    ) -> Option<Vec<Stmt>> {
        let mut rules = Vec::new();
        let mut said = Vec::new();
        for rule in &action.requires {
            let cond = self.rule(cx, scope, &rule.expr);
            said.extend(cond.clone());
            let site = self.site(rule.name.span);
            let need = self.need(Needed::Rule(rule.name.text.clone()), site);
            rules.push(cond.map(|cond| Stmt::Check { cond, need }));
        }
        self.told(scope, &said);
        let mut out = Vec::new();
        let mut first: HashMap<&'a str, Span> = action
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        // What a constructor gives (SPEC.md §7.57); nothing while that is
        // being worked out.
        let made = (self.constructors.iter())
            .position(|(_, a)| std::ptr::eq(*a, action))
            .and_then(|k| match &self.gives[k] {
                None if self.gives_known => Some(self.whole(&action.aggregate.text)),
                gives => gives.clone(),
            });
        let mut stops = false;
        each_statement(&action.body, &mut |s| {
            stops |= matches!(s, Statement::Stop(_))
        });
        let ended = stops.then(|| self.hidden_slot(scope, let_types, Ty::Bool));
        let body = self.block(
            cx,
            scope,
            &mut first,
            let_types,
            made.as_ref(),
            &action.body,
        );
        let body = body.map(|body| match ended {
            Some(ended) => read_to_the_end(body, ended),
            None => body,
        });
        let rules = rules.into_iter().collect::<Option<Vec<_>>>()?;
        out.extend(rules);
        out.extend(body?);
        Some(out)
    }

    /// The fields given in braces, each a field `declared` has, given once:
    /// the index of each with its value, in the order written.
    pub(super) fn given<'e>(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        of: &str,
        declared: &[Declared],
        complete: bool,
        fields: impl IntoIterator<Item = &'e (Name, ValueExpr)>,
    ) -> Vec<(usize, &'e ValueExpr)> {
        let mut seen: HashMap<&str, Span> = HashMap::new();
        let mut out = Vec::new();
        for (field, value) in fields {
            let at = declared.iter().position(|f| f.name.text == field.text);
            if let Some(first) = seen.get(field.text.as_str()) {
                self.report(
                    Diagnostic::new(
                        Code::ConflictingChange,
                        scope.path,
                        field.span,
                        format!("the field `{}` is given twice", field.text),
                    )
                    .with_found(field.text.clone())
                    .with_related(scope.path, *first, "first given here"),
                );
            } else if let Some(at) = at {
                out.push((at, value));
            } else if complete {
                self.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        scope.path,
                        field.span,
                        format!("{of} has no field `{}`", field.text),
                    )
                    .with_expected(format!("a field of {of}"))
                    .with_found(field.text.clone())
                    .with_fix(suggestion(
                        field,
                        declared.iter().map(|f| f.name.text.as_str()),
                    )),
                );
            }
            if seen.contains_key(field.text.as_str()) || at.is_none() {
                self.without_place(cx, scope, value);
            }
            seen.entry(&field.text).or_insert(field.span);
        }
        out
    }

    /// Whether `name { ... }`, with type arguments `args`, makes what the
    /// constructor being checked is of: the type it has then.
    pub(super) fn makes(&self, name: &Name, args: Option<&[TypeRef]>) -> Option<Ty> {
        let of = &self.making?.aggregate.text;
        match args {
            None if name.text == *of => Some(self.whole(of)),
            Some([arg]) if name.text == UNIDENTIFIED && arg.name.text == *of => {
                Some(Ty::Unidentified(of.clone()))
            }
            _ => None,
        }
    }

    /// `E0267` for a constructor that returns `Other { ... }`: whether
    /// `value` is one.
    pub(super) fn returns_another(&mut self, scope: &Scope<'_>, value: &ValueExpr) -> bool {
        let (Some(action), ValueExprKind::Record { name, args, .. }) =
            (self.making, &value.ungrouped().kind)
        else {
            return false;
        };
        let of = action.aggregate.text.as_str();
        let (at, expected, message) = match args.as_deref() {
            None if name.text != of => (
                name,
                of,
                format!(
                    "a constructor of `{of}` returns a `{of}`, not a `{}`",
                    name.text
                ),
            ),
            Some([arg]) if arg.name.text != of => (
                &arg.name,
                of,
                format!(
                    "a constructor of `{of}` returns a `{of}`, not a `{}`",
                    arg.name.text
                ),
            ),
            Some(_) if name.text != UNIDENTIFIED => (
                name,
                UNIDENTIFIED,
                format!(
                    "a constructor of `{of}` returns a `{of}` or an `Unidentified<{of}>`, not a \
                     `{}<...>`",
                    name.text
                ),
            ),
            _ => return false,
        };
        self.report(
            Diagnostic::new(Code::ConstructorReturn, scope.path, at.span, message)
                .with_expected(expected)
                .with_found(at.text.clone())
                .with_fix(Some(Fix::replace(at.span, expected))),
        );
        true
    }

    /// `E0267` in place of the reports since `before`, those of the returned
    /// `value`, when it gives the constructor's aggregate with its identity
    /// where another return leaves it to a store, or the other way round.
    pub(super) fn returns_both(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
        before: usize,
    ) {
        let Some(action) = self.making.filter(|_| self.out.len() > before) else {
            return;
        };
        let saved = self.save();
        let ty = self.infer(cx, scope, value, true).ty;
        let clean = self.out.len() == saved.added.out;
        self.restore(saved);
        let Some(ty) = ty.filter(|ty| clean && self.gives_owner(action, ty)) else {
            return;
        };
        self.out.truncate(before);
        let at = match &value.ungrouped().kind {
            ValueExprKind::Record { name, .. } => name.span,
            _ => value.span,
        };
        self.report(
            Diagnostic::new(
                Code::ConstructorReturn,
                scope.path,
                at,
                "every return of a constructor gives the same type: all of them \
                 `Unidentified<...>` or none",
            )
            .with_found(super::ty_text(&ty)),
        );
    }

    /// `Order { ... }` or `Unidentified<Order> { ... }` in a constructor
    /// (SPEC.md §7.25.1, §7.34.2).
    pub(super) fn new_entity(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        fields: &[(Name, ValueExpr)],
    ) -> Option<Expr> {
        let action = self.making?;
        let of = action.aggregate.text.as_str();
        let decl = self.decl_of(of)?;
        let (start, fields): (Vec<_>, Vec<_>) = (fields.iter())
            .partition(|(n, _)| decl.dimensions.iter().any(|d| d.name.text == n.text));
        // Without an identity, which a store gives (SPEC.md §7.34.2).
        let mut left_out = None;
        if name.text == UNIDENTIFIED {
            let identity = (decl.kind == DeclKind::Aggregate)
                .then(|| decl.fields.iter().position(|f| f.identity.is_some()))
                .flatten();
            if identity.is_none() {
                self.report(
                    Diagnostic::new(
                        Code::ConstructorReturn,
                        scope.path,
                        name.span,
                        format!(
                            "only an aggregate has an `Unidentified<...>`, which a store gives its \
                             identity; `{of}` is made with its identity: `return {of} {{ ... }}`"
                        ),
                    )
                    .with_expected(of)
                    .with_found(format!("Unidentified<{of}>")),
                );
            }
            left_out = identity;
        }
        let text = format!("`{of}`");
        let given = self.given(
            cx,
            scope,
            &text,
            &decl.fields,
            !decl.has_broken_members,
            fields.iter().copied(),
        );
        let mut missing = Vec::new();
        let mut held = Some(Vec::new());
        let mut written = vec![self.site(name.span); decl.fields.len()];
        for (k, value) in &given {
            written[*k] = self.site(value.span);
        }
        for (k, f) in decl.fields.iter().enumerate() {
            let ty = self.resolve(&f.ty).map(|ty| match f.identity {
                Some(_) => Ty::Identity {
                    entity: of.to_string(),
                    base: Box::new(ty),
                },
                None => ty,
            });
            let value = match given.iter().find(|(i, _)| *i == k) {
                Some(_) if left_out == Some(k) => {
                    let name = fields.iter().find(|(n, _)| n.text == f.name.text);
                    self.report(
                        Diagnostic::new(
                            Code::ConstructorReturn,
                            scope.path,
                            name.expect("given").0.span,
                            format!(
                                "an `Unidentified<{of}>` has no `{}`: a store gives it; to set \
                                 it here, `return {of} {{ ... }}`",
                                f.name.text
                            ),
                        )
                        .with_found(f.name.text.clone()),
                    );
                    None
                }
                Some((_, value)) => {
                    let typed = self.expr(cx, scope, value, Self::expect_of(&ty));
                    (ty.zip(typed.expr)).map(|(ty, e)| (value.span.start, ty, e))
                }
                None if left_out == Some(k) => ty.map(|ty| {
                    let none = Expr::None { of: ty.erased() };
                    (name.span.start, Ty::Option(Box::new(ty)), none)
                }),
                None => {
                    missing.push(format!("`{}`", f.name.text));
                    None
                }
            };
            held = held.zip(value).map(|(mut held, value)| {
                held.push(value);
                held
            });
        }
        let states = self.start(cx, scope, decl, &start, &mut missing);
        if !missing.is_empty() && !decl.has_broken_members {
            let missing = missing.join(", ");
            self.report(
                Diagnostic::new(
                    Code::MissingField,
                    scope.path,
                    name.span,
                    format!("a constructor sets every field; missing {missing}"),
                )
                .with_expected(missing),
            );
        }
        let (mut parts, states) = (held?, states?);
        let own = parts.len();
        let mut starts = Vec::new();
        for start in states {
            let from = parts.len() - own;
            match start {
                Start::State(state, held, Places(at)) => {
                    written.push(at[0]);
                    let at = Places(at[1..].to_vec());
                    starts.push((from..from + held.len(), Ok((state, at))));
                    parts.extend(held);
                }
                Start::Given {
                    value,
                    written: at,
                    cases,
                    site,
                } => {
                    written.push(at);
                    starts.push((from..from + 1, Err((value.1.clone(), cases, site))));
                    parts.push(value);
                }
            }
        }
        // Worked out in the order they are written.
        // The state that a value is, is read more than once.
        let in_turn = match starts.iter().any(|(_, start)| start.is_err()) {
            true => Expr::each_once,
            false => Expr::in_turn,
        };
        Some(in_turn(parts, |mut fields: Vec<Expr>| {
            let held = fields.split_off(own);
            Expr::Entity {
                entity: of.to_string(),
                fields,
                start: (starts.iter().enumerate())
                    .map(|(dim, (at, start))| self.started(of, decl, dim, start, &held[at.clone()]))
                    .collect(),
                written: Places(written),
            }
        }))
    }

    /// The state that dimension `dim` of a new `of` starts in: `start`, whose
    /// values are `held`. Where it is a value, the one of its cases that it is.
    fn started(
        &self,
        of: &str,
        decl: &Decl,
        dim: usize,
        start: &Result<(usize, Places), GivenStart>,
        held: &[Expr],
    ) -> Expr {
        let in_state = |state: usize, fields: Vec<Expr>, written: Places| Expr::State {
            entity: of.to_string(),
            dim,
            state,
            fields,
            written,
        };
        let (ty, cases, site) = match start {
            Ok((state, written)) => return in_state(*state, held.to_vec(), written.clone()),
            Err(given) => given,
        };
        let Ty::Choice(choice) = ty else {
            unreachable!("the state of a dimension")
        };
        let dimension = &decl.dimensions[dim];
        let choice = self.choice_index(choice);
        let value = &held[0];
        let is = |case: usize| Expr::IsCase {
            choice,
            case,
            of: Box::new(value.clone()),
        };
        let one = |case: usize| {
            let fields = self.fields_kept(ty, value, dimension, case);
            in_state(case, fields, Places::default())
        };
        let mut ways: Vec<(usize, Expr)> = cases.iter().map(|c| (*c, one(*c))).collect();
        // No run comes to the last one, which is asked.
        if let Some(site) = site {
            let (state, last) = ways.last().cloned().expect("a start state");
            let of = Box::new(last);
            ways.push((state, Expr::At { site: *site, of }));
        }
        by_which(ways, &is)
    }

    /// The states a new aggregate or entity starts in, one per dimension
    /// (SPEC.md §7.12.4), with their fields.
    fn start(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        decl: &'a Decl,
        start: &[&(Name, ValueExpr)],
        missing: &mut Vec<String>,
    ) -> Option<Vec<Start>> {
        let mut out: Vec<Option<Option<Start>>> = vec![None; decl.dimensions.len()];
        for (name, value) in start {
            let dim = (decl.dimensions.iter()).position(|d| d.name.text == name.text)?;
            if out[dim].is_some() {
                self.report(
                    Diagnostic::new(
                        Code::ConflictingChange,
                        scope.path,
                        name.span,
                        format!("the dimension `{}` is given twice", name.text),
                    )
                    .with_found(name.text.clone()),
                );
                continue;
            }
            out[dim] = Some(self.start_in(cx, scope, &decl.dimensions[dim], value));
        }
        for (dimension, given) in decl.dimensions.iter().zip(&out) {
            if given.is_none() {
                missing.push(format!(
                    "a start state for `{0}` (`{0} := {1}`)",
                    dimension.name.text,
                    example_state(dimension)
                ));
            }
        }
        out.into_iter().map(Option::flatten).collect()
    }

    fn start_in(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        dimension: &'a Dimension,
        value: &ValueExpr,
    ) -> Option<Start> {
        let starts: Vec<usize> = (0..dimension.states.len())
            .filter(|s| dimension.states[*s].start.is_some())
            .collect();
        let Some((named, fields)) = super::state_written(value.ungrouped()) else {
            let ty = self.state_of(dimension)?;
            let given = self
                .expr(cx, scope, value, Self::expect_of(&Some(ty.clone())))
                .expr?;
            let left = self.may_be(scope, &given, dimension.states.len());
            let cases: Vec<usize> = (left.iter().copied())
                .filter(|s| starts.contains(s))
                .collect();
            if cases.is_empty() {
                self.not_a_start(
                    scope,
                    dimension,
                    &starts,
                    (&names_of(dimension, &left), value.span),
                );
                return None;
            }
            let site = (cases.len() < left.len()).then(|| self.site(value.span));
            if let Some(site) = site {
                self.start_sites.push((site, dimension.name.text.clone()));
            }
            return Some(Start::Given {
                value: (value.span.start, ty, given),
                written: self.site(value.span),
                cases,
                site,
            });
        };
        self.means_a_state(scope, &named);
        let at = self.state_indices(scope, dimension, [&named])?[0];
        let state = &dimension.states[at];
        if state.start.is_none() && !starts.is_empty() {
            self.not_a_start(scope, dimension, &starts, (&named.text, named.span));
            return None;
        }
        let given = self.given(cx, scope, &state_text(state), &state.fields, true, fields);
        let mut missing = Vec::new();
        let mut held = Some(Vec::new());
        let mut written = vec![self.site(named.span); state.fields.len() + 1];
        for (k, value) in &given {
            written[*k + 1] = self.site(value.span);
        }
        for (k, f) in state.fields.iter().enumerate() {
            let ty = self.resolve(&f.ty);
            let value = match given.iter().find(|(i, _)| *i == k) {
                Some((_, value)) => {
                    let typed = self.expr(cx, scope, value, Self::expect_of(&ty));
                    (ty.zip(typed.expr)).map(|(ty, e)| (value.span.start, ty, e))
                }
                None => {
                    missing.push(format!("`{}`", f.name.text));
                    None
                }
            };
            held = held.zip(value).map(|(mut held, value)| {
                held.push(value);
                held
            });
        }
        self.missing_of_state(scope, &named, state, &missing);
        Some(Start::State(at, held?, Places(written)))
    }

    /// `E0291`: `dimension` is given `found`, which is none of `starts`.
    fn not_a_start(
        &mut self,
        scope: &Scope<'_>,
        dimension: &Dimension,
        starts: &[usize],
        (found, span): (&str, Span),
    ) {
        let starts: Vec<String> = (starts.iter())
            .map(|s| format!("`{}`", dimension.states[*s].name.text))
            .collect();
        let starts = starts.join(" or ");
        self.report(
            Diagnostic::new(
                Code::NotAStartState,
                scope.path,
                span,
                format!(
                    "`{found}` is not a `start` state of `{}`; it may start in {starts}",
                    dimension.name.text
                ),
            )
            .with_expected(starts)
            .with_found(found),
        );
    }

    /// A constructor returns on every way through its body, always a value
    /// or always an `Unidentified<...>` of its type (`E0267`, SPEC.md
    /// §7.57).
    fn returns_made(&mut self, path: &str, action: &Action) {
        let ty = &action.aggregate.text;
        if !Statement::block_returns(&action.body) {
            // Its last `if` is where a way through it goes on.
            let at = match action.body.last() {
                Some(Statement::If { span, .. } | Statement::When { span, .. }) => *span,
                _ => action.name.span,
            };
            self.report(
                Diagnostic::new(
                    Code::ConstructorReturn,
                    path,
                    at,
                    format!(
                        "a constructor returns on every way through its body: end it, or give \
                         its last `if` an `else` that ends, with `return {ty} {{ ... }}`"
                    ),
                )
                .with_expected(format!("return {ty} {{ ... }}")),
            );
        }
    }

    /// An action, a constructor or a deletion as a function.
    pub(super) fn body_of(
        &mut self,
        cx: &Cx<'_, 'a>,
        path: &'a str,
        action: &'a Action,
    ) -> Option<RunFunction> {
        let owner = action.aggregate.text.as_str();
        let creates = action.kind == ActionKind::New;
        if creates {
            self.returns_made(path, action);
        }
        self.making = creates.then_some(action);
        let whole = self.whole(owner);
        let mut params: Vec<(&'a str, Option<Ty>)> = Vec::new();
        if !creates {
            params.push(("", Some(whole.clone())));
        }
        for p in &action.params {
            params.push((p.name.text.as_str(), self.resolve(&p.ty)));
        }
        let mut scope = Scope {
            path,
            names: match action.kind {
                ActionKind::New => "a parameter or `let` of this constructor",
                ActionKind::Delete => "a parameter or `let` of this deletion",
                _ => "a parameter or `let` of this action",
            },
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: Known::default(),
            tried: HashMap::new(),
            fields: None,
            acting: None,
            functions: Vec::new(),
        };
        let mut let_types = Vec::new();
        let mut body = Vec::new();
        self.sites.clear();
        self.refine_sites.clear();
        self.start_sites.clear();
        self.pasted.clear();
        self.run_name = Some(format!("{owner}.{}.body", action.name.text));
        if !creates {
            let slot = self.hidden_slot(&mut scope, &mut let_types, whole.clone());
            scope.lets[slot].0 = OWN;
            scope.vars.insert(slot);
            scope.acting = Some(Acting::of(let_(slot), owner));
            if let Some(acting) = &mut scope.acting {
                acting.ends = action.kind == ActionKind::Delete;
            }
            body.push(Stmt::Let {
                slot,
                value: Expr::Param(0),
            });
        }
        let made = self.whole_body(cx, &mut scope, &mut let_types, action);
        self.run_name = None;
        self.making = None;
        body.extend(made?);
        if !creates {
            body.push(Stmt::Return(let_(0)));
        }
        let mut body = with_look_ups(body, &self.pasted, &self.start_sites);
        if action.kind == ActionKind::Change {
            let rules: Vec<LoopInvariant> = (self.rules_kept(owner).into_iter())
                .map(|(rule, of, holds)| LoopInvariant {
                    name: format!("{of}.{rule}"),
                    expr: self.holds_of(&let_(0), owner, holds),
                    site: 0,
                })
                .collect();
            may_keep(&mut body, &rules);
        }
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        // A constructor may leave the identity to a store (SPEC.md §7.34.2).
        let result = (self.constructors.iter())
            .position(|(_, a)| std::ptr::eq(*a, action))
            .and_then(|k| self.gives[k].clone())
            .unwrap_or(whole);
        Some(RunFunction {
            name: match creates {
                true => action.dotted_name(),
                false => action.name.text.clone(),
            },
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
            result: result.erased(),
            requires: Vec::new(),
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body,
            commits: Vec::new(),
            fails: Vec::new(),
            pasted: std::mem::take(&mut self.pasted),
            read_names: Default::default(),
            declared: None,
            role: match creates {
                true => Role::Makes(owner.to_string()),
                false => Role::Plain,
            },
            refined: Refined {
                params: scope
                    .params
                    .iter()
                    .filter_map(|(_, ty)| ty.clone())
                    .collect(),
                result: Some(result),
                lets: let_types,
                sites: std::mem::take(&mut self.refine_sites),
                ensures: Vec::new(),
                new: Vec::new(),
                given: Vec::new(),
                as_written: None,
            },
        })
    }

    /// For an aggregate or an entity without a constructor: one for every
    /// state it may start in, given every field, those of the state too.
    fn starts(&self, owner: &str, decl: &Decl, path: &str) -> Vec<RunFunction> {
        let whole = self.whole(owner);
        // Every way to start: the state of each dimension, and its fields.
        let mut starts: Vec<Vec<(usize, &[Declared])>> = vec![Vec::new()];
        for d in &decl.dimensions {
            let states = (d.states.iter().enumerate()).filter(|(_, s)| s.start.is_some());
            starts = states
                .flat_map(|(at, state)| {
                    starts.iter().map(move |before| {
                        let mut next = before.clone();
                        next.push((at, state.fields.as_slice()));
                        next
                    })
                })
                .collect();
        }
        let made = |start: Vec<(usize, &[Declared])>| {
            // A field of a state is named with its dimension: two may have one
            // of the same name.
            let mut given: Vec<(String, &TypeRef)> = (decl.fields.iter())
                .map(|f| (f.name.text.clone(), &f.ty))
                .collect();
            for (d, (_, fields)) in decl.dimensions.iter().zip(&start) {
                let named = fields
                    .iter()
                    .map(|f| (format!("{}.{}", d.name.text, f.name.text), &f.ty));
                given.extend(named);
            }
            let types =
                (given.iter().map(|(_, ty)| self.resolve(ty))).collect::<Option<Vec<_>>>()?;
            let params: Vec<Field> = (given.into_iter().zip(&types))
                .map(|((name, _), ty)| Field {
                    name,
                    ty: ty.erased(),
                })
                .collect();
            let mut each = (0..params.len()).map(Expr::Param);
            Some(RunFunction {
                name: String::new(),
                params,
                result: whole.erased(),
                requires: Vec::new(),
                path: path.to_string(),
                sites: Vec::new(),
                let_types: Vec::new(),
                body: vec![Stmt::Return(Expr::Entity {
                    entity: owner.to_string(),
                    fields: each.by_ref().take(decl.fields.len()).collect(),
                    start: (start.iter().enumerate())
                        .map(|(dim, (state, fields))| Expr::State {
                            entity: owner.to_string(),
                            dim,
                            state: *state,
                            fields: each.by_ref().take(fields.len()).collect(),
                            written: Places::default(),
                        })
                        .collect(),
                    written: Places::default(),
                })],
                commits: Vec::new(),
                fails: Vec::new(),
                pasted: Vec::new(),
                read_names: Default::default(),
                declared: None,
                role: Role::Makes(owner.to_string()),
                refined: Refined {
                    params: types,
                    result: Some(whole.clone()),
                    ..Refined::default()
                },
            })
        };
        starts.into_iter().filter_map(made).collect()
    }

    /// The invariants of the aggregate or entity `owner`.
    fn rules_of(
        &mut self,
        cx: &Cx<'_, 'a>,
        owner: &'a str,
        path: &'a str,
        decl: &'a Decl,
    ) -> Vec<OwnRule> {
        let mut out = Vec::new();
        let scope = Scope {
            path,
            names: "a field of this aggregate",
            params: vec![("", Some(self.whole(owner)))],
            lets: Vec::new(),
            vars: HashSet::new(),
            known: Known::default(),
            tried: HashMap::new(),
            fields: Some(owner),
            acting: Some(Acting::of(Expr::Param(0), owner)),
            functions: Vec::new(),
        };
        for invariant in &decl.invariants {
            self.run_name = Some(format!("{owner}.{}.rule", invariant.name.text));
            self.sites.clear();
            self.refine_sites.clear();
            let before = self.out.len();
            let expr = self.rule(cx, &scope, &invariant.expr);
            self.run_name = None;
            if expr.is_none() {
                self.unread(before, path, &invariant.name);
            }
            if let Some(e) = expr {
                out.push(OwnRule {
                    name: invariant.name.text.clone(),
                    data: false,
                    expr: e,
                    at: invariant.name.span,
                    path: path.to_string(),
                    sites: std::mem::take(&mut self.sites),
                    refine_sites: std::mem::take(&mut self.refine_sites),
                });
            }
        }
        out
    }

    /// The bodies of every aggregate's and entity's actions, and its
    /// invariants.
    pub(super) fn bodies(&mut self, cx: &Cx<'_, 'a>) {
        // An action calls what is checked before it, on its own: where that
        // is called, only what it does is read. One that fails is reported
        // once, and what calls it is not checked further.
        self.unsound = (self.actions.iter())
            .filter(|(_, a)| a.has_broken_members)
            .map(|(path, _)| *path)
            .collect();
        let mut callees: Vec<_> = (self.actions.iter().copied())
            .filter(|(_, a)| {
                let entity = self.decl_of(&a.aggregate.text);
                a.kind == ActionKind::Delete && entity.is_some_and(|d| d.kind == DeclKind::Entity)
            })
            .collect();
        callees.extend(self.callees_first());
        let mut owners: Vec<(&'a str, &'a str, &'a Decl)> = self
            .declared
            .iter()
            .filter(|(_, d)| matches!(d.decl.kind, DeclKind::Aggregate | DeclKind::Entity))
            .map(|(name, d)| (*name, d.path, d.decl))
            .collect();
        owners.sort_by_key(|(_, path, _)| *path);
        // The invariants first: they hold after every action, also one that
        // another calls.
        self.own_rules = (owners.iter())
            .map(|&(owner, path, decl)| (owner, self.rules_of(cx, owner, path, decl)))
            .collect();
        let deletions = (self.actions.iter().copied()).filter(|(_, a)| {
            let of = self.decl_of(&a.aggregate.text);
            a.kind == ActionKind::Delete && of.is_some_and(|d| d.kind == DeclKind::Aggregate)
        });
        callees.extend(deletions.collect::<Vec<_>>());
        let mut bodies: HashMap<&'a str, RunFunction> = HashMap::new();
        for (path, action) in callees {
            if self.unsound.contains(path) {
                continue;
            }
            let before = self.out.len();
            match self.body_of(cx, path, action) {
                Some(made) => {
                    bodies.insert(path, made);
                }
                None => {
                    self.unread(before, path, &action.name);
                    self.unsound.insert(path);
                }
            }
        }
        for (owner, path, decl) in owners {
            let lists = (0..decl.fields.len())
                .filter(|f| {
                    self.field_entity(owner, &decl.fields[*f].name.text)
                        .is_some()
                })
                .collect();
            let mut out = Bodies {
                owner: owner.to_string(),
                lists,
                creates: Vec::new(),
                drafts: Vec::new(),
                actions: Vec::new(),
                deletions: Vec::new(),
                invariants: self.own_rules.get(owner).cloned().unwrap_or_default(),
                starts: Vec::new(),
                places: Vec::new(),
                states: (decl.dimensions.iter())
                    .map(|d| {
                        let file = d.from.clone().unwrap_or_else(|| path.to_string());
                        (file, d.states.iter().map(|s| s.name.span).collect())
                    })
                    .collect(),
            };
            // Constructors are functions, made with the others.
            for (k, (path, create)) in self.constructors.iter().enumerate() {
                if create.aggregate.text != owner || self.unsound.contains(path) {
                    continue;
                }
                out.places.push((create.dotted_name(), create.name.span));
                match matches!(self.gives[k], Some(Ty::Unidentified(_))) {
                    true => out.drafts.push(self.instance_base + k),
                    false => out.creates.push(self.instance_base + k),
                }
            }
            let actions: Vec<(&'a str, &'a Action)> = self
                .actions
                .iter()
                .filter(|(path, a)| {
                    a.aggregate.text == owner
                        && a.kind != ActionKind::New
                        && !self.unsound.contains(path)
                })
                .copied()
                .collect();
            for (path, action) in actions {
                let Some(made) = bodies.remove(path) else {
                    continue;
                };
                out.places
                    .push((action.name.text.clone(), action.name.span));
                match action.kind {
                    ActionKind::Delete => out.deletions.push(made),
                    _ => out.actions.push(made),
                }
            }
            if out.creates.is_empty() && out.drafts.is_empty() {
                for (k, start) in self.starts(owner, decl, path).into_iter().enumerate() {
                    let name = format!("{owner} {}", k + 1);
                    let index = self.made_instance(name, start);
                    out.creates.push(index);
                }
            }
            self.bodies.push(out);
        }
    }
}

/// What a field of one name is in each of the few that `left` leaves: its
/// type without an `Option`, how it is read, and whether it is an option.
type Read = Vec<(Option<Ty>, Option<(Expr, bool)>)>;

/// The one type that `read` has, and the value of it for each of `left`: an
/// option where one of them has no such field or has an option. `None`
/// where none has it, or two have it with different types.
fn one_type(left: &[usize], read: Read) -> Option<(Ty, Vec<(usize, Expr)>)> {
    let every = read.iter().all(|(_, r)| matches!(r, Some((_, false))));
    let inner = read.iter().find_map(|(ty, _)| ty.clone())?;
    let same = (read.iter()).all(|(ty, _)| ty.as_ref().is_none_or(|ty| *ty == inner));
    same.then_some(())?;
    let ty = match every {
        true => inner.clone(),
        false => Ty::Option(Box::new(inner.clone())),
    };
    let values = left.iter().zip(read).map(|(k, (_, r))| {
        let value = match r {
            None => Expr::None { of: inner.erased() },
            Some((e, option)) if every || option => e,
            Some((e, _)) => Expr::Some(Box::new(e)),
        };
        (*k, value)
    });
    // The first one says the type of the whole (Lean's `infer`), which
    // `none` does not.
    let (without, mut values): (Vec<_>, Vec<_>) =
        values.partition(|(_, value)| matches!(value, Expr::None { .. }));
    values.extend(without);
    Some((ty, values))
}

/// What `read` reads of `of`, of type `whole`, which is worked out once however often that is
/// ([`Expr::once`]).
fn read_once(
    whole: &Ty,
    of: Expr,
    read: impl FnOnce(&Expr) -> Option<(Ty, Expr)>,
) -> Option<(Ty, Expr)> {
    let mut ty = None;
    let read = Expr::once(whole, of, |of| {
        let (of_type, read) = read(of).unzip();
        ty = of_type;
        read.unwrap_or(Expr::Bool(false))
    });
    Some((ty?, read))
}

/// The value of the state `of` is in: one of `values`, by state.
fn by_state(of: &Expr, owner: &str, dim: usize, values: Vec<(usize, Expr)>) -> Expr {
    by_which(values, &|s| is_state(of, owner, dim, s))
}

/// The one of `values` for which `cond` holds.
fn by_which(values: Vec<(usize, Expr)>, cond: &dyn Fn(usize) -> Expr) -> Expr {
    let mut values = values.into_iter().rev();
    let (_, last) = values.next().expect("one of a few is left");
    values.fold(last, |rest, (k, value)| Expr::Choose {
        cond: Box::new(cond(k)),
        then: Box::new(value),
        otherwise: Box::new(rest),
    })
}
