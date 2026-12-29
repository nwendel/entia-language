//! Which of a few a place is (SPEC.md §7.61): an option is `none` or what it
//! holds, a choice one of its cases, a dimension one of its states, what
//! `try` gave what the call gives or one of its failures. `is` and `when`
//! ask it in one way, and what they tell is known where it holds.

use super::Expect;
use super::fitting::Way;
use super::holding::Asks;
use super::known::{Fact, Facts, Said, either, has, is_place, is_read, reads};
use super::{
    Added, Checker, Cx, Expr, IDENTITY_VALUE, Places, Scope, Signature, Stmt, Typed, by_identity,
    returns, ty_text,
};
use crate::core::Ty;
use crate::enumeration::case_value;
use crate::generics::type_text;
use crate::steps;
use entia_diagnostics::{Code, Diagnostic, OTHER, Span, written};
use entia_syntax::ast::{Name, Pattern, StateCase, ValueExpr, ValueExprKind, WhenArm};
use std::collections::{BTreeMap, HashMap};

/// What something can be one of. They have numbers, from 0, in the order
/// [`Checker::names_of`] gives.
enum Few {
    /// `none`, or a value of this type.
    Option(Ty),
    /// A case of this choice.
    Choice(String),
    /// A value of this enumeration, whose base this is.
    Enumeration(String, Ty),
    /// A state of dimension `dim` of the aggregate or entity `owner`.
    State { owner: String, dim: usize },
    /// What a `try` gave.
    Tried(Vec<(Ty, usize)>),
    /// None of a few, but a value of this type, of which a refinement is asked.
    Value(Ty),
}

/// What a name after `is` or in a `when` means of what is asked.
enum Named {
    /// The one of the few with this number.
    One(usize),
    /// What becomes one of a refinement in one of these ways, and keeps the rules
    /// it has to keep for that: all of it, or what it is where it is the one of
    /// the few with this number.
    Kept(Vec<(Option<usize>, Way)>),
}

impl Few {
    /// The type of [`Asked::of`].
    fn ty(&self) -> Ty {
        match self {
            Few::Option(inner) => Ty::Option(Box::new(inner.clone())),
            Few::Choice(name) => Ty::Choice(name.clone()),
            Few::Enumeration(_, base) => base.clone(),
            Few::State { .. } | Few::Tried(_) => Ty::Int,
            Few::Value(ty) => ty.clone(),
        }
    }
}

/// What an `is` or a `when` asks of.
struct Asked {
    few: Few,
    /// Its type with its refinements; `None` of a dimension and of what `try` gave.
    ty: Option<Ty>,
    /// How the run form reads it; of a dimension the number of its state,
    /// of what `try` gave its tag.
    of: Option<Expr>,
    /// How a report names it.
    text: String,
}

/// What is known of a place from what it was set to.
#[derive(Default)]
pub(super) struct Told {
    facts: Facts,
    /// The conditions in it, and what each says.
    kept: Vec<(Expr, Said)>,
}

impl Told {
    pub(super) fn extend(&mut self, other: Told) {
        self.facts.extend(other.facts);
        self.kept.extend(other.kept);
    }
}

/// What the option `of`, which holds something, holds, as far as that is
/// written in it.
fn held(of: &Expr) -> Expr {
    match of {
        Expr::Some(held) => (**held).clone(),
        Expr::Choose {
            cond,
            then,
            otherwise,
        } => match (&**then, &**otherwise) {
            (Expr::None { .. }, some) | (some, Expr::None { .. }) => held(some),
            (then, otherwise) => Expr::Choose {
                cond: cond.clone(),
                then: Box::new(held(then)),
                otherwise: Box::new(held(otherwise)),
            },
        },
        of => Expr::Held(Box::new(of.clone())),
    }
}

/// How a report names `of`.
fn called(of: &ValueExpr) -> String {
    match &of.ungrouped().kind {
        ValueExprKind::Name(name) if steps::is_made(name) => None,
        ValueExprKind::Name(name) => Some(name.clone()),
        ValueExprKind::Field { .. } => of.path_text(),
        _ => None,
    }
    .map_or_else(|| "this value".to_string(), |name| format!("`{name}`"))
}

/// The place `e` as it is written, for an example of a test of it.
pub(super) fn place_text(e: &ValueExpr) -> String {
    match &e.kind {
        ValueExprKind::Name(name) if !steps::is_made(name) => name.clone(),
        ValueExprKind::Field { of, field } => format!("{}.{}", place_text(of), field.text),
        ValueExprKind::Index { of, key } => format!("{}[{}]", place_text(of), place_text(key)),
        _ => "...".to_string(),
    }
}

fn pattern_text(pattern: &Pattern) -> String {
    match pattern {
        Pattern::None(_) => "none".to_string(),
        Pattern::Named(ty) => type_text(ty),
        Pattern::Constant { owner, name } => format!("{}.{}", owner.text, name.text),
    }
}

/// How a report says that a refinement is asked with an `if`.
fn ask_with_if(place: String, pattern: &Pattern) -> String {
    let written = pattern_text(pattern);
    format!(
        "whether something keeps the rules of `{written}` is asked with `if {place} is {written} \
         {{ ... }}`, since other rules may hold too"
    )
}

fn quoted<'n>(names: impl IntoIterator<Item = &'n String>) -> String {
    let names: Vec<String> = names.into_iter().map(|n| format!("`{n}`")).collect();
    names.join(", ")
}

fn equal(ty: Ty, left: Expr, right: Expr) -> Expr {
    Expr::Equal {
        ty,
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// The dimension whose state, as a value, a choice by `cond` between `then`
/// and `otherwise` is.
fn whole_state<'e>(cond: &'e Expr, then: &Expr, otherwise: &Expr) -> Option<&'e Expr> {
    let Expr::Equal { left, .. } = cond else {
        return None;
    };
    let is = matches!(**left, Expr::EntityState { .. })
        && matches!(then, Expr::Case { .. })
        && (matches!(otherwise, Expr::Case { .. }) || otherwise == &**left);
    is.then_some(left)
}

impl<'a> Checker<'a> {
    // ---- What is known -------------------------------------------------

    /// What `cond` says of the places it asks, where it is true and where
    /// it is false.
    pub(super) fn said(&self, scope: &Scope<'_>, cond: Option<&Expr>) -> Said {
        let count = |e: &Expr| match e {
            Expr::EntityState { entity, dim, .. } => {
                let decl = self.declared.get(entity.as_str())?.decl;
                Some(decl.dimensions[*dim].states.len())
            }
            Expr::IsCase { choice, .. } => {
                Some(self.choice_cases(self.choice_order[*choice]).len())
            }
            Expr::Let(slot) => scope.tried.get(slot).map(Vec::len),
            _ => None,
        };
        cond.map(|cond| scope.known.says(cond, &count, &|e| self.place(e)))
            .unwrap_or_default()
    }

    /// The rule `e` of a `requires`, an `ensures` or an `invariants`. It is read
    /// on its own, without what the others of its block say (SPEC.md §7.19.9).
    pub(super) fn rule(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> Option<Expr> {
        let around = std::mem::replace(&mut self.in_rule, true);
        let typed = self.expr(cx, scope, e, Expect::Type(&Ty::Bool));
        self.in_rule = around;
        typed.expr
    }

    /// `rules` all hold from here on. What one says may hang on another
    /// (`pay is Card implies n is not none`), whichever is first.
    pub(super) fn told<'e>(
        &self,
        scope: &mut Scope<'_>,
        rules: impl IntoIterator<Item = &'e Expr>,
    ) {
        let mut rules: Vec<&Expr> = rules.into_iter().collect();
        loop {
            let before = scope.known.clone();
            for rule in &rules {
                let said = self.said(scope, Some(rule));
                scope.known.tell(&said.yes);
            }
            if scope.known == before {
                return;
            }
            // Rules that each hang on the next one are all told in two rounds.
            rules.reverse();
        }
    }

    /// How a report says to ask `test` before what it is about: a rule says
    /// itself when it applies.
    pub(super) fn ask_first(&self, test: &str) -> String {
        match self.in_rule {
            true => {
                format!("as in `{test} implies ...` in this rule, which is read without the others")
            }
            false => format!("as in the block of `if {test} {{ ... }}`"),
        }
    }

    /// What a report that `e` is a `found` where an `expected` is needed adds,
    /// where it would be one if it were not `none`.
    pub(super) fn ask_whether_there(&self, e: &ValueExpr, expected: &str, found: &str) -> String {
        let held = (found.strip_prefix("`Option<")).and_then(|f| f.strip_suffix(">`"));
        let fits = |held: &str| expected.contains(&format!("`{held}`")) || expected == "a value";
        if !held.is_some_and(fits) {
            return String::new();
        }
        let first = self.ask_first(&format!("{} is not none", place_text(e)));
        format!("; it is read as what it holds where a test says that it is there, {first}")
    }

    /// `e` as what is known of it is kept under; `None` when nothing can be
    /// known of it.
    pub(super) fn place(&self, e: &Expr) -> Option<Expr> {
        let mut e = e.without_places().unfolded();
        self.one_way(&mut e);
        is_place(&e).then_some(e)
    }

    /// `e` with every field of a state read in one way, whatever states are
    /// left and however many of them have it: the field of the first state
    /// that has one of that name, as an option (`Some`) where it is read as
    /// one.
    fn one_way(&self, e: &mut Expr) {
        for child in e.children_mut() {
            self.one_way(child);
        }
        let one = match e {
            Expr::StateField {
                of,
                entity,
                dim,
                state,
                index,
            } => self.field_of_states(of, entity, *dim, (*state, *index)),
            // Not one that is an option itself: what holds that is read as this.
            Expr::Held(of) => match &**of {
                Expr::Some(held) if self.is_option_of_state(held) == Some(false) => {
                    Some((**held).clone())
                }
                _ => None,
            },
            // It is read in one way already: no option holds an option.
            Expr::Some(of) => match &**of {
                Expr::Some(held) if self.is_option_of_state(held).is_some() => Some((**of).clone()),
                _ => None,
            },
            Expr::Field { of, value, field } => match &**of {
                Expr::CaseOf { of, choice, .. } => self.field_of_cases(of, *choice, *value, *field),
                _ => None,
            },
            // The state a dimension is in as a value is that dimension.
            Expr::Choose {
                cond,
                then,
                otherwise,
            } if let Some(dimension) = whole_state(cond, then, otherwise) => {
                Some(dimension.clone())
            }
            // By the state or the case it is, as `by_which` makes it.
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => {
                let of_state = |e: &Expr| {
                    let e = match e {
                        Expr::Some(held) => held,
                        e => e,
                    };
                    match (&**cond, e) {
                        (Expr::IsCase { of, .. }, Expr::Field { of: held, .. }) => {
                            matches!(&**held, Expr::CaseOf { of: b, .. } if of == b)
                        }
                        (Expr::Equal { left, .. }, Expr::StateField { of: b, dim: d, .. }) => {
                            matches!(&**left, Expr::EntityState { of, dim, .. } if of == b && dim == d)
                        }
                        _ => false,
                    }
                };
                match (&**then, &**otherwise) {
                    (Expr::None { .. }, none @ Expr::None { .. }) => Some(none.clone()),
                    (Expr::None { .. }, e) | (e, Expr::None { .. }) if of_state(e) => {
                        Some(e.clone())
                    }
                    (a, b) if a == b && of_state(a) => Some(a.clone()),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(one) = one {
            *e = one;
        }
    }

    /// Whether `e`, a field of a state, is an option; `None` where it is none.
    fn is_option_of_state(&self, e: &Expr) -> Option<bool> {
        let read = match e {
            Expr::StateField {
                of,
                entity,
                dim,
                state,
                index,
            } => self.field_of_states(of, entity, *dim, (*state, *index)),
            Expr::Field { of, value, field } => match &**of {
                Expr::CaseOf { of, choice, .. } => self.field_of_cases(of, *choice, *value, *field),
                _ => None,
            },
            _ => None,
        };
        read.map(|read| matches!(read, Expr::Some(_)))
    }

    /// The field `field` of the value `value`, which is the case that `of`,
    /// of the choice `choice`, is, as [`Self::one_way`] reads it: the field of
    /// that name of the first case that has one.
    fn field_of_cases(&self, of: &Expr, choice: usize, value: usize, field: usize) -> Option<Expr> {
        let fields = |value: &str| Some(&self.declared.get(value)?.decl.fields);
        let field = fields(self.value_order.get(value)?)?.get(field)?;
        let cases = self.choice_cases(self.choice_order[choice]);
        let (case, value, at) = (cases.iter().enumerate()).find_map(|(case, ty)| {
            let Some(Ty::ValueRef(value)) = ty.as_ref().map(Ty::plain) else {
                return None;
            };
            let at = (fields(value)?.iter()).position(|f| f.name.text == field.name.text)?;
            Some((case, self.value_index(value), at))
        })?;
        let read = Expr::Field {
            of: Box::new(Expr::CaseOf {
                of: Box::new(of.clone()),
                choice,
                case,
            }),
            value,
            field: at,
        };
        Some(match self.resolve(&field.ty) {
            Some(Ty::Option(_)) => Expr::Some(Box::new(read)),
            _ => read,
        })
    }

    /// The field `at` (a state and the index in it) of the dimension `dim`
    /// of `of`, as [`Self::one_way`] reads it.
    fn field_of_states(
        &self,
        of: &Expr,
        entity: &str,
        dim: usize,
        at: (usize, usize),
    ) -> Option<Expr> {
        let states = &self.decl_of(entity)?.dimensions[dim].states;
        let field = &states[at.0].fields[at.1];
        let named = |s: &StateCase| (s.fields.iter()).position(|f| f.name.text == field.name.text);
        let (state, index) = (states.iter().enumerate()).find_map(|(s, d)| Some((s, named(d)?)))?;
        let read = Expr::StateField {
            of: Box::new(of.clone()),
            entity: entity.to_string(),
            dim,
            state,
            index,
        };
        Some(match self.resolve(&field.ty) {
            Some(Ty::Option(_)) => Expr::Some(Box::new(read)),
            _ => read,
        })
    }

    /// What the place `of`, of type `ty`, reads as where it is: an option
    /// that is known to hold something as that, a choice that is known to
    /// be of one case as that case. A state stays one of its `state`, whose
    /// states are no types; its fields are read by what is known.
    fn known_as(&self, scope: &Scope<'_>, mut ty: Ty, mut of: Expr) -> (Ty, Expr) {
        while !scope.known.is_empty()
            && matches!(ty.plain(), Ty::Option(_) | Ty::Choice(_))
            && let Some(one) = self.place(&of).and_then(|of| scope.known.one(&of))
        {
            (ty, of) = match ty.plain() {
                Ty::Option(inner) if one == 1 => ((**inner).clone(), Expr::Held(Box::new(of))),
                Ty::Choice(choice) if self.is_state(choice) => break,
                Ty::Choice(choice) => match self.choice_cases(choice).into_iter().nth(one) {
                    Some(Some(ty)) => {
                        let case = one;
                        let of = Box::new(of);
                        let choice = self.choice_index(choice);
                        (ty, Expr::CaseOf { of, choice, case })
                    }
                    _ => break,
                },
                _ => break,
            };
        }
        (ty, of)
    }

    /// The state that `typed` is known to be, where it is one: the type its
    /// fields are of, what it holds, and the type it has as a state.
    pub(super) fn state_held(&self, scope: &Scope<'_>, typed: &Typed) -> Option<(Ty, Expr, Ty)> {
        let (state, of) = (typed.ty.as_ref()?, typed.expr.as_ref()?);
        let Ty::Choice(choice) = state.plain() else {
            return None;
        };
        let case = scope
            .known
            .one(&self.place(of)?)
            .filter(|_| self.is_state(choice))?;
        let held = Expr::CaseOf {
            of: Box::new(of.clone()),
            choice: self.choice_index(choice),
            case,
        };
        let ty = self.choice_cases(choice).swap_remove(case)?;
        Some((ty, held, state.clone()))
    }

    /// `typed`, which reads a place, as what the place is known to be.
    pub(super) fn as_known(&self, scope: &Scope<'_>, typed: Typed) -> Typed {
        match typed {
            Typed {
                ty: Some(ty),
                expr: Some(of),
            } => {
                let (ty, of) = self.known_as(scope, ty, of);
                Typed::of(ty, Some(of))
            }
            typed => typed,
        }
    }

    /// The slot `slot` gets `value`: what was known of it is known no more,
    /// and what the value tells is.
    pub(super) fn put_in(&self, scope: &mut Scope<'_>, slot: usize, value: Option<&Expr>) {
        let told = value.map(|value| {
            let changed = |e: &Expr| reads(e, slot, &[]);
            self.tells(scope, &Expr::Let(slot), value, &changed)
        });
        scope.known.forget(slot, &[]);
        Self::set(scope, told.unwrap_or_default());
    }

    pub(super) fn set(scope: &mut Scope<'_>, told: Told) {
        for (place, said) in told.kept {
            scope.known.keep(place, said);
        }
        scope.known.tell(&told.facts);
    }

    /// Which of its `count` states `value` may be, as far as that is known here,
    /// by all that is: it takes nothing away from the expression (`asked_first`).
    pub(super) fn may_be(&self, scope: &Scope<'_>, value: &Expr, count: usize) -> Vec<usize> {
        let place = Expr::Let(scope.lets.len());
        let left = |scope: &Scope<'_>| {
            let told = self.tells(scope, &place, value, &|_| false);
            told.facts.into_iter().find(|f| f.of == place)
        };
        [
            scope.with(scope.known.all().clone()),
            scope.with(scope.known.clone()),
        ]
        .iter()
        .filter_map(left)
        .map(|f| f.left)
        .fold((0..count).collect(), |left: Vec<usize>, more| {
            match left.iter().any(|s| more.contains(s)) {
                true => left.into_iter().filter(|s| more.contains(s)).collect(),
                false => left,
            }
        })
    }

    /// What is known of `place` once it is set to `value`, which is worked out
    /// before (SPEC.md §7.61.3): which of its few it is, as far as the value
    /// says so where it is written, and the same of each part of it; what is
    /// known of the place it is a copy of; and what a condition says. `changed`
    /// says what gets another value with it.
    pub(super) fn tells(
        &self,
        scope: &Scope<'_>,
        place: &Expr,
        value: &Expr,
        changed: &dyn Fn(&Expr) -> bool,
    ) -> Told {
        let mut told = Told::default();
        let value = value.without_places().unfolded();
        self.tells_of(scope, place.clone(), &value, changed, &mut told);
        // What was asked of a place is asked of a copy of it in a name of its
        // own. Of any other place it is what it was set to.
        for fact in &mut told.facts {
            fact.set_only();
        }
        if matches!(place, Expr::Let(_))
            && let Some(from) = self.place(&value)
        {
            told.facts.extend(scope.known.copied(&from, place, changed));
        }
        told
    }

    fn tells_of(
        &self,
        scope: &Scope<'_>,
        place: Expr,
        value: &Expr,
        changed: &dyn Fn(&Expr) -> bool,
        told: &mut Told,
    ) {
        let Some(place) = self.place(&place) else {
            return;
        };
        let at = || Box::new(place.clone());
        let part = |place: Expr, value: &Expr, told: &mut Told| {
            self.tells_of(scope, place, value, changed, told);
        };
        // Either of two values.
        let or = |a: &Expr, b: &Expr, told: &mut Told| {
            let of = |value: &Expr| {
                let mut told = Told::default();
                self.tells_of(scope, place.clone(), value, changed, &mut told);
                told.facts
            };
            told.facts.extend(either(&of(a), &of(b)));
        };
        match value {
            Expr::None { .. } => told.facts.push(Fact::set(place, vec![0])),
            Expr::Some(of) => {
                told.facts.push(Fact::set(place.clone(), vec![1]));
                part(Expr::Held(at()), of, told);
            }
            Expr::Case { choice, case, of } => {
                told.facts.push(Fact::set(place.clone(), vec![*case]));
                let held = Expr::CaseOf {
                    of: at(),
                    choice: *choice,
                    case: *case,
                };
                part(held, of, told);
            }
            Expr::Record { value, fields, .. } => {
                for (field, of) in fields.iter().enumerate() {
                    let read = Expr::Field {
                        of: at(),
                        value: *value,
                        field,
                    };
                    part(read, of, told);
                }
            }
            Expr::With {
                base,
                value,
                fields,
                ..
            } => {
                let read = |field: usize| Expr::Field {
                    of: at(),
                    value: *value,
                    field,
                };
                let mut before = Told::default();
                part(place.clone(), base, &mut before);
                let others = |e: &Expr| !fields.iter().any(|(k, _)| has(e, &read(*k)));
                before.facts.retain(|f| others(&f.of));
                before.kept.retain(|(of, _)| others(of));
                told.facts.extend(before.facts);
                told.kept.extend(before.kept);
                for (field, of) in fields {
                    part(read(*field), of, told);
                }
            }
            Expr::Entity {
                entity,
                fields,
                start,
                ..
            } => {
                for (field, of) in fields.iter().enumerate() {
                    part(self.field_of(place.clone(), entity, field), of, told);
                }
                for (dim, start) in start.iter().enumerate() {
                    let dimension = Expr::EntityState {
                        of: at(),
                        entity: entity.clone(),
                        dim,
                    };
                    let Expr::State { state, fields, .. } = start else {
                        told.facts.push(Fact::set(dimension, start.states()));
                        continue;
                    };
                    told.facts.push(Fact::set(dimension, vec![*state]));
                    for (index, of) in fields.iter().enumerate() {
                        let read = Expr::StateField {
                            of: at(),
                            entity: entity.clone(),
                            dim,
                            state: *state,
                            index,
                        };
                        part(read, of, told);
                    }
                }
            }
            Expr::List { element, items, .. } => {
                for (position, of) in items.iter().enumerate() {
                    let item = Expr::ListAt {
                        element: element.clone(),
                        of: at(),
                        position: Box::new(Expr::Int(position as i64)),
                        written: Places::default(),
                    };
                    part(item, of, told);
                }
            }
            // Not the state of a dimension, which is read as one of a few.
            Expr::Choose {
                then, otherwise, ..
            } if self
                .place(value)
                .is_none_or(|e| matches!(e, Expr::Choose { .. })) =>
            {
                or(then, otherwise, told)
            }
            Expr::Else {
                of,
                otherwise,
                keep,
            } => {
                let held = held(of);
                match keep {
                    true => or(&Expr::Some(Box::new(held)), otherwise, told),
                    false => or(&held, otherwise, told),
                }
            }
            Expr::Held(of) if matches!(**of, Expr::Some(_) | Expr::Choose { .. }) => {
                part(place.clone(), &held(of), told);
            }
            value => {
                let said = self.said(scope, Some(value)).without(changed);
                // A test in a name of its own is what the name is made for.
                let said = match place {
                    Expr::Let(_) => said,
                    _ => said.set(),
                };
                if !said.is_empty() {
                    told.kept.push((place.clone(), said));
                }
                if let Some(from) = self.place(value) {
                    let copied = scope.known.copied(&from, &place, changed);
                    told.facts.extend(copied);
                }
            }
        }
    }

    /// The place that `e` is, as it reads there, with nothing reported;
    /// `None` when it is none.
    pub(super) fn place_of(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
    ) -> Option<(Ty, Expr)> {
        let (ty, of) = match &e.ungrouped().kind {
            ValueExprKind::Name(name) => match scope.named(name) {
                Some((place, ty)) => (ty?, place.expr()),
                None => {
                    let owner = scope.fields?;
                    let own = scope.acting.as_ref()?.own.clone();
                    self.part_of(scope, self.whole(owner), own, name)?
                }
            },
            ValueExprKind::Field { of, field } => {
                let (ty, of) = self.place_of(cx, scope, of)?;
                self.part_of(scope, ty, of, &field.text)?
            }
            ValueExprKind::Index { of, key } => {
                let (ty, of) = self.place_of(cx, scope, of)?;
                let (_, key) = self.place_of(cx, scope, key)?;
                let (entity, identity, _) = self.entities_by(&ty)?;
                let of = by_identity(&entity, identity, of, key);
                (Ty::EntityRef(entity), of)
            }
            ValueExprKind::Integer(digits) => (Ty::Int, Expr::Int(digits.parse().ok()?)),
            ValueExprKind::String(text) => (Ty::String, Expr::Text(text.clone())),
            ValueExprKind::Bool(value) => (Ty::Bool, Expr::Bool(*value)),
            ValueExprKind::Constant { owner, name } => {
                let name = self.constant_name(owner.as_ref(), name)?;
                self.call_of(cx.signatures.get(name.as_str())?, Vec::new())?
            }
            ValueExprKind::Call { name, args, .. } if scope.function(&name.text).is_none() => {
                let read: Vec<&ValueExpr> = args.iter().collect();
                let args = args.iter().map(|arg| self.place_of(cx, scope, arg));
                let args: Vec<_> = args.collect::<Option<_>>()?;
                let (mut several, _) = self.named_in(cx, scope.path, &name.text);
                if self.of_a_limit(scope, &name.text, &read) {
                    several = cx.overloads.get(name.text.as_str())?.clone();
                    several.sort_by_key(|key| !self.of_library(key));
                }
                (several.into_iter())
                    .find_map(|key| self.call_of(cx.signatures.get(key)?, args.clone()))?
            }
            _ => return None,
        };
        let (ty, of) = match self.limit_type(scope, e, &ty) {
            Some(asked) => {
                let made = (self.given_as_limit.iter()).find(|(f, t, _)| *f == ty && *t == asked);
                let (.., as_asked) = made?;
                (asked, as_asked.substitute(&|_| of.clone(), &Expr::Let))
            }
            None => (ty, of),
        };
        Some(self.known_as(scope, ty, of))
    }

    /// A call of a function with arguments of the very types it takes.
    fn call_of(&self, signature: &Signature, args: Vec<(Ty, Expr)>) -> Option<(Ty, Expr)> {
        let fits = signature.type_parameters.is_empty()
            && args.len() == signature.params.len()
            && (args.iter().zip(&signature.params))
                .all(|((ty, _), param)| Some(ty) == param.as_ref());
        fits.then_some(())?;
        let call = Expr::Call {
            function: signature.index,
            args: args.into_iter().map(|(_, arg)| arg).collect(),
            written: Places::default(),
        };
        Some((signature.result.clone()?, call))
    }

    /// The part `name` of `of`, of type `ty`.
    fn part_of(&self, scope: &Scope<'_>, ty: Ty, of: Expr, name: &str) -> Option<(Ty, Expr)> {
        if let Ty::Choice(choice) = ty.plain() {
            return self.case_field(scope, choice, of, name);
        }
        if let Ty::Identity { base, .. } = &ty {
            let known = self.identity_of_parameter(&ty).is_none();
            return (name == IDENTITY_VALUE && known).then(|| ((**base).clone(), of));
        }
        let (Ty::ValueRef(owner)
        | Ty::Aggregate(owner)
        | Ty::Unidentified(owner)
        | Ty::EntityRef(owner)) = ty.plain()
        else {
            return None;
        };
        let decl = self.declared.get(owner.as_str())?.decl;
        let value = matches!(ty.plain(), Ty::ValueRef(_));
        let Some(field) = decl.fields.iter().position(|f| f.name.text == name) else {
            return self.state_field(scope, owner, of, name);
        };
        let base = self.resolve(&decl.fields[field].ty)?;
        let read = match value {
            true => Expr::Field {
                of: Box::new(of),
                value: self.value_index(owner),
                field,
            },
            false => self.field_of(of, owner, field),
        };
        let ty = match decl.fields[field].identity {
            // An `Unidentified<...>` has no identity (SPEC.md §7.34.4).
            Some(_) if matches!(ty, Ty::Unidentified(_)) => return None,
            // An aggregate's identity reads as its `Identity` (SPEC.md
            // §7.33.2).
            Some(_) if !value => Ty::Identity {
                entity: owner.clone(),
                base: Box::new(base),
            },
            _ => base,
        };
        Some((ty, read))
    }

    /// `work`, which checks what is at `span`, by what was asked alone; where
    /// that is not accepted, also by what places were set to (SPEC.md §7.61.3).
    /// So a line that sets a place takes nothing away from those after it.
    pub(super) fn asked_first<T>(
        &mut self,
        scope: &Scope<'_>,
        span: Span,
        whole: impl Fn(&T) -> bool,
        mut work: impl FnMut(&mut Self, &Scope<'_>) -> T,
    ) -> T {
        let Some(asked) = scope.asked() else {
            return work(self, scope);
        };
        let tried = self.try_out(scope.path, span);
        let before = self.out.len();
        let result = work(self, &asked);
        if self.out.len() == before && whole(&result) {
            return result;
        }
        self.take_back(tried);
        work(self, scope)
    }

    /// What checking what is at `span` may add to the checker, to take it back.
    pub(super) fn try_out(&self, path: &str, span: Span) -> Tried<'a> {
        Tried {
            at: (path.to_string(), span),
            added: self.added(),
            sites: (self.sites.len(), self.refine_sites.len()),
            calls: self.command_calls.len(),
            pasted: self.pasted.len(),
            stopped: self.stopped.len(),
            returned: self.returned.clone(),
            unlisted: self.unlisted.clone(),
            asked: self.asked.clone(),
            noted: self.noted(path, span),
        }
    }

    pub(super) fn take_back(&mut self, tried: Tried<'a>) {
        self.without_added(tried.added);
        self.sites.truncate(tried.sites.0);
        self.refine_sites.truncate(tried.sites.1);
        self.read_names.retain(|site, _| *site < tried.sites.0);
        self.command_calls.truncate(tried.calls);
        self.pasted.truncate(tried.pasted);
        self.stopped.truncate(tried.stopped);
        self.returned = tried.returned;
        self.unlisted = tried.unlisted;
        self.asked = tried.asked;
        self.note_again(&tried.at.0, tried.at.1, tried.noted);
    }

    /// What is noted of the places in `span`: what each use there means.
    pub(super) fn noted(&self, path: &str, span: Span) -> Noted<'a> {
        let (from, to) = ends(path, span);
        let (first, last) = (used_at(&from), used_at(&to));
        Noted {
            choices: entries(&self.choices, &from, &to),
            limit_gives: entries(&self.limit_gives, &from, &to),
            limit_uses: entries(&self.limit_uses, &first, &last),
            decided: entries(&self.decided, &first, &last),
            no_places: entries(&self.no_places, &from, &to),
        }
    }

    /// Takes back what was noted of the places in `span` since `noted`.
    fn note_again(&mut self, path: &str, span: Span, noted: Noted<'a>) {
        let (from, to) = ends(path, span);
        let (first, last) = (used_at(&from), used_at(&to));
        put_back(&mut self.choices, &from, &to, noted.choices);
        put_back(&mut self.limit_gives, &from, &to, noted.limit_gives);
        put_back(&mut self.limit_uses, &first, &last, noted.limit_uses);
        put_back(&mut self.decided, &first, &last, noted.decided);
        put_back(&mut self.no_places, &from, &to, noted.no_places);
    }

    // ---- What is asked -------------------------------------------------

    /// The names of what it can be, in order.
    fn names_of(&self, few: &Few) -> Vec<String> {
        match few {
            Few::Option(inner) => vec!["none".to_string(), ty_text(inner)],
            Few::Choice(choice) => {
                let states = self.state_names(choice).into_iter().map(str::to_string);
                let cases = &self.declared[choice.as_str()].decl.cases;
                states.chain(cases.iter().map(type_text)).collect()
            }
            Few::Enumeration(name, _) => (self.enumeration_cases(name).unwrap_or(&[]).iter())
                .map(|c| format!("{name}.{}", c.name.text))
                .collect(),
            Few::State { owner, dim } => {
                let states = &self.declared[owner.as_str()].decl.dimensions[*dim].states;
                states.iter().map(|s| s.name.text.clone()).collect()
            }
            Few::Tried(cases) => cases.iter().map(|(ty, _)| ty_text(ty)).collect(),
            Few::Value(_) => Vec::new(),
        }
    }

    /// What the dimension that `of` names is, for the states `cases`:
    /// `None` when it names none, `Some(None)` when that was reported.
    fn asked_state(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        of: &ValueExpr,
        cases: &[&Pattern],
        quiet: bool,
    ) -> Option<Option<Asked>> {
        let states = (cases.iter()).all(|c| matches!(c, Pattern::Named(ty) if ty.args.is_none()));
        let of = of.ungrouped();
        let (owner, name) = match &of.kind {
            ValueExprKind::Name(name) if scope.named(name).is_none() => {
                let name = Name {
                    text: name.clone(),
                    span: of.span,
                };
                match (scope.fields, &scope.acting) {
                    (Some(owner), _) => (owner.to_string(), name),
                    (None, Some(acting))
                        if (self.decl_of(&acting.owner)).is_some_and(|d| {
                            d.dimensions.iter().any(|d| d.name.text == name.text)
                        }) =>
                    {
                        self.report(self.unknown_name(scope, &name));
                        return Some(None);
                    }
                    _ if states => {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownDimension,
                                scope.path,
                                of.span,
                                format!("unknown state dimension `{}`", name.text),
                            )
                            .with_expected("a state dimension")
                            .with_found(name.text),
                        );
                        return Some(None);
                    }
                    _ => return None,
                }
            }
            ValueExprKind::Field { of: inner, field } => {
                match self.peek(cx, scope, inner)?.plain().clone() {
                    Ty::EntityRef(owner) | Ty::Aggregate(owner) | Ty::Unidentified(owner) => {
                        (owner, field.clone())
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        let decl = self.decl_of(&owner)?;
        if !decl.dimensions.iter().any(|d| d.name.text == name.text)
            && (!states || self.peek(cx, scope, of).is_some())
        {
            return None;
        }
        let Some(dim) = self.dimension_index(scope, decl, &name) else {
            return Some(None);
        };
        let whole = match &of.kind {
            ValueExprKind::Field { of, .. } => self.infer(cx, scope, of, quiet).expr,
            _ => scope.acting.as_ref().map(|a| a.own.clone()),
        };
        Some(Some(Asked {
            of: whole.map(|of| Expr::EntityState {
                of: Box::new(of),
                entity: owner.clone(),
                dim,
            }),
            few: Few::State { owner, dim },
            ty: None,
            text: called(of),
        }))
    }

    /// Where `of` is a function and `cases` name a refinement: it is read as one of
    /// the function type that is refined, also one that has no type by itself, as a
    /// lambda and the name of a function, or else as what it is. `None` where it is
    /// not so.
    fn asked_function(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        of: &ValueExpr,
        cases: &[&Pattern],
        when: bool,
    ) -> Option<Option<Asked>> {
        let refined: Vec<Ty> = (cases.iter())
            .filter_map(|c| self.refinement_named(c))
            .collect();
        if when || refined.is_empty() {
            return None;
        }
        let of_function = refined.iter().find_map(|ty| match ty.plain() {
            Ty::Function { .. } => Some(ty.plain().clone()),
            _ => None,
        });
        // One that may be a case of what is refined is read as what it is.
        let ty = match (self.peek(cx, scope, of), of_function) {
            (None | Some(Ty::Function { .. }), Some(ty)) => ty,
            (Some(ty @ Ty::Function { .. }), None) => ty,
            _ => return None,
        };
        let of_type = self.check(cx, scope, of, &ty).expr;
        Some(of_type.map(|read| Asked {
            few: Few::Value(ty.clone()),
            ty: Some(ty),
            of: Some(read),
            text: called(of),
        }))
    }

    /// What `of` can be one of, or a report. `when`: a `when` asks it.
    fn asked(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        of: &ValueExpr,
        cases: &[&Pattern],
        when: bool,
        quiet: bool,
    ) -> Option<Asked> {
        if let Some(asked) = self.asked_function(cx, scope, of, cases, when) {
            return asked;
        }
        // A dimension of which a refinement is asked is read as the value it is.
        let kept = !when && cases.iter().any(|c| self.refinement_named(c).is_some());
        if !kept && let Some(asked) = self.asked_state(cx, scope, of, cases, quiet) {
            return asked;
        }
        let text = called(of);
        let name = match &of.ungrouped().kind {
            ValueExprKind::Name(name) => Some(name.as_str()),
            _ => None,
        };
        if let Some(tag) = name.and_then(|name| self.is_tried(scope, name)) {
            return Some(Asked {
                few: Few::Tried(scope.tried[&tag].clone()),
                ty: None,
                of: Some(Expr::Let(tag)),
                text,
            });
        }
        let typed = self.infer(cx, scope, of, quiet);
        let read = match typed.expr {
            // To ask is not to use it, as `crate::held` counts uses.
            Some(Expr::At { of, .. }) if name.is_some() => Some(*of),
            read => read,
        };
        let ty = typed.ty?;
        let few = match &ty {
            Ty::Option(inner) => Few::Option((**inner).clone()),
            Ty::Refined { name, base } if self.enumeration_cases(name).is_some() => {
                Few::Enumeration(name.clone(), (**base).clone())
            }
            ty => match ty.plain() {
                Ty::Choice(choice) => Few::Choice(choice.clone()),
                _ if !when && cases.iter().any(|c| self.refinement_named(c).is_some()) => {
                    Few::Value(ty.clone())
                }
                _ => {
                    self.not_a_few(scope, of, ty, read.as_ref(), cases, when);
                    return None;
                }
            },
        };
        Some(Asked {
            few,
            ty: Some(ty),
            of: read,
            text,
        })
    }

    /// A report that no field `field` is read of the choice `of`: which case
    /// it is is not known, or none of those it can be has one.
    pub(super) fn no_case_field(
        &mut self,
        scope: &Scope<'_>,
        (place, of): (&ValueExpr, &Expr),
        choice: &str,
        field: &Name,
    ) {
        let has = |case: &Ty| match case.plain() {
            Ty::ValueRef(value) => (self.declared.get(value.as_str()))
                .is_some_and(|d| d.decl.fields.iter().any(|f| f.name.text == field.text)),
            _ => false,
        };
        let cases = self.choice_cases(choice);
        let having = cases.iter().position(|case| case.as_ref().is_some_and(has));
        let left = self.place(of).and_then(|of| scope.known.left(&of));
        // Whether one that is left has it.
        let left = left.map(|left| left.iter().any(|k| cases[*k].as_ref().is_some_and(has)));
        let names = self.names_of(&Few::Choice(choice.to_string()));
        let name = &field.text;
        let case_or_state = match self.is_state(choice) {
            true => "state",
            false => "case",
        };
        let message = match (having, left) {
            (None, _) => format!("no {case_or_state} of `{choice}` has a field `{name}`"),
            (Some(_), Some(true)) => format!(
                "the {case_or_state}s of `{choice}` that this can be here have fields `{name}` of different \
                 types; ask which one it is first"
            ),
            (Some(case), Some(false)) => format!(
                "`{name}` is a field of the {case_or_state} `{}` of `{choice}`, which this is known not to be \
                 here",
                names[case]
            ),
            (Some(case), None) => format!(
                "`{name}` is a field of the {case_or_state} `{0}` of `{choice}`; it is read where a test \
                 says that it is of a {case_or_state} that has it, {1}",
                names[case],
                self.ask_first(&format!("{} is {}", place_text(place), names[case]))
            ),
        };
        self.report(
            Diagnostic::new(Code::UnknownField, scope.path, field.span, message)
                .with_expected("a field of the case it is known to be")
                .with_found(name.clone()),
        );
    }

    /// A report that something of type `ty` is not one of a few.
    fn not_a_few(
        &mut self,
        scope: &Scope<'_>,
        of: &ValueExpr,
        ty: &Ty,
        read: Option<&Expr>,
        cases: &[&Pattern],
        when: bool,
    ) {
        let text = called(of);
        let known = match read {
            Some(Expr::Held(_)) => format!(": here {text} is known to hold something"),
            Some(Expr::CaseOf { .. }) => format!(": here {text} is known to be that"),
            _ => String::new(),
        };
        let found = format!("`{}`{known}", ty_text(ty));
        if when {
            let kept = cases.iter().find(|c| self.refinement_named(c).is_some());
            let ask = kept.map_or_else(String::new, |c| {
                format!("; {}", ask_with_if(place_text(of), c))
            });
            self.report(
                Diagnostic::new(
                    Code::WhenNeedsChoice,
                    scope.path,
                    of.span,
                    format!(
                        "`when` asks which of a few something is: of a choice, an enumeration, \
                         an option or a state dimension; {text} has the type {found}{ask}"
                    ),
                )
                .with_expected("a choice, an enumeration, an option or a state dimension")
                .with_found(ty_text(ty)),
            );
            return;
        }
        let expected = match cases {
            [Pattern::None(_)] => "an option",
            _ => "a choice, an enumeration, an option or a state dimension",
        };
        let named = cases.iter().find_map(|c| match c {
            Pattern::Named(name) => Some((type_text(name), self.resolve(name))),
            _ => None,
        });
        let expected = match named {
            Some((name, None)) => format!("{expected}, and there is no type `{name}`"),
            Some((name, Some(_))) => format!(
                "{expected}, or a type after `is` that refines `{}`, which `{name}` does not",
                ty_text(ty)
            ),
            None => expected.to_string(),
        };
        self.type_mismatch(scope, of, &expected, &found);
    }

    /// The refinement that `pattern` names, where it names one.
    fn refinement_named(&self, pattern: &Pattern) -> Option<Ty> {
        let Pattern::Named(name) = pattern else {
            return None;
        };
        self.resolve(name)
            .filter(|ty| matches!(ty, Ty::Refined { .. }))
    }

    /// What `pattern` names of `asked` where it is a refinement that `asked`
    /// becomes where its rules hold, or else that some of the few it can be become:
    /// what a call takes of the same value (SPEC.md §7.61.1).
    fn kept_of(&self, asked: &Asked, pattern: &Pattern) -> Option<Named> {
        let asks = self.refinement_named(pattern)?;
        let parts: Vec<(usize, Ty)> = match &asked.few {
            Few::Option(inner) => vec![(1, inner.clone())],
            Few::Choice(choice) => (self.choice_cases(choice).into_iter().enumerate())
                .filter_map(|(k, ty)| Some((k, ty?)))
                .collect(),
            Few::Tried(cases) => (cases.iter().enumerate())
                .map(|(k, (ty, _))| (k, ty.clone()))
                .collect(),
            Few::Enumeration(..) | Few::State { .. } | Few::Value(_) => Vec::new(),
        };
        // One that is itself one of the few is that one.
        if parts.iter().any(|(_, ty)| *ty == asks) {
            return None;
        }
        let mut ways = Vec::new();
        if let Some(ty) = &asked.ty {
            if self.never_asked(ty, &asks) {
                return None;
            }
            ways.extend(self.way(ty, &asks).map(|way| (None, way)));
        }
        if ways.is_empty() {
            let each = parts.iter().map(|(k, ty)| (Some(*k), self.way(ty, &asks)));
            ways.extend(each.filter_map(|(k, way)| Some((k, way?))));
        }
        let asked = !ways.is_empty() && !ways.iter().any(|(_, way)| self.for_every_input(way));
        asked.then_some(Named::Kept(ways))
    }

    /// Whether what is a `ty` by its type is always one of the refinement `asks`,
    /// or is one of another refinement of the same base.
    fn never_asked(&self, ty: &Ty, asks: &Ty) -> bool {
        match self.way(ty, asks) {
            Some(way) => !self.proves(&way),
            None => super::siblings(ty, asks).is_some(),
        }
    }

    /// Whether something is to be proved of what a function gives for whatever it
    /// is given, which no run can ask.
    fn for_every_input(&self, way: &Way) -> bool {
        let such = |way: &Way| {
            matches!(
                way,
                Way::Remade {
                    found: Ty::Function { .. },
                    ..
                }
            ) && self.proves(way)
        };
        self.any_way(way, &such, &mut Vec::new())
    }

    /// A report that `asked`, a value of type `ty`, cannot be asked whether it
    /// is what `pattern` names.
    fn not_a_refinement_of(
        &mut self,
        scope: &Scope<'_>,
        asked: &Asked,
        ty: &Ty,
        pattern: &Pattern,
    ) {
        let (text, found) = (&asked.text, ty_text(ty));
        let written = pattern_text(pattern);
        let Some(Ty::Refined { base, .. }) = self.refinement_named(pattern) else {
            self.report(
                Diagnostic::new(
                    Code::NotACase,
                    scope.path,
                    pattern.span(),
                    format!(
                        "{text} has the type `{found}`, so `is` asks whether it keeps the rules of \
                         a type that refines `{found}`; `{written}` is no such type"
                    ),
                )
                .with_expected(format!("a type that refines `{found}`"))
                .with_found(written),
            );
            return;
        };
        let base = ty_text(&base);
        let target = self.refinement_named(pattern).expect("found above");
        let way = self.way(ty, &target);
        let message = if way.as_ref().is_some_and(|way| self.for_every_input(way)) {
            format!(
                "{text} has the type `{found}`; whether it is `{written}` hangs on what a function \
                 in it gives for everything it can be given, which no run can ask"
            )
        } else if way.is_some() {
            format!(
                "{text} has the type `{found}`, so it is always `{written}`: leave the test out"
            )
        } else if let Some(siblings) = super::siblings(ty, &target) {
            let shared = ty_text(&siblings.base);
            format!(
                "{text} has the type `{found}`, and `{written}` refines `{base}`: neither of the two \
                 refines the other, so they do not mix; to ask it on purpose, name the value with \
                 a `let` of the type `{shared}` first"
            )
        } else {
            format!(
                "{text} has the type `{found}`, and `{written}` refines `{base}`: `is` asks about \
                 the rules only, so the type must be one that fits `{base}`"
            )
        };
        self.report(
            Diagnostic::new(Code::TypeMismatch, scope.path, pattern.span(), message)
                .with_expected(format!("a type that refines `{found}`"))
                .with_found(written),
        );
    }

    /// The number of what `pattern` names of `asked`, or a report.
    fn which(&mut self, scope: &Scope<'_>, asked: &Asked, pattern: &Pattern) -> Option<usize> {
        let written = pattern_text(pattern);
        if let Few::Value(ty) = &asked.few {
            self.not_a_refinement_of(scope, asked, ty, pattern);
            return None;
        }
        if let (Some(ty), Some(asks)) = (&asked.ty, self.refinement_named(pattern))
            && !self.names_of(&asked.few).contains(&written)
            && self.never_asked(ty, &asks)
        {
            self.not_a_refinement_of(scope, asked, ty, pattern);
            return None;
        }
        if let (Few::State { owner, dim }, Pattern::Named(ty)) = (&asked.few, pattern)
            && ty.args.is_none()
        {
            // The name of a state, not of what else may have it.
            self.chose(scope.path, ty.name.span, &ty.name.text, "");
            let dimension = &self.decl_of(owner)?.dimensions[*dim];
            return Some(self.state_indices(scope, dimension, [&ty.name])?[0]);
        }
        let names = self.names_of(&asked.few);
        if let (Few::Choice(name), Pattern::Named(ty)) = (&asked.few, pattern)
            && let state = entia_diagnostics::written(&written)
            && self.state_names(name).contains(&state)
        {
            self.chose(scope.path, ty.name.span, &ty.name.text, "");
            return names.iter().position(|n| n == state);
        }
        if let Some(k) = names.iter().position(|n| *n == written) {
            return Some(k);
        }
        // In a function with type parameters `Item` is the type it stands
        // for (SPEC.md §7.22.5).
        if let Pattern::Named(ty) = pattern
            && let Some(ty) = self.resolve(ty)
            && let Some(k) = names.iter().position(|n| *n == ty_text(&ty))
        {
            return Some(k);
        }
        // A value with type parameters is named without its types when only
        // one is made from it.
        let mut made = (names.iter().enumerate())
            .filter(|(_, name)| {
                matches!(pattern, Pattern::Named(ty) if ty.args.is_none())
                    && self.generic_value(&written).is_some()
                    && (name.strip_prefix(&written)).is_some_and(|n| n.starts_with('<'))
            })
            .map(|(k, _)| k);
        let all = quoted(&names);
        let message = match (made.next(), made.next()) {
            (Some(k), None) => return Some(k),
            (Some(_), Some(_)) => {
                let text = &asked.text;
                format!("{text} can be more than one `{written}`; write its types: {all}")
            }
            (None, _) => match &asked.few {
                Few::Option(_) => format!(
                    "`{written}` is not what {} can be; an option is {}",
                    asked.text,
                    all.replace(", ", " or ")
                ),
                Few::Choice(name) => {
                    format!("`{written}` is not a case of `{name}`; its cases are {all}")
                }
                Few::Enumeration(name, _) => {
                    let hint = match pattern {
                        Pattern::Constant { .. } => "",
                        _ => "; a case is written with its enumeration's name",
                    };
                    format!("`{written}` is not a case of `{name}`{hint}; its cases are {all}")
                }
                Few::State { .. } => {
                    format!(
                        "`{written}` is not a state; {} has the states {all}",
                        asked.text
                    )
                }
                Few::Tried(_) => format!(
                    "`{written}` is not a case of this call; what it gives and can fail with: \
                     {all}"
                ),
                Few::Value(_) => unreachable!("reported above"),
            },
        };
        drop(made);
        // One that `is` could ask here, in a `when`.
        let message = match self.kept_of(asked, pattern) {
            Some(_) => {
                let place = asked.text.trim_matches('`').to_string();
                format!("{message}; {}", ask_with_if(place, pattern))
            }
            None => match self.refinement_named(pattern) {
                Some(Ty::Refined { base, .. }) => {
                    format!("{message}; `{written}` refines `{}`", ty_text(&base))
                }
                _ => message,
            },
        };
        self.report(
            Diagnostic::new(Code::NotACase, scope.path, pattern.span(), message)
                .with_expected(names.join(", "))
                .with_found(written),
        );
        None
    }

    /// What `cases` name after an `is` of `asked`, each once.
    fn all_named(
        &mut self,
        scope: &Scope<'_>,
        asked: &Asked,
        cases: &[Pattern],
    ) -> Option<Vec<Named>> {
        let mut numbers = vec![false; self.names_of(&asked.few).len()];
        let mut kept: Vec<Ty> = Vec::new();
        let mut found = Some(Vec::new());
        for pattern in cases {
            let one = match self.kept_of(asked, pattern) {
                Some(named) => {
                    let ty = self.refinement_named(pattern).expect("one that is kept");
                    match kept.contains(&ty) {
                        true => {
                            self.named_already(scope, pattern, "is");
                            None
                        }
                        false => {
                            kept.push(ty);
                            Some(named)
                        }
                    }
                }
                None => {
                    let one = std::slice::from_ref(pattern);
                    let number = self.whichever(scope, asked, one, &mut numbers, "is");
                    number.map(|ks| Named::One(ks[0]))
                }
            };
            found = found.zip(one).map(|(mut found, one)| {
                found.push(one);
                found
            });
        }
        found
    }

    fn named_already(&mut self, scope: &Scope<'_>, pattern: &Pattern, place: &str) {
        let written = pattern_text(pattern);
        self.report(
            Diagnostic::new(
                Code::NotACase,
                scope.path,
                pattern.span(),
                format!("`{written}` is named already in this `{place}`"),
            )
            .with_found(written),
        );
    }

    /// The numbers of what `cases` name of `asked`, each once; `named` says
    /// what was named before, and where.
    fn whichever(
        &mut self,
        scope: &Scope<'_>,
        asked: &Asked,
        cases: &[Pattern],
        named: &mut [bool],
        place: &str,
    ) -> Option<Vec<usize>> {
        let mut found = Some(Vec::new());
        for pattern in cases {
            let Some(k) = self.which(scope, asked, pattern) else {
                found = None;
                continue;
            };
            if std::mem::replace(&mut named[k], true) {
                self.named_already(scope, pattern, place);
                found = None;
                continue;
            }
            if let Some(found) = &mut found {
                found.push(k);
            }
        }
        found
    }

    /// Whether `of`, which `asked` reads, is number `k` of what it can be.
    fn is_number(&self, few: &Few, of: Expr, k: usize) -> Option<Expr> {
        Some(match few {
            Few::Option(_) => {
                let none = Expr::IsNone(Box::new(of));
                match k {
                    0 => none,
                    _ => Expr::Not(Box::new(none)),
                }
            }
            Few::Choice(choice) => Expr::IsCase {
                choice: self.choice_index(choice),
                case: k,
                of: Box::new(of),
            },
            Few::State { .. } | Few::Tried(_) => equal(Ty::Int, of, Expr::Int(k as i64)),
            Few::Enumeration(name, base) => {
                let value = &self.enumeration_cases(name)?[k].value;
                equal(base.erased(), of, case_value(base, value)?)
            }
            Few::Value(_) => return None,
        })
    }

    /// Whether `of`, which `asked` reads, is what `named` says.
    fn is_named(&mut self, few: &Few, of: &Expr, named: &Named) -> Option<Expr> {
        let ways = match named {
            Named::One(k) => return self.is_number(few, of.clone(), *k),
            Named::Kept(ways) => ways,
        };
        (ways.iter())
            .map(|(k, way)| match k {
                None => self.keeps(way, of.clone()),
                Some(k) => self.is_and_keeps(few, of, *k, way),
            })
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .reduce(|a, b| Expr::Or(Box::new(a), Box::new(b)))
    }

    /// Whether `of` keeps all it has to keep to become another as `way` says.
    fn keeps(&mut self, way: &Way, of: Expr) -> Option<Expr> {
        // A body that is read for every type makes no function.
        if self.witnessing.is_some() && self.remakes(way) {
            return None;
        }
        match self.proves(way) {
            true => self.holds(way, Asks::All, of),
            false => Some(Expr::Bool(true)),
        }
    }

    /// Whether `of` is number `k` of what it can be, and keeps what `way` asks.
    fn is_and_keeps(&mut self, few: &Few, of: &Expr, k: usize, way: &Way) -> Option<Expr> {
        let held = match few {
            Few::Option(_) => Expr::Held(Box::new(of.clone())),
            Few::Choice(choice) => Expr::CaseOf {
                of: Box::new(of.clone()),
                choice: self.choice_index(choice),
                case: k,
            },
            Few::Tried(cases) => Expr::Let(cases[k].1),
            Few::Enumeration(..) | Few::State { .. } | Few::Value(_) => return None,
        };
        let is = self.is_number(few, of.clone(), k)?;
        Some(match self.keeps(way, held)? {
            Expr::Bool(true) => is,
            keeps => Expr::And(Box::new(is), Box::new(keeps)),
        })
    }

    fn asks_one_of(&mut self, asked: &Asked, named: &[Named]) -> Option<Expr> {
        let of = asked.of.as_ref()?;
        let mut tests = None;
        let asks = Expr::once(&asked.few.ty(), of.clone(), |of| {
            tests = (named.iter())
                .map(|named| self.is_named(&asked.few, of, named))
                .collect::<Option<Vec<_>>>();
            (tests.iter().flatten().cloned())
                .reduce(|a, b| Expr::Or(Box::new(a), Box::new(b)))
                .unwrap_or(Expr::Bool(false))
        });
        tests.filter(|tests| !tests.is_empty()).map(|_| asks)
    }

    /// `of is A or B` (SPEC.md §7.61.1).
    pub(super) fn is_test(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        of: &ValueExpr,
        cases: &[Pattern],
        quiet: bool,
    ) -> Typed {
        let patterns: Vec<&Pattern> = cases.iter().collect();
        let test = self
            .asked(cx, scope, of, &patterns, false, quiet)
            .and_then(|asked| {
                let named = self.all_named(scope, &asked, cases)?;
                self.asks_one_of(&asked, &named)
            });
        Typed::of(Ty::Bool, test)
    }

    /// `when of { is A { ... } is B or C { ... } }` (SPEC.md §7.61.2): each
    /// it can be is named once, and in a block it is known to be one of
    /// those the block names.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn when(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        result: Option<&Ty>,
        span: Span,
        subject: &'a ValueExpr,
        arms: &'a [WhenArm],
    ) -> Option<Vec<Stmt>> {
        let patterns: Vec<&Pattern> = arms.iter().flat_map(|a| &a.cases).collect();
        // Where each it names is one of the few.
        let mut trial = scope.asked().is_some();
        let asks = |c: &mut Self, scope: &Scope<'_>| {
            let asked = c.asked(cx, scope, subject, &patterns, true, false);
            if let Some(asked) = asked.as_ref().filter(|_| std::mem::take(&mut trial)) {
                for pattern in &patterns {
                    c.which(scope, asked, pattern);
                }
            }
            asked
        };
        let mut asked = self.asked_first(scope, subject.span, Option::is_some, asks);
        let mut out = Vec::new();
        // The place it asks of, of which the blocks know which it is.
        let mut place = None;
        if let Some(asked) = &mut asked
            && let Some(of) = asked.of.take()
        {
            place = self.place(&of);
            // It is worked out once.
            asked.of = Some(match is_read(&of) {
                true => of,
                false => {
                    let ty = asked.few.ty();
                    let slot = scope.lets.len();
                    scope.lets.push(("", Some(ty.clone())));
                    let_types.push(Some(ty));
                    out.push(Stmt::Let { slot, value: of });
                    Expr::Let(slot)
                }
            });
        }
        let names = asked.as_ref().map(|a| self.names_of(&a.few));
        let names = names.unwrap_or_default();
        let mut named = vec![false; names.len()];
        let mut sound = asked.is_some();
        let before = scope.here();
        let mut ends = Vec::new();
        let mut blocks = Vec::new();
        for arm in arms {
            let ks = (asked.as_ref())
                .and_then(|a| self.whichever(scope, a, &arm.cases, &mut named, "when"));
            scope.go_on(before.clone());
            if let (Some(place), Some(ks)) = (&place, &ks)
                && !matches!(&asked, Some(a) if matches!(a.few, Few::Enumeration(..)))
            {
                scope.known.tell(&[Fact::told(place.clone(), ks.clone())]);
            }
            let block = self.block(cx, scope, first, let_types, result, &arm.body);
            if !returns(&arm.body) {
                ends.push(scope.here());
            }
            sound &= ks.is_some();
            blocks.push((ks.unwrap_or_default(), block));
        }
        scope.go_on(ends.pop().unwrap_or(before));
        ends.iter().for_each(|end| scope.or(end));
        let asked = asked?;
        let missing: Vec<&String> = (names.iter().zip(&named))
            .filter(|(_, named)| !**named)
            .map(|(name, _)| name)
            .collect();
        // Of two with one name, which.
        let which = |name: &&String| {
            let other = names
                .iter()
                .any(|n| n != *name && written(n) == written(name));
            match (other, name.ends_with(OTHER)) {
                (false, _) => format!("`{name}`"),
                (true, true) => format!("`{}` of the program", written(name)),
                (true, false) => format!("`{name}` of a library"),
            }
        };
        if sound && !missing.is_empty() {
            let every = match &asked.few {
                Few::Option(_) => "`none` and what it holds".to_string(),
                Few::Choice(name) | Few::Enumeration(name, _) => format!("every case of `{name}`"),
                Few::State { .. } => "every state".to_string(),
                Few::Tried(_) => "what the call gives and every value it can fail with".to_string(),
                Few::Value(_) => unreachable!("no `when` asks it"),
            };
            let text = &asked.text;
            self.report(
                Diagnostic::new(
                    Code::MissingCase,
                    scope.path,
                    span,
                    format!(
                        "this `when` on {text} must name {every}; missing: {}",
                        missing.iter().map(which).collect::<Vec<_>>().join(", ")
                    ),
                )
                .with_expected(
                    (missing.iter().map(|n| n.as_str()))
                        .collect::<Vec<_>>()
                        .join(", "),
                ),
            );
        }
        if !sound || !missing.is_empty() {
            return None;
        }
        let mut blocks = (blocks.into_iter())
            .map(|(ks, block)| Some((ks, block?)))
            .collect::<Option<Vec<_>>>()?;
        if matches!(asked.few, Few::Choice(_)) && blocks.iter().all(|(ks, _)| ks.len() == 1) {
            blocks.sort_by_key(|(ks, _)| ks[0]);
            let arms = blocks.into_iter().map(|(_, block)| block).collect();
            out.push(Stmt::Match {
                of: asked.of?,
                arms,
            });
            return Some(out);
        }
        // From the last block back: the last is the `else` of the one
        // before it.
        let mut blocks = blocks.into_iter().rev();
        let (_, mut chain) = blocks.next()?;
        for (ks, then) in blocks {
            let ks: Vec<Named> = ks.into_iter().map(Named::One).collect();
            chain = vec![Stmt::If {
                cond: self.asks_one_of(&asked, &ks)?,
                then,
                otherwise: chain,
            }];
        }
        // One block: it runs. The run form has no plain block, so it is an
        // `if` whose both sides are that block: either way the block runs,
        // and the `when` returns when the block does.
        if arms.len() == 1 {
            chain = vec![Stmt::If {
                cond: Expr::Bool(true),
                then: chain.clone(),
                otherwise: chain,
            }];
        }
        out.extend(chain);
        Some(out)
    }
}

type At = (String, Span);
type UsedAt = (String, Span, String);

/// What the checker notes of places in a file, by the place.
pub(super) struct Tried<'a> {
    at: (String, Span),
    added: Added,
    /// How many `sites` and `refine_sites` there were.
    sites: (usize, usize),
    calls: usize,
    pasted: usize,
    stopped: usize,
    returned: Option<Ty>,
    unlisted: HashMap<usize, Option<String>>,
    asked: Option<(Span, Ty)>,
    noted: Noted<'a>,
}

pub(super) struct Noted<'a> {
    pub(super) choices: Vec<(At, Vec<(String, String)>)>,
    limit_gives: Vec<(At, Ty)>,
    limit_uses: Vec<(UsedAt, Vec<Ty>)>,
    decided: Vec<(UsedAt, &'a str)>,
    pub(super) no_places: Vec<(At, ())>,
}

/// Before the first and after the last place that is in `span`.
fn ends(path: &str, span: Span) -> (At, At) {
    let at = |at| (path.to_string(), Span { start: at, end: at });
    (at(span.start), at(span.end))
}

fn used_at((path, span): &At) -> UsedAt {
    (path.clone(), *span, String::new())
}

fn entries<K: Ord + Clone, V: Clone>(map: &BTreeMap<K, V>, from: &K, to: &K) -> Vec<(K, V)> {
    (map.range(from..=to))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// Makes `was` all that `map` has from `from` to `to`.
fn put_back<K: Ord + Clone, V>(map: &mut BTreeMap<K, V>, from: &K, to: &K, was: Vec<(K, V)>) {
    let since: Vec<K> = map.range(from..=to).map(|(k, _)| k.clone()).collect();
    for key in since {
        map.remove(&key);
    }
    map.extend(was);
}
