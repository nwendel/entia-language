//! What `peek` found of the expressions of one place, so that each is
//! looked at once however deep calls stand in calls: to match a call its
//! arguments are looked at, and to look at those theirs, and then the same
//! again for the call one deeper when that is checked.

use super::{Cx, Scope};
use crate::Checker;
use crate::core::Ty;
use entia_diagnostics::Span;
use entia_syntax::ast::{ValueExpr, ValueExprKind};
use std::collections::BTreeMap;

/// What was found of one expression, and how many uses of generic functions
/// there were then.
type Found = (ValueExpr, Option<Ty>, usize);

/// Whether one expression gives what a place asks for, and the same count.
type Given = (ValueExpr, Ty, Option<bool>, usize);

/// What was found in one scope.
#[derive(Default)]
struct Here {
    types: BTreeMap<Span, Vec<Found>>,
    given: BTreeMap<Span, Vec<Given>>,
    /// In each lambda of it, where its names are of these types.
    lambdas: Vec<(ValueExpr, Vec<Ty>, Here)>,
}

/// Per scope that an expression is being checked in, the innermost last:
/// where it is, and what was found there. A scope does not change and stays
/// where it is while an expression is checked in it.
#[derive(Default)]
pub(crate) struct Seen(Vec<(usize, Here)>);

impl Seen {
    /// Goes into `scope`; whether it was not in it.
    fn enter(&mut self, scope: &Scope<'_>) -> bool {
        let at = std::ptr::from_ref(scope) as usize;
        let new = self.0.last().is_none_or(|(last, _)| *last != at);
        if new {
            self.0.push((at, Here::default()));
        }
        new
    }

    fn leave(&mut self, entered: bool) {
        if entered {
            self.0.pop();
        }
    }
}

/// Whether to look at `e` takes looking at what it is made of.
fn has_parts(e: &ValueExpr) -> bool {
    matches!(
        e.kind,
        ValueExprKind::Call { .. }
            | ValueExprKind::Record { .. }
            | ValueExprKind::FieldCall { .. }
            | ValueExprKind::Apply { .. }
            | ValueExprKind::Lambda { .. }
            | ValueExprKind::Else { .. }
            | ValueExprKind::Unary { .. }
            | ValueExprKind::Binary { .. }
    )
}

impl<'a> Checker<'a> {
    /// `work`, which checks an expression in `scope`.
    pub(super) fn in_scope<T>(
        &mut self,
        scope: &Scope<'_>,
        work: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let entered = self.seen.get_mut().enter(scope);
        let result = work(self);
        self.seen.get_mut().leave(entered);
        result
    }

    fn peeked_as_limit(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        let ty = self.peeked(cx, scope, e)?;
        Some(self.limit_type(scope, e, &ty).unwrap_or(ty))
    }

    /// The type an expression is seen to have without checking it, so
    /// that nothing is reported; `None` when it is not seen that way.
    pub(super) fn peek(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        if !has_parts(e) {
            return self.peeked_as_limit(cx, scope, e);
        }
        let entered = self.seen.borrow_mut().enter(scope);
        let found = self.found(e);
        let ty = found.unwrap_or_else(|| {
            let ty = self.peeked_as_limit(cx, scope, e);
            let uses = self.instances.len();
            if let Some((_, seen)) = self.seen.borrow_mut().0.last_mut() {
                let here = seen.types.entry(e.span).or_default();
                here.retain(|(other, ..)| other != e);
                here.push((e.clone(), ty.clone(), uses));
            }
            ty
        });
        self.seen.borrow_mut().leave(entered);
        ty
    }

    /// What was found of `e` before. That nothing was seen can change with
    /// the uses of generic functions that are met.
    fn found(&self, e: &ValueExpr) -> Option<Option<Ty>> {
        let seen = self.seen.borrow();
        let (_, here) = seen.0.last()?;
        let (_, ty, uses) = here
            .types
            .get(&e.span)?
            .iter()
            .find(|(other, ..)| other == e)?;
        (ty.is_some() || *uses == self.instances.len()).then(|| ty.clone())
    }

    /// `work`, which finds whether `e` gives a `ty`, where that was not looked
    /// at before.
    pub(super) fn once_as(
        &self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        ty: &Ty,
        work: impl FnOnce(&Self) -> Option<bool>,
    ) -> Option<bool> {
        let entered = self.seen.borrow_mut().enter(scope);
        let uses = self.instances.len();
        let found = (self.seen.borrow().0.last())
            .and_then(|(_, here)| here.given.get(&e.span))
            .and_then(|all| {
                (all.iter()).find(|(other, of, _, then)| *then == uses && of == ty && other == e)
            })
            .map(|(_, _, given, _)| *given);
        let given = found.unwrap_or_else(|| {
            let given = work(self);
            if let Some((_, here)) = self.seen.borrow_mut().0.last_mut() {
                let all = here.given.entry(e.span).or_default();
                all.push((e.clone(), ty.clone(), given, uses));
            }
            given
        });
        self.seen.borrow_mut().leave(entered);
        given
    }

    /// `work` in the scope of the body of the lambda `e`, where its names are of
    /// the types `params`. What is found there is kept with what is found
    /// around it, however often the lambda is looked at.
    pub(super) fn in_lambda<T>(
        &self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        params: &[Ty],
        work: impl FnOnce(&Scope<'_>) -> T,
    ) -> T {
        let mut inner = scope.clone();
        if let ValueExprKind::Lambda { params: names, .. } = &e.kind {
            for ((name, written), ty) in names.iter().zip(params) {
                // What is written is what it is in the body, also where a
                // narrower one is given (SPEC.md §7.63.2).
                let written = written.as_ref().and_then(|ty| self.resolve(ty));
                let ty = written.unwrap_or_else(|| ty.clone());
                inner.lets.push((name.text.as_str(), Some(ty)));
            }
        }
        let entered = self.seen.borrow_mut().enter(scope);
        let same = |(other, of, _): &(ValueExpr, Vec<Ty>, Here)| {
            other.span == e.span && of == params && other == e
        };
        let here = (self.seen.borrow_mut().0.last_mut())
            .and_then(|(_, around)| {
                let at = around.lambdas.iter().position(same)?;
                Some(around.lambdas.swap_remove(at).2)
            })
            .unwrap_or_default();
        let at = std::ptr::from_ref(&inner) as usize;
        self.seen.borrow_mut().0.push((at, here));
        let result = work(&inner);
        let mut seen = self.seen.borrow_mut();
        if let Some((_, here)) = seen.0.pop()
            && let Some((_, around)) = seen.0.last_mut()
        {
            around.lambdas.push((e.clone(), params.to_vec(), here));
        }
        seen.leave(entered);
        result
    }
}
