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

/// Per scope that an expression is being checked in, the innermost last:
/// where it is, and what was found there. A scope does not change and stays
/// where it is while an expression is checked in it.
#[derive(Default)]
pub(crate) struct Seen(Vec<(usize, BTreeMap<Span, Vec<Found>>)>);

impl Seen {
    /// Goes into `scope`; whether it was not in it.
    fn enter(&mut self, scope: &Scope<'_>) -> bool {
        let at = std::ptr::from_ref(scope) as usize;
        let new = self.0.last().is_none_or(|(last, _)| *last != at);
        if new {
            self.0.push((at, BTreeMap::new()));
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

    /// The type an expression is seen to have without checking it, so
    /// that nothing is reported; `None` when it is not seen that way.
    pub(super) fn peek(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        if !has_parts(e) {
            return self.peeked(cx, scope, e);
        }
        let entered = self.seen.borrow_mut().enter(scope);
        let found = self.found(e);
        let ty = found.unwrap_or_else(|| {
            let ty = self.peeked(cx, scope, e);
            let uses = self.instances.len();
            if let Some((_, seen)) = self.seen.borrow_mut().0.last_mut() {
                let here = seen.entry(e.span).or_default();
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
        let (_, ty, uses) = here.get(&e.span)?.iter().find(|(other, ..)| other == e)?;
        (ty.is_some() || *uses == self.instances.len()).then(|| ty.clone())
    }
}
