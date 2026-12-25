//! Failures in a command (SPEC.md §7.60): `fail value`, `try` before a
//! call, the `when` that names what the call gave or failed with, and what
//! each command can fail with, worked out from its body.

use super::{Cx, Scope, Typed, ty_text};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Caught, Expr, FnStmt as Stmt};
use crate::standard::{self, StoreOp};
use crate::steps;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    BinaryOp, Command, DeclKind, Name, Pattern, Statement, TypeRef, ValueExpr, ValueExprKind,
};
use std::collections::{HashMap, HashSet};

/// What the body of a command can do to its caller, worked out from its
/// typed body (SPEC.md §7.60.3, §7.51.2).
#[derive(Debug, Clone, Default)]
pub(crate) struct Outcomes {
    /// The values it can fail with, in the order the body first meets them.
    pub(super) fails: Vec<String>,
    /// Those it can fail with before it waited for anything from outside.
    pub(super) early: HashSet<String>,
    /// Every run that ends well has waited for something from outside.
    pub(super) waits: bool,
    /// The aggregates it takes out of a store: an action on another `let`
    /// of one can find it gone.
    pub(super) deletes: HashSet<String>,
    /// The aggregates it is given that have a deletion: its caller may have
    /// deleted them by another name.
    given: HashSet<String>,
}

/// A place in the body of a command, for its [`Outcomes`]: whether every
/// run to here has waited, or would have if a `try` ended in the case its
/// tag says.
#[derive(Clone, Default)]
struct Waited {
    here: bool,
    tags: HashMap<usize, Vec<bool>>,
}

impl Waited {
    fn holds(&self) -> bool {
        self.here || self.tags.values().any(|cases| cases.iter().all(|c| *c))
    }

    /// Where two ways meet; one that does not come this far says nothing.
    fn meet(a: Option<Waited>, b: Option<Waited>) -> Option<Waited> {
        let (a, b) = match (a, b) {
            (Some(a), Some(b)) => (a, b),
            (one, other) => return one.or(other),
        };
        let here = a.holds() && b.holds();
        let tags = (a.tags.into_iter())
            .filter_map(|(tag, mut cases)| {
                let others = b.tags.get(&tag)?;
                cases.iter_mut().zip(others).for_each(|(c, o)| *c &= *o);
                Some((tag, cases))
            })
            .collect();
        Some(Waited { here, tags })
    }
}

/// `tag = k`, the test the cases of a `when` on a tried call are made of.
fn is_case(tag: usize, k: usize) -> Expr {
    Expr::Equal {
        ty: Ty::Int,
        left: Box::new(Expr::Let(tag)),
        right: Box::new(Expr::Int(k as i64)),
    }
}

/// The aggregates the statements take out of a store.
fn deletes(block: &[Stmt], out: &mut HashSet<String>) {
    for statement in block {
        if let Stmt::Store {
            op: StoreOp::Delete,
            aggregate,
            ..
        } = statement
        {
            out.insert(aggregate.clone());
        }
        statement.blocks().iter().for_each(|b| deletes(b, out));
    }
}

/// The `List<...>` that a test of `name` in `block` asks for: it says what
/// the list a store gives is of, as the type of a `let` does.
fn listed<'x>(block: &'x [Statement], name: &str) -> Option<&'x TypeRef> {
    fn asked<'x>(e: &'x ValueExpr, name: &str) -> Option<&'x TypeRef> {
        let here = match &e.kind {
            ValueExprKind::Is { of, cases } => among(of, cases, name),
            _ => None,
        };
        here.or_else(|| e.parts().into_iter().find_map(|e| asked(e, name)))
    }
    fn among<'x>(
        of: &ValueExpr,
        cases: impl IntoIterator<Item = &'x Pattern>,
        name: &str,
    ) -> Option<&'x TypeRef> {
        let own = matches!(&of.ungrouped().kind, ValueExprKind::Name(n) if n == name);
        cases.into_iter().find_map(|case| match case {
            Pattern::Named(ty) if own && ty.name.text == "List" && ty.args.is_some() => Some(ty),
            _ => None,
        })
    }
    block.iter().find_map(|statement| {
        let here = match statement {
            Statement::When { subject, arms, .. } => {
                among(subject, arms.iter().flat_map(|a| &a.cases), name)
            }
            _ => None,
        };
        here.or_else(|| (read_first(statement).into_iter()).find_map(|e| asked(e, name)))
            .or_else(|| match statement {
                Statement::When { arms, .. } => arms.iter().find_map(|arm| listed(&arm.body, name)),
                Statement::If {
                    then, otherwise, ..
                } => listed(then, name).or_else(|| listed(otherwise.as_deref()?, name)),
                Statement::For { body, .. }
                | Statement::ForList { body, .. }
                | Statement::Repeat { body, .. } => listed(body, name),
                _ => None,
            })
    })
}

/// The `let`s that something is still owed: each name and its place.
type Open<'x> = Vec<(&'x str, Span)>;

/// A `let` that every run which goes on from it must do something with.
struct Owed<'o> {
    /// Whether the statement is such a `let`: its name and its place.
    starts: &'o dyn Fn(&Statement) -> Option<Span>,
    /// Whether the statement does it for the `let` of this name.
    settles: &'o dyn Fn(&Statement, &str) -> bool,
}

/// The name a statement gives something, where it gives one.
fn made_name(statement: &Statement) -> Option<&str> {
    match statement {
        Statement::Let { name, .. } | Statement::Try { name, .. } => Some(&name.text),
        _ => None,
    }
}

/// The expressions of a statement itself, not of the blocks in it.
fn read_first(statement: &Statement) -> Vec<&ValueExpr> {
    let mut out = Vec::new();
    match statement {
        Statement::When { subject: e, .. }
        | Statement::If { cond: e, .. }
        | Statement::ForList { list: e, .. } => out.push(e),
        Statement::For { from, to, .. } => out.extend([from, to]),
        Statement::Repeat { .. } => {}
        one => Statement::exprs(std::slice::from_ref(one), &mut out),
    }
    out
}

/// Whether every run that works out `e` reads `name`.
fn always_reads(e: &ValueExpr, name: &str) -> bool {
    let first = |e: &ValueExpr| always_reads(e, name);
    match &e.kind {
        ValueExprKind::Name(n) => n == name,
        ValueExprKind::Lambda { .. } => false,
        ValueExprKind::Binary {
            op: BinaryOp::And | BinaryOp::Or | BinaryOp::Implies,
            left,
            ..
        } => first(left),
        ValueExprKind::Else { of, .. } => first(of),
        _ => e.parts().into_iter().any(first),
    }
}

impl Owed<'_> {
    /// The names a run through `block` may leave open: one still open where
    /// its block ends, or where the command ends well, goes to `passed`.
    /// What is open after the block; `None` when no run goes on after it.
    fn left<'x>(
        &self,
        block: &'x [Statement],
        from: &Open<'x>,
        passed: &mut Open<'x>,
    ) -> Option<Open<'x>> {
        let mut at = from.clone();
        for statement in block {
            at.retain(|(name, _)| !(self.settles)(statement, name));
            let one = std::slice::from_ref(statement);
            let made = match statement {
                Statement::LetMany(lets) => lets,
                _ => one,
            };
            at.extend((made.iter()).filter_map(|s| Some((made_name(s)?, (self.starts)(s)?))));
            match statement {
                Statement::When { arms, .. } => {
                    at = (arms.iter())
                        .filter_map(|arm| self.left(&arm.body, &at, passed))
                        .reduce(either)?;
                }
                Statement::If {
                    then, otherwise, ..
                } => {
                    let then = self.left(then, &at, passed);
                    let otherwise = match otherwise {
                        Some(block) => self.left(block, &at, passed),
                        None => Some(at),
                    };
                    at = [then, otherwise].into_iter().flatten().reduce(either)?;
                }
                // A loop over numbers or a list may run no round.
                Statement::For { body, .. } | Statement::ForList { body, .. } => {
                    self.left(body, &at, passed);
                }
                Statement::Repeat { body, .. } => {
                    self.left(body, &at, passed);
                    return None;
                }
                Statement::Return(_) | Statement::Stop(_) => {
                    passed.extend(at);
                    return None;
                }
                // The command fails: its caller sees that.
                Statement::Fail { .. } => return None,
                Statement::LetMany(_)
                | Statement::Try { .. }
                | Statement::Let { .. }
                | Statement::Var { .. }
                | Statement::Assign { .. }
                | Statement::Move { .. }
                | Statement::AssignMany { .. }
                | Statement::Do(_)
                | Statement::Defer { .. } => {}
            }
        }
        let (before, own) = at.into_iter().partition(|made| from.contains(made));
        let own: Open<'x> = own;
        passed.extend(own);
        Some(before)
    }

    /// Every name that a run of the command may leave open.
    fn passed<'x>(&self, body: &'x [Statement]) -> Open<'x> {
        let mut passed = Vec::new();
        self.left(body, &Vec::new(), &mut passed);
        passed.sort_by_key(|(_, span)| *span);
        passed.dedup();
        passed
    }
}

/// Open on one of two ways.
fn either<'x>(mut a: Open<'x>, b: Open<'x>) -> Open<'x> {
    a.extend(b);
    a.sort();
    a.dedup();
    a
}

impl<'a> Checker<'a> {
    /// Every run that goes on from a `try` asks what it gave (SPEC.md
    /// §7.60.4), so that no failure is passed over unseen.
    pub(super) fn every_try_asked(&mut self, path: &str, body: &[Statement]) {
        let owed = Owed {
            starts: &|statement| match statement {
                Statement::Try { span, name, .. } => (!steps::is_made(&name.text)).then_some(*span),
                _ => None,
            },
            settles: &|statement, name| {
                (read_first(statement).into_iter()).any(|e| always_reads(e, name))
            },
        };
        for (name, span) in owed.passed(body) {
            self.report(
                Diagnostic::new(
                    Code::MissingCase,
                    path,
                    span,
                    format!(
                        "a run can go on from this `try` without asking what it gave, so a \
                         failure would pass unseen: every run needs a `when {name}` before the \
                         block of the `let` ends and before a `return`"
                    ),
                )
                .with_expected(format!("when {name}")),
            );
        }
    }

    /// The commands, each after those it calls (SPEC.md §7.60.3), so that
    /// what a called one can fail with is known. Those that call each other
    /// in a circle (`E0248`) come in any order.
    pub(super) fn commands_callees_first(
        &self,
        commands: Vec<(&'a str, &'a Command)>,
    ) -> Vec<(&'a str, &'a Command)> {
        let index: HashMap<&str, usize> = (commands.iter().enumerate())
            .map(|(i, (_, c))| (c.name.text.as_str(), i))
            .collect();
        let edges: Vec<Vec<usize>> = (commands.iter())
            .map(|(_, command)| {
                let (mut exprs, mut names) = (Vec::new(), Vec::new());
                Statement::exprs(&command.body.body, &mut exprs);
                exprs.iter().for_each(|e| super::calls(e, &mut names));
                (names.iter())
                    .filter_map(|n| index.get(n.as_str()).copied())
                    .collect()
            })
            .collect();
        (crate::strongly_connected(&edges).into_iter().flatten())
            .map(|i| commands[i])
            .collect()
    }

    /// The type of the declared value `name` a command fails with.
    fn failing_type(&self, name: &str) -> Ty {
        match self.refined_base(name) {
            Some(base) => Ty::Refined {
                name: name.to_string(),
                base: Box::new(base),
            },
            None if self.is_state(name) => Ty::Choice(name.to_string()),
            None => Ty::ValueRef(name.to_string()),
        }
    }

    /// The type of the failure `name` of the standard library: of an
    /// operation on `aggregate`, the one made for its identity. `None`
    /// until that one is made (SPEC.md §7.49.6).
    fn failure_type(&self, name: &str, aggregate: Option<&str>) -> Option<Ty> {
        let (true, Some(aggregate)) = (self.generic_value(name).is_some(), aggregate) else {
            return Some(Ty::ValueRef(name.to_string()));
        };
        let base = self.resolve(&self.declared_identity(aggregate)?.ty)?;
        let identity = Ty::Identity {
            entity: aggregate.to_string(),
            base: Box::new(base),
        };
        let at = self.declared.get(name)?.decl.name.as_ref()?.span;
        self.instance_of_types(name, &[identity], at)
    }

    /// What a command with this typed body can do to its caller; `None`
    /// when a command it calls is not checked, or a failure is not made
    /// yet.
    pub(super) fn outcomes(&self, name: &str, body: &[Stmt]) -> Option<Outcomes> {
        fn aggregate(ty: &Ty) -> Option<&String> {
            match ty {
                Ty::Aggregate(name) => Some(name),
                Ty::List(inner) | Ty::Option(inner) => aggregate(inner),
                _ => None,
            }
        }
        let params = self.commands.get(name).map(|sig| &sig.params);
        let mut out = Outcomes {
            waits: true,
            given: (params.into_iter().flatten().flatten())
                .filter_map(aggregate)
                .filter(|a| !self.deletions(a).is_empty())
                .cloned()
                .collect(),
            ..Outcomes::default()
        };
        self.all_deletes(body, &mut out.deletes);
        let end = self.walk(body, Waited::default(), &mut out)?;
        out.waits &= end.is_none_or(|end| end.holds());
        Some(out)
    }

    fn all_deletes(&self, block: &[Stmt], out: &mut HashSet<String>) {
        deletes(block, out);
        for statement in block {
            if let Stmt::Command { command, .. } = statement
                && let Some(Some(called)) = self.commands.get(command).map(|c| &c.outcomes)
            {
                out.extend(called.deletes.iter().cloned());
            }
            (statement.blocks().iter()).for_each(|b| self.all_deletes(b, out));
        }
    }

    /// Whether every run through this round of a `repeat` waits for
    /// something from outside before the next one (SPEC.md §7.51.2).
    pub(super) fn round_waits(&self, body: &[Stmt]) -> bool {
        self.walk(body, Waited::default(), &mut Outcomes::default())
            .is_none_or(|end| end.is_none_or(|end| end.holds()))
    }

    /// The statements from a place on: `Some(None)` when none of them is
    /// followed by what comes after the block.
    fn walk(&self, block: &[Stmt], from: Waited, out: &mut Outcomes) -> Option<Option<Waited>> {
        let mut at = from;
        for statement in block {
            let mut raise = |failure: &str, waited: bool| {
                if !out.fails.iter().any(|f| f == failure) {
                    out.fails.push(failure.to_string());
                }
                if !waited {
                    out.early.insert(failure.to_string());
                }
            };
            match statement {
                Stmt::Ask { .. } => {
                    for failure in self.library.operation_fails("Console", "ask") {
                        raise(failure, at.holds());
                    }
                    at.here = true;
                }
                Stmt::Store {
                    store,
                    op,
                    aggregate,
                    ..
                } => {
                    for failure in self.library.store_fails(store, *op) {
                        let ty = self.failure_type(failure, Some(aggregate))?;
                        raise(&ty_text(&ty), at.holds());
                    }
                    // The other failures of a store are there for the
                    // actions on what it holds (SPEC.md §7.28.3).
                    self.failure_type(standard::NOT_FOUND, Some(aggregate))?;
                }
                Stmt::Act { aggregate, .. }
                    if out.deletes.contains(aggregate) || out.given.contains(aggregate) =>
                {
                    let ty = self.failure_type(standard::NOT_FOUND, Some(aggregate))?;
                    raise(&ty_text(&ty), at.holds());
                }
                Stmt::Command { command, .. } => {
                    let called = self.commands.get(command)?.outcomes.as_ref()?;
                    for failure in &called.fails {
                        raise(failure, at.holds() || !called.early.contains(failure));
                    }
                    at.here |= called.waits;
                }
                Stmt::Fail { failure, .. } => {
                    raise(failure, at.holds());
                    return Some(None);
                }
                Stmt::Return(_) | Stmt::Stop => {
                    out.waits &= at.holds();
                    return Some(None);
                }
                Stmt::Try {
                    body,
                    tag,
                    failures,
                } => {
                    let mut inner = Outcomes::default();
                    let end = self.walk(body, at.clone(), &mut inner)?;
                    let mut cases = vec![end.is_none_or(|end| end.holds())];
                    cases.extend(failures.iter().map(|f| !inner.early.contains(&f.failure)));
                    at.tags.insert(*tag, cases);
                }
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    // The cases of a tried call: each side knows more of
                    // which one it is.
                    let (mut yes, mut no) = (at.clone(), at);
                    if let Expr::Equal { left, right, .. } = cond
                        && let (Expr::Let(tag), Expr::Int(k)) = (&**left, &**right)
                        && let Some(cases) = yes.tags.get_mut(tag)
                    {
                        let this = cases[*k as usize];
                        cases.iter_mut().for_each(|c| *c = this);
                        if let Some(cases) = no.tags.get_mut(tag) {
                            cases[*k as usize] = true;
                        }
                    }
                    let then = self.walk(then, yes, out)?;
                    let otherwise = self.walk(otherwise, no, out)?;
                    match Waited::meet(then, otherwise) {
                        Some(end) => at = end,
                        None => return Some(None),
                    }
                }
                Stmt::Match { arms, .. } => {
                    let mut end = None;
                    for arm in arms {
                        end = Waited::meet(end, self.walk(arm, at.clone(), out)?);
                    }
                    match end {
                        Some(end) => at = end,
                        None => return Some(None),
                    }
                }
                Stmt::For { body, .. } => {
                    let end = self.walk(body, at.clone(), out)?;
                    at = Waited::meet(Some(at), end).unwrap_or_default();
                }
                // Its rounds end only by a `return`.
                Stmt::Repeat { body } => {
                    self.walk(body, at, out)?;
                    return Some(None);
                }
                Stmt::Let { .. }
                | Stmt::Check { .. }
                | Stmt::Write(_)
                | Stmt::Defer(_)
                | Stmt::Make { .. }
                | Stmt::Act { .. }
                | Stmt::Drop { .. }
                | Stmt::Identify { .. } => {}
            }
        }
        Some(Some(at))
    }

    /// The value a declared value `ty` fails with by itself (SPEC.md
    /// §7.60.2), and what else it holds that cannot be shown.
    fn fails_with(&mut self, path: &str, span: Span, ty: &Ty) -> Option<String> {
        // The rule of the cases of a choice (SPEC.md §7.29.2); a value of a
        // refinement of one is that case (§7.29.4).
        let plain = match ty.plain() {
            Ty::ValueRef(name) => (self.declared.get(name.as_str()))
                .is_some_and(|d| d.kind == DeclKind::Value && d.decl.refines.is_none())
                .then(|| name.clone()),
            // A state says so as one of its `state`.
            Ty::Choice(name) if self.is_state(name) => Some(name.clone()),
            // A refinement of a built-in type, an enumeration too, is what
            // says what went wrong; the built-in type says nothing.
            _ => match ty {
                Ty::Refined { name, .. } => Some(name.clone()),
                _ => None,
            },
        };
        let Some(name) = plain else {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    path,
                    span,
                    format!(
                        "a command fails with a value the program declares, such as `value \
                         OrderIsEmpty` or a case of an enumeration, or with a choice of such \
                         values, not with `{}`",
                        ty_text(ty)
                    ),
                )
                .with_expected("a declared value")
                .with_found(format!("`{}`", ty_text(ty))),
            );
            return None;
        };
        if self.holds_function(ty) {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    span,
                    format!("a command cannot fail with `{name}`: it keeps a function"),
                )
                .with_found("failing with a value that keeps a function"),
            );
            return None;
        }
        Some(name)
    }

    /// `fail value` (SPEC.md §7.60.2); of a choice, with the case it holds.
    pub(super) fn fail_statement(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        span: Span,
        value: &ValueExpr,
    ) -> Option<Vec<Stmt>> {
        if self.effects.is_none() {
            self.report(
                Diagnostic::new(
                    Code::EffectInFunction,
                    scope.path,
                    span,
                    "only a command fails; what is computed here says what went wrong in the \
                     value it gives, such as a choice",
                )
                .with_expected("a command")
                .with_found("fail"),
            );
            self.infer(cx, scope, value, true);
            return None;
        }
        let typed = self.expr(cx, scope, value, super::Expect::Free);
        let ty = typed.ty?;
        self.failing(scope, let_types, value.span, ty, typed.expr?)
    }

    /// The failing with `value`, of type `ty`: of a choice, by the case it is.
    fn failing(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        span: Span,
        ty: Ty,
        value: Expr,
    ) -> Option<Vec<Stmt>> {
        let choice = match &ty {
            Ty::Choice(choice) if !self.is_state(choice) => choice.clone(),
            _ => {
                let failure = self.fails_with(scope.path, span, &ty)?;
                return Some(vec![Stmt::Fail { failure, value }]);
            }
        };
        let slot = scope.lets.len();
        scope.lets.push(("", Some(ty.clone())));
        let_types.push(Some(ty));
        let index = self.choice_index(&choice);
        let arms = (self.choice_cases(&choice).into_iter().enumerate())
            .map(|(case, ty)| {
                let held = Expr::CaseOf {
                    of: Box::new(Expr::Let(slot)),
                    choice: index,
                    case,
                };
                self.failing(scope, let_types, span, ty?, held)
            })
            .collect::<Option<Vec<_>>>()?;
        let of = Expr::Let(slot);
        Some(vec![Stmt::Let { slot, value }, Stmt::Match { of, arms }])
    }

    /// `let name := try call` (SPEC.md §7.60.4): the call puts what it
    /// gives in a slot of its own, what it failed with in another, and
    /// which it was in the slot of the name.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_statement(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        span: Span,
        name: &'a Name,
        written: Option<&TypeRef>,
        call: &'a ValueExpr,
        block: &'a [Statement],
    ) -> Option<Vec<Stmt>> {
        let ok = scope.lets.len();
        let made = self.tried_call(cx, scope, let_types, span, &name.text, call, block);
        let mut named =
            |this: &mut Self, scope: &mut Scope<'a>, let_types: &mut Vec<Option<Ty>>| {
                this.fresh_name(scope, first, name);
                scope.lets.push((name.text.as_str(), None));
                let_types.push(Some(Ty::Int));
                scope.lets.len() - 1
            };
        if let Some(written) = written {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    written.name.span,
                    "what `try` gives is what the call gives or one of its failures, which has \
                     no type to write; the cases of a `when` name each",
                )
                .with_expected("no type")
                .with_found(crate::generics::type_text(written)),
            );
        }
        let Some((body, gives)) = made else {
            named(self, scope, let_types);
            return None;
        };
        let known = (|| {
            let mut out = Outcomes::default();
            self.all_deletes(&body, &mut out.deletes);
            self.walk(&body, Waited::default(), &mut out)?;
            Some(out.fails)
        })();
        let Some(failures) = known else {
            named(self, scope, let_types);
            return None;
        };
        if failures.is_empty() {
            self.cannot_fail(scope.path, span, call);
            named(self, scope, let_types);
            return None;
        }
        let mut cases = vec![(gives, ok)];
        for failure in &failures {
            let ty = self.failing_type(failure);
            if cases.iter().any(|(case, _)| *case == ty) {
                self.report(
                    Diagnostic::new(
                        Code::InvalidChoice,
                        scope.path,
                        call.span,
                        format!(
                            "this call gives a `{failure}` and can fail with one: a `when` could \
                             not tell which it is"
                        ),
                    )
                    .with_found(failure.clone()),
                );
                named(self, scope, let_types);
                return None;
            }
            cases.push((ty.clone(), scope.lets.len()));
            scope.lets.push(("", Some(ty.clone())));
            let_types.push(Some(ty));
        }
        let tag = named(self, scope, let_types);
        let caught = (failures.into_iter())
            .zip(&cases[1..])
            .map(|(failure, (_, slot))| Caught {
                failure,
                slot: *slot,
            })
            .collect();
        scope.tried.insert(tag, cases);
        Some(vec![Stmt::Try {
            body,
            tag,
            failures: caught,
        }])
    }

    fn cannot_fail(&mut self, path: &str, span: Span, call: &ValueExpr) {
        self.report(
            Diagnostic::new(
                Code::CannotFail,
                path,
                span,
                "`try` stands before a call that can fail: of an operation of an effect or of \
                 a command that has failures; this one cannot fail",
            )
            .with_expected("a call that can fail")
            .with_found(match &call.ungrouped().kind {
                ValueExprKind::Call { name, .. } => format!("{}(...)", name.text),
                ValueExprKind::Operation { effect, name, .. } => {
                    format!("{}.{}(...)", effect.text, name.text)
                }
                ValueExprKind::FieldCall { field, .. } => format!("{}(...)", field.text),
                _ => super::describe(call).to_string(),
            }),
        );
    }

    /// The call after `try`: its statements, with what it gives in the
    /// next free slot, and the type of that. Every way to say what a call
    /// is, is the one a `let` or a statement of its own has.
    #[allow(clippy::too_many_arguments)]
    fn tried_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        span: Span,
        name: &str,
        call: &'a ValueExpr,
        block: &'a [Statement],
    ) -> Option<(Vec<Stmt>, Ty)> {
        if self.effects.is_none() {
            self.tried_elsewhere(cx, scope, span, call, false);
            return None;
        }
        let slot = scope.lets.len();
        let (statements, gives) = match &call.ungrouped().kind {
            ValueExprKind::Call { name: command, .. } if self.is_command_call(scope, call) => {
                let gives = (self.commands.get(&command.text)).is_some_and(|c| c.gives);
                let (command, args, given) = self.command_call(cx, scope, call, gives)?;
                let made = Stmt::Command {
                    slot: gives.then_some(slot),
                    command,
                    args,
                    at: self.site(call.ungrouped().span),
                };
                (vec![made], gives.then_some(given))
            }
            ValueExprKind::Operation {
                effect,
                name: operation,
                args,
                ..
            } if self.library.is_store(&effect.text) => {
                let op = self.library.store_operation(&effect.text, &operation.text);
                let assigns = matches!(args.as_slice(), [given]
                    if matches!(self.peek(cx, scope, given), Some(Ty::Unidentified(_))));
                match op {
                    Some(StoreOp::Insert | StoreOp::Delete) if !assigns => {
                        (vec![self.store_statement(cx, scope, call)?], None)
                    }
                    _ => {
                        // Which aggregates `all` gives, its case says.
                        let list = (op == Some(StoreOp::All))
                            .then(|| listed(block, name))
                            .flatten()
                            .map(|ty| self.resolve(ty));
                        let (made, ty) = self.store_let(cx, scope, call, list, slot);
                        (vec![made?], Some(ty))
                    }
                }
            }
            ValueExprKind::Operation {
                effect,
                name: operation,
                ..
            } if self.library.is_effect(&effect.text) => {
                if (self.library).operation_gives_value(&effect.text, &operation.text) {
                    let (made, ty) = self.answer(cx, scope, call, slot)?;
                    (vec![made], Some(Some(ty)))
                } else {
                    (vec![self.operation_statement(cx, scope, call)?], None)
                }
            }
            _ => {
                self.infer(cx, scope, call, true);
                self.cannot_fail(scope.path, span, call);
                return None;
            }
        };
        let mut statements = statements;
        // A call that gives no value gives `Done`.
        let ty = match gives {
            Some(ty) => ty?,
            None => {
                let done = Expr::Record {
                    value: self.value_index(standard::DONE),
                    fields: Vec::new(),
                };
                statements.push(Stmt::Let { slot, value: done });
                Ty::ValueRef(standard::DONE.to_string())
            }
        };
        scope.lets.push(("", Some(ty.clone())));
        let_types.push(Some(ty.clone()));
        Some((statements, ty))
    }

    /// Whether `name` is made with `try` and is not known to be one of its
    /// cases: the slot of its tag.
    pub(super) fn is_tried(&self, scope: &Scope<'_>, name: &str) -> Option<usize> {
        match scope.named(name) {
            Some((super::Place::Let(k), _)) if scope.tried.contains_key(&k) => Some(k),
            _ => None,
        }
    }

    /// What `try` gives is used where a value is expected (SPEC.md
    /// §7.60.4).
    /// `try call` anywhere but as the whole value of a `let` or a `when`.
    pub(super) fn tried_elsewhere(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        span: Span,
        call: &ValueExpr,
        quiet: bool,
    ) {
        if self.effects.is_none() {
            if !quiet {
                self.only_in_a_command(scope.path, span);
            }
        } else if !quiet {
            self.only_computes(scope.path, span, "try", "try".to_string());
        }
        // The call itself is right: its effects are used, and so are the
        // names it reads.
        let (used, args) = match &call.ungrouped().kind {
            ValueExprKind::Operation { effect, args, .. } => (vec![effect.text.clone()], args),
            ValueExprKind::Call { name, args, .. } => (
                (self.commands.get(&name.text)).map_or(Vec::new(), |c| c.uses.clone()),
                args,
            ),
            _ => {
                self.infer(cx, scope, call, true);
                return;
            }
        };
        if let Some(effects) = &mut self.effects {
            effects.used.extend(used);
        }
        for arg in args {
            self.infer(cx, scope, arg, true);
        }
    }

    /// What the `try` in `tag`, which `e` names, gave as a value of `choice`,
    /// which takes each type it can be of (SPEC.md §7.29.4, §7.60.4).
    pub(super) fn tried_as_choice(
        &mut self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        tag: usize,
        choice: &str,
    ) -> Typed {
        // Those it still can be, by their numbers.
        let left = scope.known.left(&Expr::Let(tag));
        let cases: Vec<(usize, Ty, usize)> = (scope.tried[&tag].iter().enumerate())
            .filter(|(k, _)| left.is_none_or(|left| left.contains(k)))
            .map(|(k, (ty, slot))| (k, ty.clone(), *slot))
            .collect();
        let target = Ty::Choice(choice.to_string());
        let mut missing = Vec::new();
        let mut made = Vec::new();
        for (k, ty, slot) in &cases {
            if self.becomes(ty, &target) {
                let held = Typed::of(ty.clone(), Some(Expr::Let(*slot)));
                made.push((*k, self.coerce(scope, e, held, &target).expr));
            } else {
                let note = match self.cases_note(ty, &target) {
                    Some(note) => note,
                    None => format!(", which `{choice}` has no case for"),
                };
                missing.push((format!("`{}`", ty_text(ty)), note));
            }
        }
        if !missing.is_empty() {
            let said: Vec<String> = missing
                .iter()
                .map(|(ty, note)| format!("{ty}{note}"))
                .collect();
            let found: Vec<&str> = missing.iter().map(|(ty, _)| ty.as_str()).collect();
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!("what this `try` gives can be {}", said.join(", or ")),
                )
                .with_expected("a choice with every case this call has, or a `when`")
                .with_found(found.join(", ")),
            );
            return Typed::failed();
        }
        // It is one of them, so the last needs no test.
        let mut value = made.pop().and_then(|(_, case)| case);
        for (k, case) in made.into_iter().rev() {
            value = value.zip(case).map(|(otherwise, case)| Expr::Choose {
                cond: Box::new(is_case(tag, k)),
                then: Box::new(case),
                otherwise: Box::new(otherwise),
            });
        }
        Typed::of(target, value)
    }

    fn only_in_a_command(&mut self, path: &str, span: Span) {
        self.report(
            Diagnostic::new(
                Code::EffectInFunction,
                path,
                span,
                "`try` stands before a call of an operation or a command, and only a command \
                 calls those",
            )
            .with_expected("a command")
            .with_found("try"),
        );
    }

    pub(super) fn tried_as_value(&mut self, path: &str, span: Span, found: String) {
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                path,
                span,
                "what `try` gives is what the call gives or one of its failures: keep it in a \
                 `let`, and a `when` on that name says which it is, or give it where a choice \
                 with a case for each is expected",
            )
            .with_expected("a value")
            .with_found(found),
        );
    }
}
