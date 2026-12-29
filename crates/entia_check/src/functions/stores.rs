//! Aggregates and stores in a command (SPEC.md §7.28): a
//! constructor in a `let`, an action called on a `let`, the operations of
//! `FileDb` and `MemoryDb`, and `for each` over a list.

use std::collections::HashSet;

use super::bodies::root;
use super::{Cx, Scope, Typed, ty_text, whole_aggregate};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Expr, FnStmt as Stmt, Near};
use crate::standard::StoreOp;
use crate::suggestion;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Action, ActionKind, Decl, DeclKind, Name, ValueExpr, ValueExprKind};

/// The slot of the name that is read, and the place of the reading.
fn read_slot(e: &Expr) -> Option<(usize, usize)> {
    match e {
        Expr::At { site, of } => match **of {
            Expr::Let(slot) => Some((slot, *site)),
            _ => None,
        },
        _ => None,
    }
}

impl<'a> Checker<'a> {
    /// `E0224` of `field` read from an aggregate or an entity that has no field
    /// of that name in every state: of `place`, or in a rule of its own.
    fn no_field(
        &mut self,
        path: &str,
        owner: &str,
        decl: &Decl,
        (place, field): (Option<&ValueExpr>, &Name),
    ) {
        let name = &field.text;
        let of_state = decl.dimensions.iter().find_map(|d| {
            let state =
                (d.states.iter()).find(|s| s.fields.iter().any(|f| f.name.text == *name))?;
            Some((&d.name.text, &state.name.text))
        });
        let message = if decl.dimensions.iter().any(|d| d.name.text == *name) {
            format!(
                "`{name}` is a state dimension of `{owner}`, not a value; ask which state it is in \
                 with `is`"
            )
        } else if let Some((dimension, state)) = of_state {
            format!(
                "`{name}` is a field of the state `{state}` of `{owner}`; it is read where a test, \
                 `requires` or a line before it says that `{dimension}` is in a state that has it, {}",
                self.ask_first(&match place {
                    Some(place) =>
                        format!("{}.{dimension} is {state}", super::few::place_text(place)),
                    None => format!("{dimension} is {state}"),
                })
            )
        } else {
            format!("`{owner}` has no field `{name}`")
        };
        let report = Diagnostic::new(Code::UnknownField, path, field.span, message)
            .with_expected(format!("a field of `{owner}`"))
            .with_found(name.clone())
            .with_fix(suggestion(
                field,
                decl.fields.iter().map(|f| f.name.text.as_str()),
            ));
        self.report(report);
    }

    /// Whether a value of type `ty` may have an aggregate or an entity in it.
    pub(super) fn has_own(&self, ty: &Ty) -> bool {
        self.has_aggregate(ty) || self.has_in(ty, &|ty| matches!(ty, Ty::EntityRef(_)))
    }

    /// Whether an aggregate itself may be read out of a value of type `ty`
    /// (SPEC.md §7.28.2).
    pub(super) fn has_aggregate(&self, ty: &Ty) -> bool {
        self.has_in(ty, &|ty| {
            matches!(ty, Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Deleted(_))
        })
    }

    /// Whether what `is` says is in what a value of type `ty` holds, or in what a
    /// function that it is or holds gives (SPEC.md §7.50.2: one may have read it
    /// where it was written).
    fn has_in(&self, ty: &Ty, is: &dyn Fn(&Ty) -> bool) -> bool {
        self.found_in(ty, true, is).is_some()
    }

    /// The first type that `is` says something of, among `ty` and those of what a
    /// value of it holds, and with `given` of what a function gives that it is or holds.
    pub(super) fn found_in(&self, ty: &Ty, given: bool, is: &dyn Fn(&Ty) -> bool) -> Option<Ty> {
        fn within(
            checker: &Checker<'_>,
            ty: &Ty,
            given: bool,
            is: &dyn Fn(&Ty) -> bool,
            seen: &mut Vec<String>,
        ) -> Option<Ty> {
            match ty {
                _ if is(ty) => Some(ty.clone()),
                Ty::List(of) | Ty::Option(of) | Ty::Refined { base: of, .. } => {
                    within(checker, of, given, is, seen)
                }
                Ty::Function { result, .. } if given => within(checker, result, given, is, seen),
                Ty::ValueRef(name) | Ty::Choice(name) if !seen.contains(name) => {
                    seen.push(name.clone());
                    let held = checker.held_types(name);
                    (held.iter()).find_map(|ty| within(checker, ty, given, is, seen))
                }
                _ => None,
            }
        }
        within(self, ty, given, is, &mut Vec::new())
    }

    /// Whether `name` is an aggregate of the program.
    pub(crate) fn is_aggregate(&self, name: &str) -> bool {
        self.declared
            .get(name)
            .is_some_and(|d| d.kind == DeclKind::Aggregate)
    }

    /// Whether `name` is an entity of the program.
    pub(super) fn is_entity(&self, name: &str) -> bool {
        self.declared
            .get(name)
            .is_some_and(|d| d.kind == DeclKind::Entity)
    }

    /// The arguments of a constructor or an action, each checked against
    /// its parameter as for a call of a function (SPEC.md §7.28.2).
    fn action_args(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        action: &'a Action,
        args: &[ValueExpr],
        close: Span,
    ) -> Option<Vec<Expr>> {
        if args.len() != action.params.len() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    close,
                    format!(
                        "`{}` takes {} argument(s), found {}",
                        action.dotted_name(),
                        action.params.len(),
                        args.len()
                    ),
                )
                .with_expected(action.params.len().to_string())
                .with_found(args.len().to_string()),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return None;
        }
        let typed: Vec<Option<Expr>> = action
            .params
            .iter()
            .zip(args)
            .map(|(param, arg)| match self.resolve(&param.ty) {
                Some(ty) => self.check(cx, scope, arg, &ty).expr,
                None => {
                    self.infer(cx, scope, arg, true);
                    None
                }
            })
            .collect();
        typed.into_iter().collect()
    }

    /// The action, constructor or deletion `name` of `aggregate`, or
    /// `None` when it is reported (`E0228`).
    fn named_action(
        &mut self,
        path: &str,
        aggregate: &str,
        name: &Name,
        creating: bool,
    ) -> Option<&'a Action> {
        let aggregate_path = self.declared.get(aggregate)?.path;
        match self.action_of(aggregate_path, aggregate, &name.text) {
            Ok(action) => Some(action),
            Err(true) => None,
            Err(false) => {
                let candidates = self.action_names(aggregate_path, aggregate, |a| {
                    (a.kind == ActionKind::New) == creating
                });
                let what = if creating { "constructor" } else { "action" };
                self.report(
                    Diagnostic::new(
                        Code::UnknownAction,
                        path,
                        name.span,
                        format!("`{aggregate}` has no {what} `{}`", name.text),
                    )
                    .with_expected(format!("a {what} of `{aggregate}`"))
                    .with_found(name.text.clone())
                    .with_fix(suggestion(name, candidates)),
                );
                None
            }
        }
    }

    /// The constructor `name` of `owner`, by its place among them.
    pub(super) fn constructor(&self, owner: &str, name: &str) -> Option<usize> {
        (self.constructors.iter())
            .position(|(_, a)| a.aggregate.text == owner && a.name.text == name)
    }

    /// Works out what the constructors give whose returns have a known type
    /// by now, a value or an `Unidentified<...>` of it (SPEC.md §7.34.2);
    /// whether that is one more. This only works out types: what it reports
    /// and records is dropped, and every constructor is checked later.
    pub(super) fn what_constructors_give(&mut self, cx: &Cx<'_, 'a>) -> bool {
        let mut progress = false;
        for k in 0..self.constructors.len() {
            if self.gives[k].is_some() {
                continue;
            }
            let given = self.returned_by(cx, k).0;
            progress |= given.is_some();
            self.gives[k] = given;
        }
        progress
    }

    /// Those left call each other in a circle, which is reported with what
    /// they make, or have a report where they return: then nothing is known
    /// of what they give, nor of what one that waits for them does.
    pub(super) fn left_without_type(&mut self, cx: &Cx<'_, 'a>) {
        let left: Vec<usize> = (0..self.constructors.len())
            .filter(|k| self.gives[*k].is_none())
            .collect();
        let read: Vec<_> = left.iter().map(|k| self.returned_by(cx, *k)).collect();
        let mut broken: Vec<bool> = read
            .iter()
            .map(|(_, waits, clean)| !clean || waits.is_empty())
            .collect();
        while let Some(at) = (0..left.len()).find(|i| {
            let waits = |j: usize| read[*i].1.contains(&left[j]);
            !broken[*i] && (0..left.len()).any(|j| broken[j] && waits(j))
        }) {
            broken[at] = true;
        }
        for (k, broken) in left.into_iter().zip(broken) {
            if !broken {
                self.gives[k] = Some(self.whole(&self.constructors[k].1.aggregate.text));
            }
        }
        self.gives_known = true;
    }

    /// The type of the first return of constructor `k` whose type is known,
    /// the constructors it calls of which that is not known yet, and whether
    /// nothing in it is reported.
    fn returned_by(&mut self, cx: &Cx<'_, 'a>, k: usize) -> (Option<Ty>, HashSet<usize>, bool) {
        let (path, action) = self.constructors[k];
        let saved = self.save();
        self.returned = None;
        self.waits.clear();
        self.body_of(cx, path, action);
        let clean = self.out.len() == saved.added.out;
        self.restore(saved);
        let given = self.returned.take();
        (
            given.filter(|ty| self.gives_owner(action, ty)),
            std::mem::take(&mut self.waits),
            clean,
        )
    }

    /// Whether a constructor may give a `ty`: what it is of, with its
    /// identity or without.
    pub(super) fn gives_owner(&self, action: &Action, ty: &Ty) -> bool {
        let owner = &action.aggregate.text;
        *ty == self.whole(owner) || matches!(ty, Ty::Unidentified(of) if of == owner)
    }

    /// `Order.create(args)` (SPEC.md §7.25.1): a call of a constructor, an
    /// expression like the call of any function.
    pub(super) fn constructor_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
    ) -> Typed {
        let ValueExprKind::Operation {
            effect: owner,
            name,
            args,
            close,
        } = &value.kind
        else {
            unreachable!("a constructor call");
        };
        let found = self.named_action(scope.path, &owner.text, name, true);
        let place = found.and_then(|_| self.constructor(&owner.text, &name.text));
        let (Some(action), Some(place)) = (found, place) else {
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            if let Some(action) = found.filter(|a| a.kind != ActionKind::New) {
                self.report(
                    Diagnostic::new(
                        Code::ActionFormMismatch,
                        scope.path,
                        name.span,
                        format!(
                            "`{}` is not a constructor; it is called on an aggregate or an \
                             entity that is there",
                            action.dotted_name()
                        ),
                    )
                    .with_expected("a constructor")
                    .with_found(name.text.clone()),
                );
            }
            // What it would make is known.
            let owner = owner.text.clone();
            let ty = match self.is_entity(&owner) {
                true => Ty::EntityRef(owner),
                false => Ty::Aggregate(owner),
            };
            return Typed::of(ty, None);
        };
        let written = args.iter().map(|arg| arg.span);
        let args = self.action_args(cx, scope, action, args, *close);
        if self.gives[place].is_none() {
            self.waits.insert(place);
        }
        let function = self.instance_base + place;
        let written = self.places(written);
        Typed {
            ty: self.gives[place].clone(),
            expr: args.map(|args| {
                let call = Expr::Call {
                    function,
                    args,
                    written,
                };
                self.at(name.span, call)
            }),
        }
    }

    /// The slot of an aggregate that `target` names, for an action or
    /// `insert`, its type and where it is named (SPEC.md §7.28.2). What no
    /// name holds has one here already (`crate::steps`).
    fn aggregate_let(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        target: &ValueExpr,
    ) -> Option<(usize, String, usize)> {
        let typed = self.infer(cx, scope, target, false);
        let ty = typed.ty?;
        match (typed.expr.as_ref().and_then(read_slot), ty) {
            (Some((k, at)), Ty::Aggregate(aggregate)) => Some((k, aggregate, at)),
            (_, Ty::Unidentified(aggregate)) => {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        target.span,
                        format!(
                            "an `Unidentified<{aggregate}>` takes no action before a store \
                             holds it; use the `{aggregate}` that `insert` gives"
                        ),
                    )
                    .with_expected(format!("a `{aggregate}`"))
                    .with_found(format!("`Unidentified<{aggregate}>`")),
                );
                None
            }
            (_, ty) => {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        target.span,
                        "expected an aggregate (made by a constructor or given by a store)",
                    )
                    .with_expected("an aggregate")
                    .with_found(format!("`{}`", ty_text(&ty))),
                );
                None
            }
        }
    }

    /// Whether `name` is a deletion of `aggregate`.
    pub(super) fn is_deletion(&self, aggregate: &str, name: &str) -> bool {
        (self.declared.get(aggregate))
            .and_then(|declared| self.action_of(declared.path, aggregate, name).ok())
            .is_some_and(|action| action.kind == ActionKind::Delete)
    }

    /// `let gone := order.purge()` (SPEC.md §7.16.3): the call, and the slot
    /// of what is deleted.
    pub(super) fn deletion_let(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
        declared: Option<Option<Ty>>,
    ) -> Option<(Stmt, usize)> {
        let act = self.action_call(cx, scope, value)?;
        let Stmt::Act {
            slot, aggregate, ..
        } = &act
        else {
            unreachable!("a deletion");
        };
        let gives = Ty::Deleted(aggregate.clone());
        match declared {
            None => {}
            Some(None) => return None,
            Some(Some(written)) if written == gives => {}
            Some(Some(written)) => {
                let found = format!("`{}`", ty_text(&written));
                self.type_mismatch(scope, value, &format!("`{}`", ty_text(&gives)), &found);
                return None;
            }
        }
        let slot = *slot;
        Some((act, slot))
    }

    /// `x.name(args)` (SPEC.md §7.28.2), on its own or, of a deletion, with
    /// what it gives kept in a `let` (§7.16.3).
    pub(super) fn action_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
    ) -> Option<Stmt> {
        let ValueExprKind::FieldCall {
            of,
            field: name,
            args,
            close,
        } = &value.ungrouped().kind
        else {
            unreachable!("an action call");
        };
        let target = Name {
            text: match &of.ungrouped().kind {
                ValueExprKind::Name(name) => name.clone(),
                _ => of.path_text().unwrap_or_else(|| "value".to_string()),
            },
            span: of.span,
        };
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        // A call of a list or an action changes what it is of.
        if of.constant().is_some() {
            self.not_owned(scope, of);
            skip(self);
            return None;
        }
        // `tags.append(x)` of a list that no aggregate holds.
        if let Some(Ty::List(_)) = self.peek(cx, scope, of) {
            let name = &name.text;
            let (list, instead) = match &of.ungrouped().kind {
                ValueExprKind::Name(list) => (
                    list.clone(),
                    format!("here a `var` gets a new one: `{list} := {list} |> {name}(...)`"),
                ),
                _ => (
                    of.path_text().unwrap_or_else(|| "list".to_string()),
                    format!("elsewhere `list |> {name}(...)` gives a new one"),
                ),
            };
            self.report(
                Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    value.span,
                    format!(
                        "a list changes in place only as a field of the aggregate an action is \
                         of; {instead}"
                    ),
                )
                .with_found(format!("{list}.{name}(...)")),
            );
            skip(self);
            return None;
        }
        // A place that starts with no name there is.
        if self.effects.is_none()
            && let Some(root) = root(of)
            && scope.named(&root.text).is_none()
        {
            self.report(self.unknown_name(scope, &root));
            skip(self);
            return None;
        }
        if self.effects.is_none() {
            let found = Diagnostic::new(
                Code::ActionFormMismatch,
                scope.path,
                target.span,
                match scope.acting {
                    Some(_) => {
                        "an action changes only its own aggregate; a command calls the actions of \
                         several"
                    }
                    None => "only a command calls the actions of an aggregate",
                },
            )
            .with_found(format!("{}.{}(...)", target.text, name.text));
            self.report(found);
            skip(self);
            return None;
        }
        let Some((slot, aggregate, at)) = self.aggregate_let(cx, scope, of) else {
            skip(self);
            return None;
        };
        let Some(action) = self.named_action(scope.path, &aggregate, name, false) else {
            skip(self);
            return None;
        };
        let problem = match action.kind {
            ActionKind::New => Some((
                Code::ActionFormMismatch,
                format!(
                    "`{}` is a constructor; it creates an aggregate: write `let x := {}(...)`",
                    action.dotted_name(),
                    action.dotted_name()
                ),
            )),
            _ => None,
        };
        if let Some((code, message)) = problem {
            self.report(
                Diagnostic::new(code, scope.path, name.span, message).with_found(name.text.clone()),
            );
            skip(self);
            return None;
        }
        let written = self.places(args.iter().map(|arg| arg.span));
        let args = self.action_args(cx, scope, action, args, *close)?;
        self.sites.push(name.span);
        Some(Stmt::Act {
            written,
            slot,
            aggregate,
            action: name.text.clone(),
            args,
            site: self.sites.len() - 1,
            at,
            near: Near::default(),
        })
    }

    /// The operation `name` of the store `effect`, or `None` when it is
    /// reported (SPEC.md §7.28.1).
    pub(super) fn store_operation(
        &mut self,
        path: &str,
        effect: &Name,
        name: &Name,
    ) -> Option<StoreOp> {
        let operation = format!("{}.{}", effect.text, name.text);
        if !self.effect_in_scope(path, effect, &operation) {
            return None;
        }
        self.mark_used(effect);
        let found = self.library.store_operation(&effect.text, &name.text);
        if found.is_none() {
            let operations: Vec<&str> = self.library.operations(&effect.text).collect();
            self.report(
                Diagnostic::new(
                    Code::UnknownAction,
                    path,
                    name.span,
                    format!(
                        "the effect `{}` has no operation `{}`",
                        effect.text, name.text
                    ),
                )
                .with_expected(format!("an operation of `{}`", effect.text))
                .with_found(name.text.clone())
                .with_fix(suggestion(name, operations)),
            );
        }
        found
    }

    pub(super) fn argument_count(
        &mut self,
        path: &str,
        operation: &str,
        close: Span,
        want: usize,
        got: usize,
    ) {
        self.report(
            Diagnostic::new(
                Code::ArgumentCount,
                path,
                close,
                format!("`{operation}` takes {want} argument(s), found {got}"),
            )
            .with_expected(want.to_string())
            .with_found(got.to_string()),
        );
    }

    /// Reports an `insert` of an `Unidentified<...>` whose identity is not the
    /// store's to give: it gives none, or the identity is another type or has
    /// rules that a given one may break (SPEC.md §7.34.3).
    fn cannot_give(
        &mut self,
        path: &str,
        at: Span,
        effect: &Name,
        operation: &str,
        aggregate: &str,
    ) -> bool {
        let Some(gives) = self.library.store_gives(&effect.text) else {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    path,
                    at,
                    format!(
                        "`{}` gives no identities: `{operation}` takes an aggregate that has \
                         its identity, not an `Unidentified<{aggregate}>`",
                        effect.text
                    ),
                )
                .with_expected(format!("`{aggregate}`"))
                .with_found(format!("`Unidentified<{aggregate}>`")),
            );
            return true;
        };
        let held = self
            .declared_identity(aggregate)
            .and_then(|field| self.resolve(&field.ty));
        let Some(held) = held.filter(|held| *held != gives) else {
            return false;
        };
        let (held, gives) = (ty_text(&held), ty_text(&gives));
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                path,
                at,
                format!(
                    "`{}` gives identities that are an `{gives}`, and the identity of \
                     `{aggregate}` is a `{held}`: make it with its identity, or give it one \
                     with `withIdentity`",
                    effect.text
                ),
            )
            .with_expected(format!("an aggregate whose identity is an `{gives}`"))
            .with_found(format!(
                "`Unidentified<{aggregate}>`, identified by a `{held}`"
            )),
        );
        true
    }

    /// `FileDb.insert(x)`, `FileDb.save(x)` or `FileDb.delete(x.purge())` as a
    /// statement of its own (SPEC.md §7.28.3).
    pub(super) fn store_statement(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
    ) -> Option<Stmt> {
        let ValueExprKind::Operation {
            effect,
            name,
            args,
            close,
        } = &value.ungrouped().kind
        else {
            unreachable!("an operation call");
        };
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        let Some(op) = self.store_operation(scope.path, effect, name) else {
            skip(self);
            return None;
        };
        let operation = format!("{}.{}", effect.text, name.text);
        if op == StoreOp::Delete {
            let [given] = args.as_slice() else {
                self.argument_count(scope.path, &operation, *close, 1, args.len());
                skip(self);
                return None;
            };
            return self.store_delete(cx, scope, effect, &operation, given);
        }
        if !matches!(op, StoreOp::Insert | StoreOp::Save) {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    value.span,
                    format!(
                        "`{operation}` gives a value, and its value must be named: `let x := \
                         {operation}(...)`"
                    ),
                )
                .with_expected("a `let`, a `var` or an assignment that names the value")
                .with_found(format!("{operation}(...) as a statement")),
            );
            skip(self);
            return None;
        }
        let [aggregate] = args.as_slice() else {
            self.argument_count(scope.path, &operation, *close, 1, args.len());
            skip(self);
            return None;
        };
        // An `Unidentified<...>` comes back as the aggregate, which is
        // named (SPEC.md §7.34.3).
        if let Some(Ty::Unidentified(name)) = self.peek(cx, scope, aggregate) {
            if op == StoreOp::Save {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        aggregate.span,
                        format!(
                            "`{operation}` keeps the `{name}` the store has with the same \
                             identity, and an `Unidentified<{name}>` has none: give it to `insert`"
                        ),
                    )
                    .with_expected(format!("`{name}`"))
                    .with_found(format!("`Unidentified<{name}>`")),
                );
                skip(self);
                return None;
            }
            if self.cannot_give(scope.path, aggregate.span, effect, &operation, &name) {
                skip(self);
                return None;
            }
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    value.span,
                    format!(
                        "`{operation}` of an `Unidentified<{name}>` gives the `{name}` with \
                         its identity; name it: `let x := {operation}(...)`"
                    ),
                )
                .with_expected("a `let` that names the aggregate")
                .with_found(format!("{operation}(...) as a statement")),
            );
            skip(self);
            return None;
        }
        let (slot, aggregate, at) = self.aggregate_let(cx, scope, aggregate)?;
        Some(Stmt::Store {
            store: effect.text.clone(),
            op,
            slot,
            aggregate,
            id: None,
            at,
            near: Near::default(),
        })
    }

    /// `FileDb.delete(gone)` (SPEC.md §7.28.3), where `gone` names what a
    /// deletion gave: the aggregate is taken out of that store. Only
    /// a deletion gives what `delete` takes, so nothing leaves a store
    /// without a deletion whose rules held; an aggregate no store holds ends
    /// with its deletion alone (SPEC.md §7.16.2).
    fn store_delete(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        effect: &Name,
        operation: &str,
        given: &ValueExpr,
    ) -> Option<Stmt> {
        let held = match &given.ungrouped().kind {
            ValueExprKind::Name(name) => scope.named(name),
            _ => None,
        };
        let Some((place @ super::Place::Let(slot), Some(Ty::Deleted(aggregate)))) = held else {
            // What was reported already has no type.
            if let Some(found) = self.infer(cx, scope, given, false).ty
                && !matches!(found, Ty::Deleted(_))
            {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        given.span,
                        format!(
                            "`{operation}` takes what a deletion gives, as in \
                             `{operation}(order.purge())`"
                        ),
                    )
                    .with_expected("what a deletion of an aggregate gives")
                    .with_found(format!("`{}`", ty_text(&found))),
                );
            }
            return None;
        };
        let ValueExprKind::Name(name) = &given.ungrouped().kind else {
            unreachable!("a name");
        };
        let ty = Ty::Deleted(aggregate.clone());
        let read = self.read(given.span, name, place, Some(&ty));
        Some(Stmt::Store {
            store: effect.text.clone(),
            op: StoreOp::Delete,
            slot,
            aggregate,
            id: None,
            at: read_slot(&read).expect("a place").1,
            near: Near::default(),
        })
    }

    /// `let x := FileDb.get(id)`, `exists(id)` or, with the type written,
    /// `all()` (SPEC.md §7.28.3): the statement and the let's type.
    /// `declared`: the type written, `Some(None)` when it did not resolve.
    #[allow(clippy::too_many_arguments)]
    /// `let order := withIdentity(unidentified, identity)` (SPEC.md
    /// §7.34.7): the aggregate the `Unidentified<...>` becomes with the
    /// identity given. It is not in a store.
    pub(super) fn identify_let(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
        declared: Option<Option<Ty>>,
        slot: usize,
    ) -> (Option<Stmt>, Option<Ty>) {
        let ValueExprKind::Call { name, args, close } = &value.ungrouped().kind else {
            unreachable!("a call");
        };
        let [given, identity] = args.as_slice() else {
            self.argument_count(scope.path, &name.text, *close, 2, args.len());
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return (None, declared.flatten());
        };
        let Some(Ty::Unidentified(aggregate)) = self.peek(cx, scope, given) else {
            let found = self.infer(cx, scope, given, false).ty;
            if let Some(found) = found {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        given.span,
                        format!(
                            "`{}` takes an `Unidentified<...>`, not `{}`",
                            name.text,
                            ty_text(&found)
                        ),
                    )
                    .with_expected("an `Unidentified<...>`")
                    .with_found(format!("`{}`", ty_text(&found))),
                );
            }
            self.infer(cx, scope, identity, true);
            return (None, declared.flatten());
        };
        let ty = Ty::Aggregate(aggregate.clone());
        let typed = self.infer(cx, scope, given, false);
        let expected = self
            .declared_identity(&aggregate)
            .and_then(|field| self.resolve(&field.ty))
            .map(|base| match base {
                identity @ Ty::Identity { .. } => identity,
                base => Ty::Identity {
                    entity: aggregate.clone(),
                    base: Box::new(base),
                },
            });
        let id = match expected {
            Some(expected) => self.check(cx, scope, identity, &expected).expr,
            None => None,
        };
        let Some((source, at)) = typed.expr.as_ref().and_then(read_slot) else {
            return (None, Some(ty));
        };
        if let Some(Some(written)) = &declared
            && whole_aggregate(written).as_deref() != Some(aggregate.as_str())
        {
            let found = format!("`{}`", ty_text(written));
            self.type_mismatch(scope, value, &format!("`{aggregate}`"), &found);
            return (None, Some(written.clone()));
        }
        let stmt = id.map(|identity| Stmt::Identify {
            slot,
            source,
            aggregate,
            identity,
            at,
        });
        (stmt, Some(ty))
    }

    pub(super) fn store_let(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
        declared: Option<Option<Ty>>,
        slot: usize,
    ) -> (Option<Stmt>, Option<Ty>) {
        let ValueExprKind::Operation {
            effect,
            name,
            args,
            close,
        } = &value.ungrouped().kind
        else {
            unreachable!("an operation call");
        };
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        let Some(op) = self.store_operation(scope.path, effect, name) else {
            skip(self);
            return (None, declared.flatten());
        };
        let operation = format!("{}.{}", effect.text, name.text);
        let mismatch = |checker: &mut Self, expected: String, found: &Ty| {
            checker.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    value.span,
                    format!("`{operation}` gives {expected}, not `{}`", ty_text(found)),
                )
                .with_expected(expected.clone())
                .with_found(format!("`{}`", ty_text(found))),
            );
        };
        match op {
            // `let order := FileDb.insert(unidentified)` (SPEC.md §7.34.3).
            StoreOp::Insert | StoreOp::Assign
                if let [given] = args.as_slice()
                    && let Some(Ty::Unidentified(aggregate)) = self.peek(cx, scope, given) =>
            {
                let ty = Ty::Aggregate(aggregate.clone());
                let typed = self.infer(cx, scope, given, false);
                let Some((source, at)) = typed.expr.as_ref().and_then(read_slot) else {
                    return (None, Some(ty));
                };
                if self.cannot_give(scope.path, given.span, effect, &operation, &aggregate) {
                    return (None, Some(ty));
                }
                if let Some(Some(written)) = &declared
                    && whole_aggregate(written).as_deref() != Some(aggregate.as_str())
                {
                    mismatch(self, format!("`{aggregate}`"), written);
                    return (None, Some(written.clone()));
                }
                let stmt = Stmt::Store {
                    store: effect.text.clone(),
                    op: StoreOp::Assign,
                    slot,
                    aggregate,
                    id: Some(Expr::Let(source)),
                    at,
                    near: Near::default(),
                };
                (Some(stmt), Some(ty))
            }
            // What it is given has a report, so what it gives is not known.
            StoreOp::Insert | StoreOp::Assign
                if let [given] = args.as_slice()
                    && self.infer(cx, scope, given, false).ty.is_none() =>
            {
                (None, declared.flatten())
            }
            StoreOp::Insert | StoreOp::Save | StoreOp::Assign | StoreOp::Delete => {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        value.span,
                        format!("`{operation}` gives no value; call it as a statement of its own"),
                    )
                    .with_expected("a value")
                    .with_found(format!("{operation}(...), which gives none")),
                );
                skip(self);
                (None, declared.flatten())
            }
            StoreOp::Get | StoreOp::Exists => {
                let [id] = args.as_slice() else {
                    self.argument_count(scope.path, &operation, *close, 1, args.len());
                    skip(self);
                    return (None, declared.flatten());
                };
                let typed = self.infer(cx, scope, id, false);
                let aggregate = match &typed.ty {
                    Some(ty) if let Some(aggregate) = self.identity_of_aggregate(ty) => aggregate,
                    Some(other) => {
                        self.report(
                            Diagnostic::new(
                                Code::TypeMismatch,
                                scope.path,
                                id.span,
                                format!(
                                    "`{operation}` takes the id of an aggregate, an \
                                     `Identity<...>`, not `{}`",
                                    ty_text(other)
                                ),
                            )
                            .with_expected("`Identity<Aggregate>`")
                            .with_found(format!("`{}`", ty_text(other))),
                        );
                        return (None, declared.flatten());
                    }
                    None => return (None, declared.flatten()),
                };
                let ty = match op {
                    StoreOp::Get => Ty::Aggregate(aggregate.clone()),
                    _ => Ty::Bool,
                };
                // A type written says the same (`let o: Order := ...`).
                let written = match (&declared, op) {
                    (Some(Some(written)), StoreOp::Get)
                        if whole_aggregate(written).as_deref() == Some(aggregate.as_str()) =>
                    {
                        None
                    }
                    (Some(Some(Ty::Bool)), StoreOp::Exists) | (None, _) | (Some(None), _) => None,
                    (Some(Some(other)), _) => Some(other.clone()),
                };
                if let Some(other) = written {
                    let expected = match op {
                        StoreOp::Get => format!("`{aggregate}`"),
                        _ => "`Bool`".to_string(),
                    };
                    mismatch(self, expected, &other);
                    return (None, Some(other));
                }
                let stmt = typed.expr.map(|id| Stmt::Store {
                    store: effect.text.clone(),
                    op,
                    slot,
                    aggregate,
                    id: Some(id),
                    at: 0,
                    near: Near::default(),
                });
                (stmt, Some(ty))
            }
            StoreOp::All => {
                if !args.is_empty() {
                    self.argument_count(scope.path, &operation, *close, 0, args.len());
                    skip(self);
                    return (None, declared.flatten());
                }
                let aggregate = match &declared {
                    None => {
                        // The place that reads it may say.
                        self.unlisted.insert(slot, None);
                        let stmt = Stmt::Store {
                            store: effect.text.clone(),
                            op,
                            slot,
                            aggregate: String::new(),
                            id: None,
                            at: 0,
                            near: Near::default(),
                        };
                        return (Some(stmt), None);
                    }
                    Some(None) => return (None, None),
                    Some(Some(Ty::List(element))) => match whole_aggregate(element) {
                        Some(aggregate) => aggregate,
                        None => {
                            mismatch(
                                self,
                                "a `List` of an aggregate".to_string(),
                                declared.as_ref().and_then(Option::as_ref).expect("written"),
                            );
                            return (None, None);
                        }
                    },
                    Some(Some(other)) => {
                        let other = other.clone();
                        mismatch(self, "a `List` of an aggregate".to_string(), &other);
                        return (None, None);
                    }
                };
                let ty = Ty::List(Box::new(Ty::Aggregate(aggregate.clone())));
                let stmt = Stmt::Store {
                    store: effect.text.clone(),
                    op,
                    slot,
                    aggregate,
                    id: None,
                    at: 0,
                    near: Near::default(),
                };
                (Some(stmt), Some(ty))
            }
        }
    }

    /// Whether `owner` declares `name`: a field, a dimension, or a field of
    /// one of its states.
    pub(super) fn has_part(&self, owner: &str, name: &str) -> bool {
        let Some(declared) = self.declared.get(owner) else {
            return false;
        };
        let decl = declared.decl;
        let states = decl.dimensions.iter().flat_map(|d| &d.states);
        (decl.fields.iter().map(|f| &f.name))
            .chain(decl.dimensions.iter().map(|d| &d.name))
            .chain(states.flat_map(|s| s.fields.iter().map(|f| &f.name)))
            .any(|n| n.text == name)
    }

    /// A field of an aggregate (SPEC.md §7.28.2): not one of its
    /// dimensions.
    pub(super) fn aggregate_field(
        &mut self,
        scope: &Scope<'_>,
        typed: Typed,
        aggregate: &str,
        (place, field): (Option<&ValueExpr>, &Name),
    ) -> Typed {
        let Some(declared) = self.declared.get(aggregate) else {
            return Typed::failed();
        };
        let decl = declared.decl;
        let unidentified = matches!(typed.ty, Some(Ty::Unidentified(_)));
        let position = decl.fields.iter().position(|f| f.name.text == field.text);
        // An `Unidentified<...>` has every field but the identity (SPEC.md
        // §7.34.4).
        if unidentified
            && let Some(index) = position
            && decl.fields[index].identity.is_some()
        {
            self.report(
                Diagnostic::new(
                    Code::UnknownField,
                    scope.path,
                    field.span,
                    format!(
                        "an `Unidentified<{aggregate}>` has no `{}` yet: a store gives it, \
                         and `insert` gives the `{aggregate}` that has it",
                        field.text
                    ),
                )
                .with_expected(format!("a field of `Unidentified<{aggregate}>`"))
                .with_found(field.text.clone()),
            );
            return Typed::failed();
        }
        let Some(index) = position else {
            if let Some(of) = &typed.expr
                && let Some((ty, read)) =
                    self.state_field(scope, aggregate, of.clone(), &field.text)
            {
                return Typed::of(ty, Some(read));
            }
            if !decl.has_broken_members {
                self.no_field(scope.path, aggregate, decl, (place, field));
            }
            return Typed::failed();
        };
        // The identity reads as an `Identity<Aggregate>`, never as its base
        // (SPEC.md §7.33.2).
        let ty = self.resolve(&decl.fields[index].ty);
        let ty = match decl.fields[index].identity {
            Some(_) => ty.map(|base| Ty::Identity {
                entity: aggregate.to_string(),
                base: Box::new(base),
            }),
            None => ty,
        };
        Typed {
            ty,
            expr: typed.expr.map(|of| Expr::AggregateField {
                of: Box::new(of),
                aggregate: aggregate.to_string(),
                field: index,
            }),
        }
    }

    /// A field of an entity (SPEC.md §7.45.8): what an item of an owned
    /// list gives, as in `lines |> all(lambda line => line.quantity > 0)`.
    /// Its identity reads as its `Identity`, its owned lists as lists of
    /// its entities.
    pub(super) fn entity_field(
        &mut self,
        scope: &Scope<'_>,
        typed: Typed,
        entity: &str,
        (place, field): (Option<&ValueExpr>, &Name),
    ) -> Typed {
        let Some(declared) = self.declared.get(entity) else {
            return Typed::failed();
        };
        let decl = declared.decl;
        let Some(index) = decl.fields.iter().position(|f| f.name.text == field.text) else {
            if let Some(of) = &typed.expr
                && let Some((ty, read)) = self.state_field(scope, entity, of.clone(), &field.text)
            {
                return Typed::of(ty, Some(read));
            }
            if !decl.has_broken_members {
                self.no_field(scope.path, entity, decl, (place, field));
            }
            return Typed::failed();
        };
        let ty = self.resolve(&decl.fields[index].ty);
        let ty = match decl.fields[index].identity {
            Some(_) => ty.map(|base| Ty::Identity {
                entity: entity.to_string(),
                base: Box::new(base),
            }),
            None => ty,
        };
        Typed {
            ty,
            expr: typed.expr.map(|of| Expr::EntityField {
                of: Box::new(of),
                entity: entity.to_string(),
                field: index,
            }),
        }
    }
}

/// `E0249`: nothing at `span` says which aggregates a store's `all` gives.
pub(super) fn which_aggregates(path: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::TypeNotKnown,
        path,
        span,
        "nothing here says which aggregates the store gives; write the type: `let orders: \
         List<Order> := FileDb.all()`",
    )
    .with_found("all()")
}

/// The list of a store in `slot` is of `aggregate`.
pub(super) fn now_listed(block: &mut [Stmt], slot: usize, aggregate: &str) {
    for statement in block {
        if let Stmt::Store {
            slot: at,
            aggregate: of,
            ..
        } = statement
            && *at == slot
        {
            *of = aggregate.to_string();
        }
        (statement.blocks_mut().into_iter()).for_each(|b| now_listed(b, slot, aggregate));
    }
}
