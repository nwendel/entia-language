//! Aggregates and stores in a command (SPEC.md §7.28): a
//! constructor in a `let`, an action called on a `let`, the operations of
//! `FileDb` and `MemoryDb`, and `for each` over a list.

use super::{Cx, Scope, Typed, ty_text, whole_aggregate};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Expr, FnStmt as Stmt};
use crate::standard::StoreOp;
use crate::suggestion;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Action, ActionKind, DeclKind, Name, ValueExpr, ValueExprKind};

/// Whether a type has an aggregate itself in it (SPEC.md §7.28.2).
pub(super) fn mentions_aggregate(ty: &Ty) -> bool {
    match ty {
        Ty::Aggregate(_) | Ty::Unidentified(_) => true,
        Ty::List(inner) | Ty::Option(inner) => mentions_aggregate(inner),
        _ => false,
    }
}

impl<'a> Checker<'a> {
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

    /// A value of the expression whose type is an aggregate where only a
    /// `let`, a receiver, a field and `insert` may have one (SPEC.md
    /// §7.28.2).
    pub(super) fn aggregate_elsewhere(&mut self, path: &str, span: Span, ty: &Ty) {
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                path,
                span,
                format!(
                    "an aggregate is named only by a constructor or a store (`let x := \
                     {name}.create(...)`, `let x := FileDb.get(id)`); here `{}` is not allowed",
                    ty_text(ty),
                    name = match ty {
                        Ty::Aggregate(name) | Ty::Unidentified(name) => name.as_str(),
                        _ => "Order",
                    }
                ),
            )
            .with_expected("a value")
            .with_found(ty_text(ty)),
        );
    }

    fn reserved_here(&mut self, path: &str, span: Span, message: String, construct: &str) {
        self.report(
            Diagnostic::new(Code::NotYetSupported, path, span, message)
                .with_found(construct.to_string()),
        );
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
                    a.private.is_none() && (a.kind == ActionKind::New) == creating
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

    /// `let x := Aggregate.name(args)` (SPEC.md §7.28.2), or `let x :=
    /// Entity.name(args)` (§7.54): the statement and the let's type.
    pub(super) fn construct(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
        slot: usize,
        var: bool,
    ) -> (Option<Stmt>, Option<Ty>) {
        let ValueExprKind::Operation {
            effect: aggregate,
            name,
            args,
            close,
        } = &value.ungrouped().kind
        else {
            unreachable!("a constructor call");
        };
        // A constructor that leaves the identity to a store makes an
        // `Unidentified<...>` (SPEC.md §7.34.2).
        let unidentified = self
            .declared
            .get(aggregate.text.as_str())
            .and_then(|d| self.action_of(d.path, &aggregate.text, &name.text).ok())
            .is_some_and(|action| super::bodies::unidentified(&action.body));
        // An entity is made the same way (SPEC.md §7.54).
        let entity = self.is_entity(&aggregate.text);
        let ty = match (entity, unidentified) {
            (true, _) => Ty::EntityRef(aggregate.text.clone()),
            (false, true) => Ty::Unidentified(aggregate.text.clone()),
            (false, false) => Ty::Aggregate(aggregate.text.clone()),
        };
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        let what = match entity {
            true => "an entity",
            false => "an aggregate",
        };
        if self.effects.is_none() {
            let (message, construct) = match entity {
                true => (
                    "a function has no entities; a command makes them",
                    "entities in a function",
                ),
                false => (
                    "a function does not create aggregates; a command does",
                    "aggregates in a function",
                ),
            };
            self.reserved_here(scope.path, aggregate.span, message.to_string(), construct);
            skip(self);
            return (None, None);
        }
        if var {
            self.reserved_here(
                scope.path,
                aggregate.span,
                format!("{what} is held by a `let` so far, not a `var`"),
                match entity {
                    true => "a var of an entity",
                    false => "a var of an aggregate",
                },
            );
            skip(self);
            return (None, Some(ty));
        }
        let Some(action) = self.named_action(scope.path, &aggregate.text, name, true) else {
            skip(self);
            return (None, Some(ty));
        };
        if action.kind != ActionKind::New {
            self.report(
                Diagnostic::new(
                    Code::ActionFormMismatch,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is not a constructor; `let` makes {what} with a constructor",
                        action.dotted_name()
                    ),
                )
                .with_expected("a constructor")
                .with_found(name.text.clone()),
            );
            skip(self);
            return (None, Some(ty));
        }
        let args = self.action_args(cx, scope, action, args, *close);
        if !entity {
            self.made_slots.insert(slot);
        }
        self.sites.push(name.span);
        let site = self.sites.len() - 1;
        let stmt = args.map(|args| Stmt::Make {
            slot,
            owner: aggregate.text.clone(),
            create: name.text.clone(),
            args,
            site,
        });
        (stmt, Some(ty))
    }

    /// The let slot of an aggregate that `target` names, for an action or
    /// `insert`: a `let` (not a `var`, a parameter or a loop's name) whose
    /// type is an aggregate (SPEC.md §7.28.2).
    fn aggregate_let(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        target: &ValueExpr,
    ) -> Option<(usize, String)> {
        let typed = self.infer(cx, scope, target, false);
        let ty = typed.ty?;
        let slot = match (&target.ungrouped().kind, typed.expr) {
            (ValueExprKind::Name(_), Some(Expr::Let(k)))
                if !scope.vars.contains(&k) && !self.loop_slots.contains(&k) =>
            {
                Some(k)
            }
            _ => None,
        };
        match (slot, ty) {
            (Some(k), Ty::Aggregate(aggregate)) => Some((k, aggregate)),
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
                        "expected a `let` that holds an aggregate (made by a constructor or \
                         given by a store)",
                    )
                    .with_expected("a `let` that holds an aggregate")
                    .with_found(match ty {
                        Ty::Aggregate(_) => "an aggregate that is not in a `let`".to_string(),
                        ty => format!("`{}`", ty_text(&ty)),
                    }),
                );
                None
            }
        }
    }

    /// `x.name(args)` as a statement of its own (SPEC.md §7.28.2).
    pub(super) fn action_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
    ) -> Option<Stmt> {
        self.action_call_through(cx, scope, value, None)
    }

    /// An action call; `store`: the store operation it is given to, whose
    /// call must be a deletion (SPEC.md §7.28.3).
    fn action_call_through(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
        store: Option<&str>,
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
                _ => "this".to_string(),
            },
            span: of.span,
        };
        let skip = |checker: &mut Self| {
            for arg in args {
                checker.infer(cx, scope, arg, true);
            }
        };
        // `tags.append(x)` of a list that no aggregate holds.
        if let Some(Ty::List(_)) = self.peek(cx, scope, of) {
            let (list, name) = (&target.text, &name.text);
            self.report(
                Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    value.span,
                    format!(
                        "a list changes in place only as a field of the aggregate an action is \
                         of; here a `var` gets a new one: `{list} := {list} |> {name}(...)`"
                    ),
                )
                .with_found(format!("{list}.{name}(...)")),
            );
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
                    None => "only a command calls actions; a function works out a value",
                },
            )
            .with_found(format!("{}.{}(...)", target.text, name.text));
            self.report(found);
            skip(self);
            return None;
        }
        let Some((slot, aggregate)) = self.aggregate_let(cx, scope, of) else {
            skip(self);
            return None;
        };
        let Some(action) = self.named_action(scope.path, &aggregate, name, false) else {
            skip(self);
            return None;
        };
        if let Some(operation) = store
            && action.kind != ActionKind::Delete
        {
            self.not_a_deletion(scope, operation, value);
            skip(self);
            return None;
        }
        let problem = match action.kind {
            ActionKind::New => Some((
                Code::ActionFormMismatch,
                format!(
                    "`{}` is a constructor; it creates an aggregate: write `let x := {}(...)`",
                    action.dotted_name(),
                    action.dotted_name()
                ),
            )),
            // An aggregate a store holds is deleted through that store
            // (SPEC.md §7.28.3); one no store holds is deleted here (SPEC.md
            // §7.16.2).
            ActionKind::Delete if self.held_on_some_paths.contains(&slot) => Some((
                Code::StoreDeletion,
                format!(
                    "a store holds `{target}` on some paths to here and no store on others \
                     (it was inserted inside an `if` or a `when`): delete it on each path",
                    target = target.text
                ),
            )),
            ActionKind::Delete if store.is_some() && self.made_slots.contains(&slot) => Some((
                Code::StoreDeletion,
                format!(
                    "no store holds `{target}`: `{target}.{name}()` alone deletes it",
                    target = target.text,
                    name = name.text
                ),
            )),
            ActionKind::Delete if store.is_none() && !self.made_slots.contains(&slot) => Some((
                Code::StoreDeletion,
                format!(
                    "a store holds `{target}`: give what the deletion gives to that store's \
                     `delete`, `FileDb.delete({target}.{name}())`",
                    target = target.text,
                    name = name.text
                ),
            )),
            ActionKind::Delete if slot < self.loop_floor => Some((
                Code::UsedAfterDelete,
                format!(
                    "`{}` is let outside this loop and would be deleted on every turn",
                    target.text
                ),
            )),
            _ if action.private.is_some() => Some((
                Code::CallsPrivateAction,
                format!(
                    "`{}` is a private action; a command calls only public actions",
                    action.dotted_name()
                ),
            )),
            _ => None,
        };
        if let Some((code, message)) = problem {
            let found = match code {
                Code::StoreDeletion if store.is_some() => {
                    format!(
                        "{}({}.{}())",
                        store.unwrap_or_default(),
                        target.text,
                        name.text
                    )
                }
                Code::StoreDeletion => format!("{}.{}() alone", target.text, name.text),
                _ => name.text.clone(),
            };
            self.report(Diagnostic::new(code, scope.path, name.span, message).with_found(found));
            skip(self);
            return None;
        }
        let args = self.action_args(cx, scope, action, args, *close)?;
        if action.kind == ActionKind::Delete {
            self.deleted_lets.insert(slot, name.span);
        }
        self.sites.push(name.span);
        Some(Stmt::Act {
            slot,
            aggregate,
            action: name.text.clone(),
            args,
            site: self.sites.len() - 1,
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

    /// `FileDb.insert(x)` or `FileDb.delete(x.purge())` as a statement of
    /// its own (SPEC.md §7.28.3).
    pub(super) fn store_statement(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        value: &ValueExpr,
    ) -> Option<Vec<Stmt>> {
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
        if op != StoreOp::Insert {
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
        let (slot, aggregate) = self.aggregate_let(cx, scope, aggregate)?;
        // A store holds it from here on (SPEC.md §7.16.3).
        self.made_slots.remove(&slot);
        Some(vec![Stmt::Store {
            store: effect.text.clone(),
            op,
            slot,
            aggregate,
            id: None,
        }])
    }

    /// `FileDb.delete(order.purge())` (SPEC.md §7.28.3): the deletion runs
    /// on the aggregate a store holds, and what it gives, the aggregate
    /// gone, is taken out of that store. Only a deletion gives what
    /// `delete` takes, so nothing leaves a store without a deletion whose
    /// rules held; an aggregate no store holds ends with its deletion
    /// alone (SPEC.md §7.16.2).
    fn store_delete(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        effect: &Name,
        operation: &str,
        given: &ValueExpr,
    ) -> Option<Vec<Stmt>> {
        if !matches!(given.ungrouped().kind, ValueExprKind::FieldCall { .. }) {
            self.not_a_deletion(scope, operation, given);
            self.infer(cx, scope, given, true);
            return None;
        }
        let act = self.action_call_through(cx, scope, given, Some(operation))?;
        let Stmt::Act {
            slot, aggregate, ..
        } = &act
        else {
            unreachable!("a deletion");
        };
        let delete = Stmt::Store {
            store: effect.text.clone(),
            op: StoreOp::Delete,
            slot: *slot,
            aggregate: aggregate.clone(),
            id: None,
        };
        Some(vec![act, delete])
    }

    /// What a store's `delete` is given is not a call of a deletion.
    fn not_a_deletion(&mut self, scope: &Scope<'_>, operation: &str, given: &ValueExpr) {
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                scope.path,
                given.span,
                format!("`{operation}` takes what a deletion gives: `{operation}(order.purge())`"),
            )
            .with_expected("a call of a deletion of an aggregate")
            .with_found(match &given.ungrouped().kind {
                ValueExprKind::FieldCall { field, .. } => format!("{}(...)", field.text),
                _ => "another value".to_string(),
            }),
        );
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
        var: bool,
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
        let Some(Expr::Let(source)) = typed.expr else {
            return (None, Some(ty));
        };
        if let Some(Some(written)) = &declared
            && whole_aggregate(written).as_deref() != Some(aggregate.as_str())
        {
            let found = format!("`{}`", ty_text(written));
            self.type_mismatch(scope, value, &format!("`{aggregate}`"), &found);
            return (None, Some(written.clone()));
        }
        if var {
            self.reserved_here(
                scope.path,
                name.span,
                "an aggregate is held by a `let` so far, not a `var`".to_string(),
                "a var of an aggregate",
            );
            return (None, Some(ty));
        }
        // It becomes one aggregate: not a second, and not one on every
        // turn of a loop around its `let` (SPEC.md §7.34.4).
        let again = self.inserted_slots.contains(&source);
        if again || source < self.loop_floor {
            let held = scope.lets[source].0;
            self.report(
                Diagnostic::new(
                    Code::InsertedAlready,
                    scope.path,
                    given.span,
                    if again {
                        format!(
                            "`{held}` got its identity before; the aggregate it became is the \
                             one to use"
                        )
                    } else {
                        format!(
                            "`{held}` is made outside this loop and would get an identity on \
                             every turn; make it inside the loop"
                        )
                    },
                )
                .with_found(held.to_string()),
            );
            return (None, Some(ty));
        }
        if id.is_some() {
            self.inserted_slots.insert(source);
            self.made_slots.insert(slot);
        }
        let stmt = id.map(|identity| Stmt::Identify {
            slot,
            source,
            aggregate,
            identity,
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
        var: bool,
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
                let Some(Expr::Let(source)) = typed.expr else {
                    return (None, Some(ty));
                };
                if !self.library.store_assigns(&effect.text) {
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            given.span,
                            format!(
                                "`{}` gives no identities: `{operation}` takes an aggregate \
                                 that has its identity, not an `Unidentified<{aggregate}>`",
                                effect.text
                            ),
                        )
                        .with_expected(format!("`{aggregate}`"))
                        .with_found(format!("`Unidentified<{aggregate}>`")),
                    );
                    return (None, Some(ty));
                }
                if let Some(Some(written)) = &declared
                    && whole_aggregate(written).as_deref() != Some(aggregate.as_str())
                {
                    mismatch(self, format!("`{aggregate}`"), written);
                    return (None, Some(written.clone()));
                }
                if var {
                    self.reserved_here(
                        scope.path,
                        effect.span,
                        "an aggregate is held by a `let` so far, not a `var`".to_string(),
                        "a var of an aggregate",
                    );
                    return (None, Some(ty));
                }
                // It is inserted once: not again, and not on every turn of
                // a loop around its `let` (SPEC.md §7.34.4).
                let again = self.inserted_slots.contains(&source);
                if again || source < self.loop_floor {
                    let name = scope.lets[source].0;
                    self.report(
                        Diagnostic::new(
                            Code::InsertedAlready,
                            scope.path,
                            given.span,
                            if again {
                                format!(
                                    "`{name}` was given to `insert` before; the aggregate it \
                                     became is the one to use"
                                )
                            } else {
                                format!(
                                    "`{name}` is made outside this loop and would be inserted \
                                     on every turn; make it inside the loop"
                                )
                            },
                        )
                        .with_found(name.to_string()),
                    );
                    return (None, Some(ty));
                }
                self.inserted_slots.insert(source);
                self.made_slots.remove(&source);
                let stmt = Stmt::Store {
                    store: effect.text.clone(),
                    op: StoreOp::Assign,
                    slot,
                    aggregate,
                    id: Some(Expr::Let(source)),
                };
                (Some(stmt), Some(ty))
            }
            StoreOp::Insert | StoreOp::Assign | StoreOp::Delete => {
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
                if var && op == StoreOp::Get {
                    self.reserved_here(
                        scope.path,
                        effect.span,
                        "an aggregate is held by a `let` so far, not a `var`".to_string(),
                        "a var of an aggregate",
                    );
                    return (None, Some(ty));
                }
                let stmt = typed.expr.map(|id| Stmt::Store {
                    store: effect.text.clone(),
                    op,
                    slot,
                    aggregate,
                    id: Some(id),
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
                        self.report(
                            Diagnostic::new(
                                Code::TypeNotKnown,
                                scope.path,
                                value.span,
                                format!(
                                    "nothing here says which aggregates `{operation}` gives; \
                                     write the type: `let orders: List<Order> := \
                                     {operation}()`"
                                ),
                            )
                            .with_found(format!("{operation}()")),
                        );
                        return (None, None);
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
                if var {
                    self.reserved_here(
                        scope.path,
                        effect.span,
                        "aggregates are held by a `let` so far, not a `var`".to_string(),
                        "a var of an aggregate",
                    );
                    return (None, Some(ty));
                }
                let stmt = Stmt::Store {
                    store: effect.text.clone(),
                    op,
                    slot,
                    aggregate,
                    id: None,
                };
                (Some(stmt), Some(ty))
            }
        }
    }

    /// A field of an aggregate (SPEC.md §7.28.2): not one of its
    /// dimensions.
    pub(super) fn aggregate_field(
        &mut self,
        scope: &Scope<'_>,
        typed: Typed,
        aggregate: &str,
        of: &ValueExpr,
        field: &Name,
    ) -> Typed {
        let Some(declared) = self.declared.get(aggregate) else {
            return Typed::failed();
        };
        let decl = declared.decl;
        let unidentified = matches!(typed.ty, Some(Ty::Unidentified(_)));
        // What was given to `insert` is not used again (SPEC.md §7.34.4).
        if unidentified
            && let Some(Expr::Let(k)) = typed.expr
            && self.inserted_slots.contains(&k)
        {
            let name = scope.lets[k].0;
            self.report(
                Diagnostic::new(
                    Code::InsertedAlready,
                    scope.path,
                    of.span,
                    format!(
                        "`{name}` was given to `insert` before; the aggregate it became is \
                         the one to use"
                    ),
                )
                .with_found(name.to_string()),
            );
            return Typed::failed();
        }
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
            if !decl.has_broken_members {
                self.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        scope.path,
                        field.span,
                        format!("`{aggregate}` has no field `{}`", field.text),
                    )
                    .with_expected(format!("a field of `{aggregate}`"))
                    .with_found(field.text.clone())
                    .with_fix(suggestion(
                        field,
                        decl.fields.iter().map(|f| f.name.text.as_str()),
                    )),
                );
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
        field: &Name,
    ) -> Typed {
        let Some(declared) = self.declared.get(entity) else {
            return Typed::failed();
        };
        let decl = declared.decl;
        let Some(index) = decl.fields.iter().position(|f| f.name.text == field.text) else {
            if !decl.has_broken_members {
                self.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        scope.path,
                        field.span,
                        format!("`{entity}` has no field `{}`", field.text),
                    )
                    .with_expected(format!("a field of `{entity}`"))
                    .with_found(field.text.clone())
                    .with_fix(suggestion(
                        field,
                        decl.fields.iter().map(|f| f.name.text.as_str()),
                    )),
                );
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

    /// Whether a `let` value of a command names the aggregate in another
    /// let: only a constructor or a store gives one there (SPEC.md
    /// §7.28.2).
    pub(super) fn copies_aggregate(
        &mut self,
        scope: &Scope<'_>,
        value: &ValueExpr,
        ty: &Ty,
    ) -> bool {
        // A function only reads: a `let` there may name a whole aggregate
        // as any value (SPEC.md §7.58.2).
        if self.effects.is_some() && mentions_aggregate(ty) {
            self.aggregate_elsewhere(scope.path, value.span, ty);
            return true;
        }
        false
    }
}
