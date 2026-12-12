//! The data of a change action (SPEC.md §7.12.11): its `let`s, the values
//! given after `:=`, its rules on data and its conditions on data, checked
//! as the expressions of a function whose parameters are the aggregate
//! before the step (read by field name alone) and the action's parameters.

use super::{Cx, Expect, Scope};
use crate::Checker;
use crate::core::{Field, Ty};
use crate::run::{
    ActionData, Expr, FnStmt as Stmt, Function as RunFunction, Refined, Requires as RunRequires,
};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    Action, ActionKind, FieldEdit, LineChange, Name, Stmt as AstStmt, StmtKind, ValueExpr,
    ValueExprKind,
};
use std::collections::{HashMap, HashSet};

/// Whether an action has data of its own to work out.
pub(super) fn has_data(action: &Action) -> bool {
    fn body(stmts: &[AstStmt]) -> bool {
        stmts.iter().any(|s| match &s.kind {
            StmtKind::Let { .. } | StmtKind::Edit(FieldEdit::Compute { .. }) => true,
            StmtKind::Move(m) => !m.computed.is_empty(),
            StmtKind::If(i) => i.data.is_some() || body(&i.then) || body(&i.otherwise),
            StmtKind::ForEach(each) => body(&each.body),
            StmtKind::Line {
                change: LineChange::Move(m),
                ..
            }
            | StmtKind::Each {
                change: LineChange::Move(m),
                ..
            } => !m.computed.is_empty(),
            _ => false,
        })
    }
    !action.data_requires.is_empty() || body(&action.body)
}

impl<'a> Checker<'a> {
    /// The data of a public change action, `None` when it has none or when
    /// something was reported.
    pub(super) fn action_data(
        &mut self,
        path: &'a str,
        action: &'a Action,
        cx: &Cx<'_, 'a>,
    ) -> Option<ActionData> {
        if action.kind != ActionKind::Change || !has_data(action) {
            return None;
        }
        let aggregate = action.aggregate.text.as_str();
        if action.private.is_some() {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    action.name.span,
                    "a private action works with its parameters only for now: no `let`, no \
                     expression after `:=` and no rule or condition on data",
                )
                .with_found("data in private action"),
            );
            return None;
        }
        let declared = self.declared.get(aggregate)?;
        let decl = declared.decl;
        let mut params: Vec<(&'a str, Option<Ty>)> =
            vec![("", Some(Ty::Aggregate(aggregate.to_string())))];
        params.extend(
            action
                .params
                .iter()
                .map(|p| (p.name.text.as_str(), self.resolve(&p.ty))),
        );
        let mut scope = Scope {
            path,
            names: "a parameter, a let or a field of the aggregate",
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: HashSet::new(),
            cases: HashMap::new(),
            fields: Some(aggregate),
        };
        self.sites.clear();
        self.refine_sites.clear();
        self.carried.clear();
        let before = self.out.len();
        // The rules on data read the parameters and the fields.
        let mut rules = Vec::new();
        for rule in &action.data_requires {
            let typed = self.expr(cx, &scope, &rule.expr, Expect::Type(&Ty::Bool));
            rules.push((rule.name.text.clone(), typed.expr));
        }
        let mut first: HashMap<&'a str, Span> = action
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        // A let may not have a field's name: the field is read by it.
        for field in &decl.fields {
            first.insert(field.name.text.as_str(), field.name.span);
        }
        let mut let_types: Vec<Option<Ty>> = Vec::new();
        let mut values: Vec<(usize, Option<Expr>)> = Vec::new();
        let body = self.data_block(
            cx,
            &mut scope,
            &mut first,
            &mut let_types,
            &mut values,
            &action.body,
            aggregate,
        );
        if self.out.len() != before {
            return None;
        }
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        let values = values
            .into_iter()
            .map(|(slot, e)| Some((slot, e?)))
            .collect::<Option<Vec<_>>>()?;
        let refined = Refined {
            params: scope
                .params
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect::<Option<Vec<_>>>()?,
            result: Some(Ty::Bool),
            lets: let_types.clone(),
            sites: std::mem::take(&mut self.refine_sites),
        };
        let requires = rules
            .into_iter()
            .map(|(name, expr)| Some(RunRequires { name, expr: expr? }))
            .collect::<Option<Vec<_>>>()?;
        let mut fn_body = body;
        fn_body.push(Stmt::Return(Expr::Bool(true)));
        let function = RunFunction {
            name: format!("{aggregate}.{}", action.name.text),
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
            result: Ty::Bool,
            requires,
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body: fn_body,
            commits: Vec::new(),
            refined,
        };
        Some(ActionData {
            aggregate: aggregate.to_string(),
            action: action.name.text.clone(),
            function,
            values,
            carried: std::mem::take(&mut self.carried),
        })
    }

    /// The values of a block, in the order the run form visits them: each
    /// `let`, each value after `:=` (of a field or of a state's field) and
    /// each condition on data gets a let slot. Returns the block as
    /// function statements, for the proofs: a condition on the states
    /// tells nothing about data, so both of its branches are in it.
    #[allow(clippy::too_many_arguments)]
    fn data_block(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        values: &mut Vec<(usize, Option<Expr>)>,
        block: &'a [AstStmt],
        aggregate: &'a str,
    ) -> Vec<Stmt> {
        let start = scope.lets.len();
        let mut out = Vec::new();
        for stmt in block {
            match &stmt.kind {
                StmtKind::Let { name, ty, value } => {
                    let declared = ty.as_ref().map(|ty| {
                        self.type_ref(scope.path, ty);
                        self.resolve(ty)
                    });
                    let typed = match &declared {
                        None => self.expr(cx, scope, value, Expect::Free),
                        Some(Some(ty)) => self.expr(cx, scope, value, Expect::Type(ty)),
                        Some(None) => self.expr(cx, scope, value, Expect::Unknown),
                    };
                    self.fresh_name(scope, first, name);
                    let ty = match declared {
                        Some(ty) => ty,
                        None => typed.ty.clone(),
                    };
                    let slot = self.data_slot(
                        scope,
                        let_types,
                        values,
                        name.text.as_str(),
                        ty,
                        typed.expr.clone(),
                    );
                    if let Some(e) = typed.expr {
                        out.push(Stmt::Let { slot, value: e });
                    }
                }
                StmtKind::Edit(FieldEdit::Compute { field, value }) => {
                    let ty = self.aggregate_field_type(aggregate, field);
                    let e = self.data_value(cx, scope, value, ty.as_ref());
                    let slot = self.data_slot(scope, let_types, values, "", ty, e.clone());
                    if let Some(e) = e {
                        out.push(Stmt::Let { slot, value: e });
                    }
                }
                StmtKind::Move(m) => {
                    for supply in &m.computed {
                        let ty = self.state_field_type(
                            aggregate,
                            &m.dimension,
                            &m.target,
                            &supply.field,
                        );
                        // `field := field else fallback`: the field of the
                        // state the dimension is in (SPEC.md §7.12.3.2).
                        if let Some(fallback) = self.carried_else(
                            scope,
                            aggregate,
                            m,
                            &supply.field,
                            &supply.value,
                            ty.as_ref(),
                        ) {
                            let e = self.data_value(cx, scope, fallback, ty.as_ref());
                            let slot = self.data_slot(scope, let_types, values, "", ty, e.clone());
                            self.carried.push(slot);
                            if let Some(e) = e {
                                out.push(Stmt::Let { slot, value: e });
                            }
                            continue;
                        }
                        let e = self.data_value(cx, scope, &supply.value, ty.as_ref());
                        let slot = self.data_slot(scope, let_types, values, "", ty, e.clone());
                        if let Some(e) = e {
                            out.push(Stmt::Let { slot, value: e });
                        }
                    }
                }
                StmtKind::If(branch) => match &branch.data {
                    Some(cond) => {
                        let typed = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool));
                        let slot = self.data_slot(
                            scope,
                            let_types,
                            values,
                            "",
                            Some(Ty::Bool),
                            typed.expr.clone(),
                        );
                        let then = self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.then,
                            aggregate,
                        );
                        let otherwise = self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.otherwise,
                            aggregate,
                        );
                        if let Some(e) = typed.expr {
                            out.push(Stmt::Let { slot, value: e });
                        }
                        out.push(Stmt::If {
                            cond: Expr::Let(slot),
                            then,
                            otherwise,
                        });
                    }
                    None => {
                        out.extend(self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.then,
                            aggregate,
                        ));
                        out.extend(self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.otherwise,
                            aggregate,
                        ));
                    }
                },
                _ => {}
            }
        }
        // A let is in scope up to the end of its block.
        for (name, _) in &mut scope.lets[start..] {
            first.remove(*name);
            *name = "";
        }
        out
    }

    /// A value given after `:=`, of the type of what it sets.
    fn data_value(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'a>,
        value: &'a ValueExpr,
        ty: Option<&Ty>,
    ) -> Option<Expr> {
        match ty {
            Some(ty) => self.expr(cx, scope, value, Expect::Type(ty)).expr,
            None => {
                self.expr(cx, scope, value, Expect::Unknown);
                None
            }
        }
    }

    /// A new let slot, named `name` (`""` for a value no one names).
    fn data_slot(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        values: &mut Vec<(usize, Option<Expr>)>,
        name: &'a str,
        ty: Option<Ty>,
        e: Option<Expr>,
    ) -> usize {
        let slot = scope.lets.len();
        scope.lets.push((name, ty.clone()));
        let_types.push(ty);
        values.push((slot, e));
        slot
    }

    /// The fallback of `field := field else fallback` in a move, where
    /// `field` names no parameter, `let` or field of the aggregate and is
    /// the supplied field itself, held by a source state (SPEC.md
    /// §7.12.3.2). A source's field must be the target's type or an option
    /// of it (`E0226`).
    fn carried_else(
        &mut self,
        scope: &Scope<'a>,
        aggregate: &str,
        m: &'a entia_syntax::ast::Move,
        field: &Name,
        value: &'a ValueExpr,
        ty: Option<&Ty>,
    ) -> Option<&'a ValueExpr> {
        let ValueExprKind::Else { of, otherwise } = &value.ungrouped().kind else {
            return None;
        };
        let ValueExprKind::Name(name) = &of.ungrouped().kind else {
            return None;
        };
        if *name != field.text || scope.named(name).is_some() {
            return None;
        }
        let decl = self.declared.get(aggregate)?.decl;
        let d = decl
            .dimensions
            .iter()
            .find(|d| d.name.text == m.dimension.text)?;
        let held: Vec<&entia_syntax::ast::Field> = m
            .sources
            .iter()
            .filter_map(|s| d.states.iter().find(|x| x.name.text == s.text))
            .filter_map(|s| s.fields.iter().find(|f| f.name.text == *name))
            .collect();
        if held.is_empty() {
            return None;
        }
        if let Some(ty) = ty {
            let inner = match ty {
                Ty::Option(inner) => inner.as_ref().clone(),
                other => other.clone(),
            };
            for f in &held {
                let Some(found) = self.resolve(&f.ty) else {
                    continue;
                };
                let fits = found == inner || found == Ty::Option(Box::new(inner.clone()));
                if !fits {
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            of.span,
                            format!(
                                "`{name}` in the state the dimension is in has the type `{}`; \
                                 `{}` takes a `{}` or an option of it",
                                super::ty_text(&found),
                                field.text,
                                super::ty_text(&inner)
                            ),
                        )
                        .with_expected(format!("`{}`", super::ty_text(&inner)))
                        .with_found(format!("`{}`", super::ty_text(&found))),
                    );
                }
            }
        }
        Some(otherwise)
    }

    fn aggregate_field_type(&self, aggregate: &str, field: &Name) -> Option<Ty> {
        let decl = self.declared.get(aggregate)?.decl;
        let f = decl.fields.iter().find(|f| f.name.text == field.text)?;
        self.resolve(&f.ty)
    }

    fn state_field_type(
        &self,
        aggregate: &str,
        dimension: &Name,
        state: &Name,
        field: &Name,
    ) -> Option<Ty> {
        let decl = self.declared.get(aggregate)?.decl;
        let d = decl
            .dimensions
            .iter()
            .find(|d| d.name.text == dimension.text)?;
        let s = d.states.iter().find(|s| s.name.text == state.text)?;
        let f = s.fields.iter().find(|f| f.name.text == field.text)?;
        self.resolve(&f.ty)
    }
}
