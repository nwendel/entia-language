//! Functions kept in fields of values (SPEC.md §7.50): a field whose type
//! is a function type holds a lambda or a function given by its name, and
//! `value.field(args)` calls it.
//!
//! When the program runs there are no functions as values (§7.39.5): each
//! function type kept in a field is a choice of the run form, with one
//! case for each function that is kept in such a field somewhere in the
//! program, holding what that function reads of the place it was written
//! (a lambda's captures). A call of a field is a call of one function of
//! the run form per function type, which tests the case and calls that
//! function. Core, the code generator, the proofs and Lean see only
//! choices, values and calls, as they already do.

use super::{Cx, Expect, Given, Instance, Scope, Typed, ty_text};
use crate::Checker;
use crate::core::{Field, Ty};
use crate::run::{Expr, FnStmt, Function as RunFunction, Refined, Role};
use crate::standard::Intrinsic;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{BinaryOp, Name, TypeRef, ValueExpr, ValueExprKind};

/// A function type kept in fields: in the run form the choice named by
/// the type's text, and the function `call` that calls what it holds.
#[derive(Debug, Clone)]
pub(crate) struct KeptType {
    pub(crate) ty: Ty,
    /// The index in the run form of the function that calls the case a
    /// value of the choice holds.
    pub(crate) call: usize,
}

/// One function kept in a field: a case of its type's choice.
#[derive(Debug, Clone)]
pub(crate) struct KeptCase {
    /// Its type, among the kept types.
    pub(crate) kind: usize,
    pub(crate) given: Given,
}

/// What the run form gets of the functions kept in fields: per kept
/// type its choice and its cases (each a value of the run form whose
/// fields are the captures).
pub(crate) struct KeptRun {
    /// The choices, in the order of the kept types: name and the names of
    /// their case values.
    pub(crate) choices: Vec<(String, Vec<String>)>,
    /// The case values, in order: name and fields, without and with
    /// refinements.
    pub(crate) values: Vec<(String, Vec<Field>, Vec<Ty>)>,
}

/// Whether the type is a function type itself, or a list or option of one.
pub(crate) fn bare_function(ty: &Ty) -> bool {
    match ty {
        Ty::Function { .. } => true,
        Ty::List(inner) | Ty::Option(inner) => bare_function(inner),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    /// The type of a field that keeps a function (SPEC.md §7.50.1): its
    /// types are checked one by one; a function type inside it is not yet.
    pub(crate) fn kept_field_type(&mut self, path: &str, ty: &TypeRef) {
        for inner in ty.args.iter().flatten() {
            if inner.name.text == "function" {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        inner.name.span,
                        "a function kept in a field takes and gives values; a function type \
                         inside a function type is not supported yet",
                    )
                    .with_found("function type"),
                );
                continue;
            }
            self.type_ref(path, inner);
            self.line_type_use(path, inner, false, false, false);
            self.aggregate_type_use(path, inner, false);
        }
    }

    /// Whether a value of this type keeps a function somewhere in it
    /// (SPEC.md §7.50.4): such a value is not compared, and does not cross
    /// the edge of the program.
    pub(crate) fn holds_function(&self, ty: &Ty) -> bool {
        let mut seen = Vec::new();
        self.holds_function_in(ty, &mut seen)
    }

    fn holds_function_in(&self, ty: &Ty, seen: &mut Vec<String>) -> bool {
        match ty {
            Ty::Function { .. } => true,
            Ty::List(inner) | Ty::Option(inner) => self.holds_function_in(inner, seen),
            Ty::Refined { base, .. } => self.holds_function_in(base, seen),
            // What a field keeps, given on as a function (`kept_argument`).
            Ty::Choice(name) if name.starts_with("function(") => true,
            Ty::ValueRef(name) | Ty::Choice(name) => {
                if seen.contains(name) {
                    return false;
                }
                seen.push(name.clone());
                let Some(declared) = self.declared.get(name.as_str()) else {
                    return false;
                };
                let decl = declared.decl;
                if let Some(base) = &decl.refines {
                    return match self.resolve(base) {
                        Some(base) => self.holds_function_in(&base, seen),
                        None => false,
                    };
                }
                let cases = decl.cases.iter().filter_map(|c| self.resolve(c));
                let fields = decl.fields.iter().filter_map(|f| {
                    if f.ty.name.text == "function" {
                        return Some(Ty::Function {
                            params: Vec::new(),
                            result: Box::new(Ty::Bool),
                        });
                    }
                    self.resolve(&f.ty)
                });
                let all: Vec<Ty> = cases.chain(fields).collect();
                all.iter().any(|t| self.holds_function_in(t, seen))
            }
            _ => false,
        }
    }

    /// A value that keeps a function where the program's data or input is:
    /// not yet (SPEC.md §7.50.4).
    pub(crate) fn kept_outside(&mut self, path: &str, ty: &TypeRef, place: &str) {
        let Some(resolved) = self.resolve(ty) else {
            return;
        };
        if self.holds_function(&resolved) {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    ty.name.span,
                    format!(
                        "`{}` keeps a function in a field; such a value is not yet {place}",
                        ty_text(&resolved)
                    ),
                )
                .with_found(format!("value keeping a function as {place}")),
            );
        }
    }

    /// The kept type `ty`, made the first time: its function of the run
    /// form, whose body is written once every kept function is known
    /// (`kept_bodies`).
    fn kept_type(&mut self, ty: &Ty) -> usize {
        if let Some(kind) = self.kept_types.iter().position(|k| k.ty == *ty) {
            return kind;
        }
        let Ty::Function { params, result } = ty else {
            unreachable!("a kept type is a function type");
        };
        let mut fields: Vec<Field> = params
            .iter()
            .enumerate()
            .map(|(k, p)| Field {
                name: format!("argument{}", k + 1),
                ty: p.erased(),
            })
            .collect();
        fields.push(Field {
            name: "function".to_string(),
            ty: ty.erased(),
        });
        let mut refined: Vec<Ty> = params.iter().map(Ty::kept).collect();
        refined.push(ty.kept());
        let call = RunFunction {
            name: ty.text(),
            params: fields,
            result: result.erased(),
            requires: Vec::new(),
            path: String::new(),
            sites: Vec::new(),
            let_types: Vec::new(),
            body: Vec::new(),
            commits: Vec::new(),
            fails: Vec::new(),
            pasted: Vec::new(),
            read_names: Default::default(),
            role: Role::Plain,
            refined: Refined {
                params: refined,
                result: Some(result.kept()),
                lets: Vec::new(),
                sites: Vec::new(),
                ensures: Vec::new(),
            },
        };
        self.instances.push(Instance {
            generic: self.checking.clone().unwrap_or_default(),
            types: Vec::new(),
            given: Vec::new(),
            name: call.name.clone(),
            made: Some(Box::new(call)),
            constructor: None,
        });
        let call = self.instance_base + self.instances.len() - 1;
        self.kept_types.push(KeptType {
            ty: ty.clone(),
            call,
        });
        self.kept_types.len() - 1
    }

    /// The case of `given` in the choice of its kept type, made the first
    /// time: its index among the cases of that choice, and the index of
    /// its value in the run form.
    fn kept_case(&mut self, kind: usize, given: Given) -> (usize, usize) {
        let global = match self
            .kept_cases
            .iter()
            .position(|c| c.kind == kind && c.given.function == given.function)
        {
            Some(global) => global,
            None => {
                let mut given = given;
                // Overloads kept as functions of other types are told
                // apart by their parameter types.
                if self.kept_cases.iter().any(|c| c.given.name == given.name)
                    && let Ty::Function { params, .. } = &self.kept_types[kind].ty
                {
                    let types: Vec<String> = params.iter().map(Ty::text).collect();
                    given.name = format!("{}({})", given.name, types.join(", "));
                }
                self.kept_cases.push(KeptCase { kind, given });
                self.kept_cases.len() - 1
            }
        };
        let case = self.kept_cases[..global]
            .iter()
            .filter(|c| c.kind == kind)
            .count();
        let value = self.value_order.len() + self.shape_order.len() + global;
        (case, value)
    }

    /// The index in the run form's choices of a kept type.
    fn kept_choice(&self, kind: usize) -> usize {
        self.choice_order.len() + kind
    }

    /// What is given for a field that keeps a function (SPEC.md §7.50.2):
    /// a lambda, the name of a function, a parameter that takes a
    /// function, or what another such field holds.
    pub(super) fn kept_value(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        field: &Name,
        value: &ValueExpr,
        ty: &Ty,
    ) -> Typed {
        let Ty::Function { params, result } = ty else {
            unreachable!("a kept type is a function type");
        };
        let by_name = matches!(&value.ungrouped().kind, ValueExprKind::Name(n)
            if scope.named(n).is_none());
        if !by_name && !matches!(value.ungrouped().kind, ValueExprKind::Lambda { .. }) {
            // What another field holds, or anything else, which is then
            // not of the function type.
            let typed = self.expr(cx, scope, value, Expect::Free);
            return match &typed.ty {
                Some(found) if found == ty => typed,
                Some(found) => {
                    let found = format!("`{}`", ty_text(found));
                    self.type_mismatch(
                        scope,
                        value,
                        &format!(
                            "a lambda, the name of a function or a field that keeps one (`{}`)",
                            ty_text(ty)
                        ),
                        &found,
                    );
                    Typed::failed()
                }
                None => Typed::failed(),
            };
        }
        let make = self.witnessing.is_none();
        let Some((given, exprs)) =
            self.function_argument(cx, scope, field, value, params, result, make)
        else {
            return Typed {
                ty: Some(ty.clone()),
                expr: None,
            };
        };
        // A parameter given what a field keeps keeps that again.
        if let Some(kind) = self.kept_types.iter().position(|k| k.ty == *ty)
            && given.function == self.kept_types[kind].call
            && let [kept] = &exprs[..]
        {
            return Typed::of(ty.clone(), Some(kept.clone()));
        }
        // What it reads of the place it is written is kept with it: a
        // value that keeps a function itself is not yet.
        if let Some((name, _)) = given
            .captures
            .iter()
            .find(|(_, captured)| self.holds_function(captured))
        {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    scope.path,
                    value.span,
                    format!(
                        "this function reads `{name}`, which keeps a function itself; a function \
                         kept in a field cannot read such a value yet"
                    ),
                )
                .with_found("kept function that reads a value keeping a function"),
            );
            return Typed {
                ty: Some(ty.clone()),
                expr: None,
            };
        }
        let kind = self.kept_type(ty);
        let (case, record) = self.kept_case(kind, given);
        Typed::of(
            ty.clone(),
            Some(Expr::Case {
                choice: self.kept_choice(kind),
                case,
                of: Box::new(Expr::Record {
                    value: record,
                    fields: exprs,
                }),
            }),
        )
    }

    /// `value.field(args)`: a call of the function the field keeps (SPEC.md
    /// §7.50.3).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn field_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        of: &ValueExpr,
        field: &Name,
        args: &[ValueExpr],
        close: Span,
        quiet: bool,
    ) -> Typed {
        // `order.confirm()` on an aggregate names its action, which is a
        // statement of its own; a deletion's call is also given to its
        // store's `delete` (SPEC.md §7.28.2, §7.28.3).
        if let Some(Ty::Aggregate(aggregate)) = self.peek(cx, scope, of)
            && let Some(path) = self.declared.get(aggregate.as_str()).map(|d| d.path)
            && let Ok(action) = self.action_of(path, &aggregate, &field.text)
        {
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            let report = match action.kind {
                entia_syntax::ast::ActionKind::Delete => Diagnostic::new(
                    Code::NotYetSupported,
                    scope.path,
                    field.span,
                    format!(
                        "a deletion is called as a statement of its own, kept by a `let`, or \
                         given to its store's `delete`: `FileDb.delete(x.{}())`; it gives no \
                         value to work with",
                        field.text
                    ),
                )
                .with_found("deletion inside an expression"),
                _ => Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!(
                        "`{aggregate}.{}` changes the aggregate and gives no value: write the \
                         call on a line of its own",
                        field.text
                    ),
                )
                .with_expected("a value")
                .with_found(format!("{}(...), which gives none", field.text)),
            };
            if !quiet {
                self.report(report);
            }
            return Typed::failed();
        }
        let kept = ValueExpr {
            kind: ValueExprKind::Field {
                of: Box::new(of.clone()),
                field: field.clone(),
            },
            span: Span {
                start: e.span.start,
                end: field.span.end,
            },
        };
        let typed = self.infer(cx, scope, &kept, quiet);
        self.call_kept(cx, scope, typed, field, args, close)
    }

    /// A call of what `typed` holds, a function kept in the field `field`
    /// (SPEC.md §7.50.3); in a value's own rules the field is named alone.
    pub(super) fn call_kept(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        typed: Typed,
        field: &Name,
        args: &[ValueExpr],
        close: Span,
    ) -> Typed {
        let Some(ty) = typed.ty else {
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return Typed::failed();
        };
        let Ty::Function { params, result } = &ty else {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    field.span,
                    format!(
                        "the field `{}` is `{}`, not a function; only a function kept in a \
                         field is called",
                        field.text,
                        ty_text(&ty)
                    ),
                )
                .with_expected("a field that keeps a function")
                .with_found(ty_text(&ty)),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return Typed::failed();
        };
        if args.len() != params.len() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    close,
                    format!(
                        "the function kept in `{}` takes {} argument(s); {} given",
                        field.text,
                        params.len(),
                        args.len()
                    ),
                )
                .with_expected(params.len().to_string())
                .with_found(args.len().to_string()),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return Typed::failed();
        }
        let mut exprs = Vec::new();
        let mut ok = true;
        for (arg, param) in args.iter().zip(params) {
            let typed = self.expr(cx, scope, arg, Expect::Type(param));
            match typed.expr {
                Some(expr) => exprs.push(expr),
                None => ok = false,
            }
        }
        let result = (**result).clone();
        if !ok || self.witnessing.is_some() {
            return Typed {
                ty: Some(result),
                expr: None,
            };
        }
        let Some(function) = typed.expr else {
            return Typed {
                ty: Some(result),
                expr: None,
            };
        };
        let kind = self.kept_type(&ty);
        exprs.push(function);
        Typed::of(
            result,
            Some(Expr::Call {
                function: self.kept_types[kind].call,
                args: exprs,
            }),
        )
    }

    /// What a field that keeps a function holds, given where a parameter
    /// takes a function (SPEC.md §7.50.3): the function that calls it,
    /// with the value it holds after the arguments.
    pub(super) fn kept_argument(&mut self, ty: &Ty, held: Expr) -> (Given, Vec<Expr>) {
        let kind = self.kept_type(ty);
        (
            Given {
                function: self.kept_types[kind].call,
                name: ty.text(),
                // In the run form what it holds is a value of the choice.
                captures: vec![("function".to_string(), ty.kept())],
            },
            vec![held],
        )
    }

    /// Writes the body of the function of each kept type, now that every
    /// function kept in a field is known: a `when` on the case, each arm
    /// calling its function with the arguments and then what it kept.
    pub(super) fn kept_bodies(&self, out: &mut [RunFunction]) {
        for (kind, kept) in self.kept_types.iter().enumerate() {
            let Ty::Function { params, .. } = &kept.ty else {
                continue;
            };
            let held = params.len();
            let mut arms = Vec::new();
            for (global, case) in self.kept_cases.iter().enumerate() {
                if case.kind != kind {
                    continue;
                }
                let value = self.value_order.len() + self.shape_order.len() + global;
                let mut args: Vec<Expr> = (0..held).map(Expr::Param).collect();
                for field in 0..case.given.captures.len() {
                    args.push(Expr::Field {
                        of: Box::new(Expr::CaseOf {
                            of: Box::new(Expr::Param(held)),
                            case: arms.len(),
                        }),
                        value,
                        field,
                    });
                }
                arms.push(vec![FnStmt::Return(Expr::Call {
                    function: case.given.function,
                    args,
                })]);
            }
            let name = kept.ty.text();
            if let Some(function) = out.iter_mut().find(|f| f.name == name) {
                function.body = match arms.is_empty() {
                    // No function is kept as this type yet, so no value of
                    // it exists and the call is never made; its body only
                    // has to be of the type (SPEC.md §7.50.5).
                    true => vec![FnStmt::Return(Expr::Call {
                        function: kept.call,
                        args: (0..=held).map(Expr::Param).collect(),
                    })],
                    false => vec![FnStmt::Match {
                        of: Expr::Param(held),
                        arms,
                    }],
                };
            }
        }
    }

    /// The choices and case values of the kept types, for the run form.
    pub(crate) fn kept_run(&self) -> KeptRun {
        let mut choices: Vec<(String, Vec<String>)> = self
            .kept_types
            .iter()
            .map(|k| (k.ty.text(), Vec::new()))
            .collect();
        let mut values = Vec::new();
        for case in &self.kept_cases {
            choices[case.kind].1.push(case.given.name.clone());
            values.push((
                case.given.name.clone(),
                case.given
                    .captures
                    .iter()
                    .map(|(name, ty)| Field {
                        name: name.clone(),
                        ty: ty.erased(),
                    })
                    .collect(),
                case.given
                    .captures
                    .iter()
                    .map(|(_, ty)| ty.kept())
                    .collect(),
            ));
        }
        KeptRun { choices, values }
    }

    /// `=` and `/=` with a lambda or the name of a function as a side
    /// (SPEC.md §7.50.8): a lambda written there is a function of its own,
    /// never equal to another (`E0226`); the name of a function is read as
    /// where a field is given it, when the other side keeps a function.
    /// `None`: an ordinary comparison.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn compared_functions(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        op: BinaryOp,
        left: &ValueExpr,
        right: &ValueExpr,
        op_span: Span,
        quiet: bool,
    ) -> Option<Typed> {
        let lambda = |e: &ValueExpr| matches!(e.ungrouped().kind, ValueExprKind::Lambda { .. });
        if let Some(at) = [left, right].into_iter().find(|e| lambda(e)) {
            for side in [left, right] {
                if !lambda(side) {
                    self.infer(cx, scope, side, true);
                }
            }
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    at.span,
                    "a lambda written here is a function of its own, so it is never equal to \
                     another; compare with a field that keeps a function or the name of one",
                )
                .with_expected("something that can be compared")
                .with_found("lambda"),
            );
            return Some(Typed::of(Ty::Bool, None));
        }
        // A name that is nothing in scope: a function of the program.
        let named = |e: &ValueExpr| {
            matches!(&e.ungrouped().kind, ValueExprKind::Name(n)
                if scope.named(n).is_none()
                    && scope.function(n).is_none()
                    && scope.fields.is_none_or(|aggregate| !self
                        .declared
                        .get(aggregate)
                        .is_some_and(|d| d.decl.fields.iter().any(|f| f.name.text == *n))))
        };
        let (other_typed, name_typed, ty) = match (named(left), named(right)) {
            (true, false) | (false, true) => {
                let (name, other) = match named(left) {
                    true => (left, right),
                    false => (right, left),
                };
                let Some(ty @ Ty::Function { .. }) = self.peek(cx, scope, other) else {
                    return None;
                };
                let other_typed = self.infer(cx, scope, other, quiet);
                let field = Name {
                    text: op.text().to_string(),
                    span: op_span,
                };
                let name_typed = self.kept_value(cx, scope, &field, name, &ty);
                (other_typed, name_typed, ty)
            }
            // Two fields that keep functions: of the same function type.
            _ => {
                let function = |ty: &Option<Ty>| matches!(ty, Some(Ty::Function { .. }));
                if !function(&self.peek(cx, scope, left)) && !function(&self.peek(cx, scope, right))
                {
                    return None;
                }
                let left_typed = self.infer(cx, scope, left, quiet);
                let right_typed = self.infer(cx, scope, right, quiet);
                let (Some(a), Some(b)) = (&left_typed.ty, &right_typed.ty) else {
                    return Some(Typed::of(Ty::Bool, None));
                };
                if a != b {
                    let found = format!("`{}`", ty_text(b));
                    self.type_mismatch(scope, right, &format!("`{}`", ty_text(a)), &found);
                    return Some(Typed::of(Ty::Bool, None));
                }
                let ty = a.clone();
                (left_typed, right_typed, ty)
            }
        };
        let kept = ty.erased();
        self.chose_standard(
            scope.path,
            op_span,
            op.text(),
            &[kept.clone(), kept.clone()],
        );
        if self
            .library
            .intrinsic(op.text(), &[kept.clone(), kept.clone()])
            != Some(Intrinsic::Equal)
        {
            self.not_in_standard(scope, op_span, op.text(), &[&kept, &kept]);
            return Some(Typed::of(Ty::Bool, None));
        }
        let expr = match (other_typed.expr, name_typed.expr) {
            (Some(a), Some(b)) => Some(Expr::Equal {
                ty: kept,
                left: Box::new(a),
                right: Box::new(b),
            }),
            _ => None,
        };
        Some(Typed::of(Ty::Bool, expr))
    }
}
