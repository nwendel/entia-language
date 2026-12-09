//! Functions and their expressions (SPEC.md §7.17): names, types, and the
//! typed form the run form carries (SPEC.md §11.3). One pass does both, so
//! that what is checked is what is compiled.

use crate::core::Ty;
use crate::run::{
    ArithOp, Expr, FnStmt as Stmt, Function as RunFunction, LoopInvariant, OrderOp,
    Requires as RunRequires,
};
use crate::{Checker, File, commands, file_stem, strongly_connected, suggestion};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    BinaryOp, DeclKind, Function, Name, Statement, TypeRef, UnaryOp, ValueExpr, ValueExprKind,
};
use std::collections::{HashMap, HashSet};

/// What is known of a function from its header.
struct Signature {
    /// Its index among the program's functions, in path order.
    index: usize,
    params: Vec<Option<Ty>>,
    result: Option<Ty>,
}

/// What the place of an expression says about its type (SPEC.md §7.17.5).
#[derive(Clone, Copy)]
enum Expect<'t> {
    /// It must have this type.
    Type(&'t Ty),
    /// Nothing.
    Free,
    /// It would say something, but that was reported already.
    Unknown,
}

/// A checked expression: its type and typed form, each `None` when a
/// diagnostic was reported for it or for a part of it.
struct Typed {
    ty: Option<Ty>,
    expr: Option<Expr>,
}

impl Typed {
    fn failed() -> Typed {
        Typed {
            ty: None,
            expr: None,
        }
    }

    fn of(ty: Ty, expr: Option<Expr>) -> Typed {
        Typed { ty: Some(ty), expr }
    }
}

/// The names an expression of one function can use.
struct Scope<'s> {
    path: &'s str,
    /// What a name can be here, for the message of an unknown one.
    names: &'static str,
    params: Vec<(&'s str, Option<Ty>)>,
    lets: Vec<(&'s str, Option<Ty>)>,
    /// The let slots that are a `var`.
    vars: HashSet<usize>,
}

pub(crate) fn ty_text(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "Bool".to_string(),
        Ty::Int => "Int".to_string(),
        Ty::Decimal => "Decimal".to_string(),
        Ty::String => "String".to_string(),
        Ty::Date => "Date".to_string(),
        Ty::Instant => "Instant".to_string(),
        Ty::List(element) => format!("List<{}>", ty_text(element)),
        Ty::Option(inner) => format!("Option<{}>", ty_text(inner)),
        Ty::ValueRef(name) | Ty::EntityRef(name) | Ty::AggregateRef(name) => name.clone(),
    }
}

/// A literal, `none`, a `[ ]` list, or arithmetic on only such: its type
/// is said by its place (SPEC.md §7.17.5).
fn flexible(e: &ValueExpr) -> bool {
    match &e.kind {
        ValueExprKind::Integer(_)
        | ValueExprKind::Decimal(_)
        | ValueExprKind::String(_)
        | ValueExprKind::None
        | ValueExprKind::List(_) => true,
        ValueExprKind::Group(inner) => flexible(inner),
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => flexible(of),
        ValueExprKind::Binary {
            op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
            left,
            right,
            ..
        } => flexible(left) && flexible(right),
        _ => false,
    }
}

fn describe(e: &ValueExpr) -> &'static str {
    match &e.ungrouped().kind {
        ValueExprKind::Integer(_) => "an integer",
        ValueExprKind::Decimal(_) => "a decimal",
        ValueExprKind::String(_) => "a string",
        ValueExprKind::Bool(_) => "a `Bool`",
        ValueExprKind::None => "`none`",
        ValueExprKind::List(_) => "a list",
        _ => "an expression",
    }
}

/// The functions called in an expression, by name.
fn calls<'e>(e: &'e ValueExpr, out: &mut Vec<&'e str>) {
    match &e.kind {
        ValueExprKind::Call { name, args, .. } => {
            out.push(&name.text);
            args.iter().for_each(|a| calls(a, out));
        }
        ValueExprKind::Record { fields, .. } => fields.iter().for_each(|(_, v)| calls(v, out)),
        ValueExprKind::With { base, fields } => {
            calls(base, out);
            fields.iter().for_each(|(_, v)| calls(v, out));
        }
        ValueExprKind::Field { of, .. }
        | ValueExprKind::Unary { of, .. }
        | ValueExprKind::Group(of) => calls(of, out),
        ValueExprKind::List(items) => items.iter().for_each(|i| calls(i, out)),
        ValueExprKind::Binary { left, right, .. } => {
            calls(left, out);
            calls(right, out);
        }
        _ => {}
    }
}

impl<'a> Checker<'a> {
    /// A type as Core has it; `None` when it does not resolve (reported
    /// where it is written, SPEC.md §5.2).
    pub(crate) fn resolve(&self, t: &TypeRef) -> Option<Ty> {
        let arg = || match t.args.as_deref() {
            Some([one]) => self.resolve(one).map(Box::new),
            _ => None,
        };
        let plain = |ty: Ty| t.args.is_none().then_some(ty);
        match t.name.text.as_str() {
            "Bool" => plain(Ty::Bool),
            "Int" => plain(Ty::Int),
            "Decimal" => plain(Ty::Decimal),
            "String" => plain(Ty::String),
            "Date" => plain(Ty::Date),
            "Instant" => plain(Ty::Instant),
            "List" => arg().map(Ty::List),
            "Option" => arg().map(Ty::Option),
            name => {
                let kind = self.declared.get(name)?.kind;
                plain(match kind {
                    DeclKind::Value | DeclKind::Shape => Ty::ValueRef(name.to_string()),
                    DeclKind::Entity => Ty::EntityRef(name.to_string()),
                    DeclKind::Aggregate => Ty::AggregateRef(name.to_string()),
                })
            }
        }
    }

    /// The index of a value among the program's values, in path order.
    fn value_index(&self, name: &str) -> usize {
        let shape = self.shape_order.iter().position(|s| *s == name);
        match shape {
            Some(index) => self.value_order.len() + index,
            None => self
                .value_order
                .iter()
                .position(|v| *v == name)
                .unwrap_or(0),
        }
    }

    fn mentions_shape(&self, ty: &Ty) -> bool {
        match ty {
            Ty::ValueRef(name) => self.is_shape(name),
            Ty::List(inner) | Ty::Option(inner) => self.mentions_shape(inner),
            _ => false,
        }
    }

    /// An argument for a parameter whose type is the shape `shape`: a
    /// value, or another shape, that has every field of the shape with the
    /// same type (SPEC.md §7.18.3). The function receives those fields.
    fn fit(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, arg: &ValueExpr, shape: &str) -> Typed {
        let typed = self.infer(cx, scope, arg, false);
        let Some(found) = &typed.ty else {
            return Typed::failed();
        };
        let wanted = Ty::ValueRef(shape.to_string());
        if *found == wanted {
            return typed;
        }
        let expected = format!("a value that fits the shape `{shape}`");
        let Ty::ValueRef(name) = found else {
            let found = format!("`{}`", ty_text(found));
            self.type_mismatch(scope, arg, &expected, &found);
            return Typed::failed();
        };
        let (Some(from), Some(to)) = (
            self.declared.get(name.as_str()).map(|d| d.decl),
            self.declared.get(shape).map(|d| d.decl),
        ) else {
            return Typed::failed();
        };
        let mut fields = Vec::new();
        let mut problems = Vec::new();
        for field in &to.fields {
            let own = from
                .fields
                .iter()
                .position(|f| f.name.text == field.name.text);
            match own {
                None => problems.push(format!(
                    "it has no field `{}: {}`",
                    field.name.text,
                    crate::actions::type_text(&field.ty)
                )),
                Some(index) => {
                    let (have, want) = (
                        self.resolve(&from.fields[index].ty),
                        self.resolve(&field.ty),
                    );
                    match (have, want) {
                        (Some(have), Some(want)) if have != want => problems.push(format!(
                            "its field `{}` is `{}`, not `{}`",
                            field.name.text,
                            ty_text(&have),
                            ty_text(&want)
                        )),
                        _ => fields.push(index),
                    }
                }
            }
        }
        if !problems.is_empty() {
            if !(from.has_broken_members || to.has_broken_members) {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        arg.span,
                        format!(
                            "`{name}` does not fit the shape `{shape}`: {}",
                            problems.join("; ")
                        ),
                    )
                    .with_expected(expected)
                    .with_found(name.clone()),
                );
            }
            return Typed::failed();
        }
        let index = self.value_index(shape);
        Typed::of(
            wanted,
            typed.expr.map(|of| Expr::Shape {
                of: Box::new(of),
                shape: index,
                fields,
            }),
        )
    }

    /// Checks every function of the program and returns the typed form of
    /// those without a diagnostic, in path order (all of them, in an
    /// accepted program).
    pub(crate) fn functions(&mut self, files: &[File<'a>]) -> Vec<RunFunction> {
        // Function and command names are unique together (SPEC.md §7.17.1).
        let mut first: HashMap<&str, (&str, Span, bool)> = HashMap::new();
        for file in files {
            let (name, is_function) = match (&file.syntax.function, &file.syntax.command) {
                (Some(function), _) => (&function.name, true),
                (None, Some(command)) => (&command.name, false),
                _ => continue,
            };
            match first.get(name.text.as_str()) {
                Some((path, span, first_is_function)) if is_function || *first_is_function => {
                    let kind = if *first_is_function {
                        "function"
                    } else {
                        "command"
                    };
                    self.report(
                        Diagnostic::new(
                            Code::DuplicateDeclaration,
                            file.path,
                            name.span,
                            format!("the {kind} `{}` is already declared in {path}", name.text),
                        )
                        .with_found(name.text.clone())
                        .with_related(*path, *span, "first declared here"),
                    );
                }
                Some(_) => {}
                None => {
                    first.insert(&name.text, (file.path, name.span, is_function));
                }
            }
        }

        // Headers: the first function of each name is what a call names.
        let declared: Vec<(&'a str, &'a Function)> = files
            .iter()
            .filter_map(|f| Some((f.path, f.syntax.function.as_ref()?)))
            .collect();
        let mut signatures: HashMap<&'a str, Signature> = HashMap::new();
        for (index, (path, function)) in declared.iter().enumerate() {
            let stem = file_stem(path);
            if function.name.text != stem {
                self.report(
                    Diagnostic::new(
                        Code::FileNameMismatch,
                        *path,
                        function.name.span,
                        format!(
                            "`{}` is declared in `{stem}.entia`; the file must be named `{}.entia`",
                            function.name.text, function.name.text
                        ),
                    )
                    .with_expected(format!("{}.entia", function.name.text))
                    .with_found(format!("{stem}.entia")),
                );
            }
            let mut seen: HashMap<&str, Span> = HashMap::new();
            for param in &function.params {
                match seen.get(param.name.text.as_str()) {
                    Some(first) => self.report(
                        Diagnostic::new(
                            Code::DuplicateParameter,
                            *path,
                            param.name.span,
                            format!("the parameter `{}` is declared twice", param.name.text),
                        )
                        .with_found(param.name.text.clone())
                        .with_related(*path, *first, "first declared here"),
                    ),
                    None => {
                        seen.insert(&param.name.text, param.name.span);
                    }
                }
            }
            for (ty, is_param) in function
                .params
                .iter()
                .map(|p| (&p.ty, true))
                .chain([(&function.result, false)])
            {
                // A shape is the type of a parameter, and only that
                // (SPEC.md §7.18.2).
                if is_param && ty.args.is_none() && self.is_shape(&ty.name.text) {
                    continue;
                }
                self.type_ref(path, ty);
                self.line_type_use(path, ty, false, false);
            }
            let no_entity = |ty: Option<Ty>| ty.filter(|t| !mentions_entity(t));
            signatures
                .entry(function.name.text.as_str())
                .or_insert_with(|| Signature {
                    index,
                    params: function
                        .params
                        .iter()
                        .map(|p| no_entity(self.resolve(&p.ty)))
                        .collect(),
                    result: no_entity(self.resolve(&function.result)),
                });
        }
        // A file named after a function whose header did not parse: calls
        // of it are not reported (SPEC.md §3.4).
        let broken: HashSet<&str> = files
            .iter()
            .filter(|f| f.syntax.broken_function)
            .map(|f| file_stem(f.path))
            .collect();

        self.recursive_functions(&declared);

        for file in files {
            if let Some(decl) = &file.syntax.decl
                && decl.kind == DeclKind::Value
            {
                self.value_invariants(file.path, decl, &signatures, &broken);
            }
        }

        let mut out = Vec::new();
        for (path, function) in &declared {
            if function.has_broken_members {
                continue;
            }
            let before = self.out.len();
            let typed = self.function(path, function, &signatures, &broken);
            if self.out.len() == before
                && let Some(typed) = typed
            {
                out.push(typed);
            }
        }
        out
    }

    /// Each cycle of calls is reported once, at the function whose file
    /// comes first (SPEC.md §7.17.4).
    fn recursive_functions(&mut self, declared: &[(&'a str, &'a Function)]) {
        let mut index: HashMap<&str, usize> = HashMap::new();
        for (i, (_, function)) in declared.iter().enumerate() {
            index.entry(function.name.text.as_str()).or_insert(i);
        }
        let edges: Vec<Vec<usize>> = declared
            .iter()
            .map(|(_, function)| {
                let mut names = Vec::new();
                let mut exprs = Vec::new();
                Statement::exprs(&function.body, &mut exprs);
                for (_, rule) in &function.requires {
                    calls(rule, &mut names);
                }
                let in_requires = names.contains(&function.name.text.as_str());
                for e in exprs {
                    calls(e, &mut names);
                }
                // A function may call itself in its body (SPEC.md
                // §7.17.4), not in its `requires`.
                if !in_requires {
                    names.retain(|n| *n != function.name.text);
                }
                let mut targets: Vec<usize> =
                    names.iter().filter_map(|n| index.get(n).copied()).collect();
                targets.sort();
                targets.dedup();
                targets
            })
            .collect();
        for component in strongly_connected(&edges) {
            let cyclic = component.len() > 1 || edges[component[0]].contains(&component[0]);
            if !cyclic {
                continue;
            }
            let mut members = component.clone();
            members.sort();
            let (path, function) = declared[members[0]];
            let names: Vec<String> = members
                .iter()
                .map(|&i| format!("`{}`", declared[i].1.name.text))
                .collect();
            let message = if members.len() == 1 {
                format!(
                    "the function {} calls itself in its `requires`; it may call itself \
                     only in its body",
                    names[0]
                )
            } else {
                format!(
                    "the functions {} call each other; a function may call itself, but \
                     not through other functions",
                    names.join(", ")
                )
            };
            let mut diagnostic =
                Diagnostic::new(Code::RecursiveFunction, path, function.name.span, message);
            for &other in &members[1..] {
                let (other_path, other_function) = declared[other];
                diagnostic =
                    diagnostic.with_related(other_path, other_function.name.span, "in the cycle");
            }
            self.report(diagnostic);
        }
    }

    fn function(
        &mut self,
        path: &'a str,
        function: &'a Function,
        signatures: &HashMap<&'a str, Signature>,
        broken: &HashSet<&str>,
    ) -> Option<RunFunction> {
        let no_entity = |ty: Option<Ty>| ty.filter(|t| !mentions_entity(t));
        let mut scope = Scope {
            path,
            names: "a parameter or an earlier let of this function",
            params: function
                .params
                .iter()
                .map(|p| (p.name.text.as_str(), no_entity(self.resolve(&p.ty))))
                .collect(),
            lets: Vec::new(),
            vars: HashSet::new(),
        };
        let result = no_entity(self.resolve(&function.result));
        let cx = Cx { signatures, broken };
        self.sites.clear();
        if let (Some((name, _)), true) = (function.requires.first(), function.params.is_empty()) {
            self.report(Diagnostic::new(
                Code::RequiresWithoutParameters,
                path,
                name.span,
                "`requires` says what a call must make true of its arguments; this function \
                 has no parameters",
            ));
        }
        // `requires` reads the parameters only (SPEC.md §7.19.2).
        let mut requires = Vec::new();
        let mut named: HashMap<&str, Span> = HashMap::new();
        for (name, e) in &function.requires {
            if let Some(span) = named.get(name.text.as_str()) {
                self.duplicate(Code::DuplicateInvariant, path, name, *span, "rule");
            } else {
                named.insert(&name.text, name.span);
            }
            let typed = self.expr(&cx, &scope, e, Expect::Type(&Ty::Bool));
            requires.push((name.text.clone(), typed.expr));
        }
        let mut first: HashMap<&str, Span> = function
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        let mut let_types = Vec::new();
        let body = self.block(
            &cx,
            &mut scope,
            &mut first,
            &mut let_types,
            result.as_ref(),
            &function.body,
        );
        Some(RunFunction {
            name: function.name.text.clone(),
            params: function
                .params
                .iter()
                .zip(&scope.params)
                .map(|(p, (_, ty))| {
                    Some(crate::core::Field {
                        name: p.name.text.clone(),
                        ty: ty.clone()?,
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            result: result?,
            requires: requires
                .into_iter()
                .map(|(name, expr)| Some(RunRequires { name, expr: expr? }))
                .collect::<Option<Vec<_>>>()?,
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.into_iter().collect::<Option<Vec<_>>>()?,
            body: body?,
        })
    }

    /// The slot of the `var` that `name` assigns; anything else is
    /// reported (SPEC.md §7.17.2).
    fn assigned(&mut self, scope: &Scope<'a>, name: &'a Name) -> Option<usize> {
        let slot = scope.lets.iter().rposition(|(n, _)| *n == name.text);
        let Some(slot) = slot else {
            let is_param = scope.params.iter().any(|(n, _)| *n == name.text);
            self.report(match is_param {
                true => Diagnostic::new(
                    Code::NotAVar,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is a parameter; only a `var` gets a new value",
                        name.text
                    ),
                ),
                false => Diagnostic::new(
                    Code::UnknownName,
                    scope.path,
                    name.span,
                    format!("`{}` is not a `var` of this function", name.text),
                )
                .with_expected("a `var` in scope")
                .with_found(name.text.clone()),
            });
            return None;
        };
        if !scope.vars.contains(&slot) {
            self.report(Diagnostic::new(
                Code::NotAVar,
                scope.path,
                name.span,
                format!(
                    "`{}` is not a `var`; only a `var` gets a new value (declare \
                     it with `var {} := ...`)",
                    name.text, name.text
                ),
            ));
        }
        Some(slot)
    }

    /// A new let, var or loop name is distinct from the parameters and the
    /// names in scope (SPEC.md §7.17.2).
    fn fresh_name(
        &mut self,
        scope: &Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        name: &'a Name,
    ) {
        if let Some(span) = first.get(name.text.as_str()) {
            self.report(
                Diagnostic::new(
                    Code::DuplicateLet,
                    scope.path,
                    name.span,
                    format!(
                        "`{}` is already a parameter or a let of this function",
                        name.text
                    ),
                )
                .with_found(name.text.clone())
                .with_related(scope.path, *span, "first declared here"),
            );
        } else {
            first.insert(&name.text, name.span);
        }
    }

    /// The statements of a block (SPEC.md §7.17.2). A let is in scope up
    /// to the end of its block; its slot stays its own.
    fn block(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        result: Option<&Ty>,
        block: &'a [Statement],
    ) -> Option<Vec<Stmt>> {
        let start = scope.lets.len();
        let mut out = Some(Vec::new());
        let push = |out: &mut Option<Vec<Stmt>>, stmt: Option<Stmt>| match (out.as_mut(), stmt) {
            (Some(list), Some(stmt)) => list.push(stmt),
            _ => *out = None,
        };
        for statement in block {
            match statement {
                Statement::Assign { name, value } => {
                    let Some(slot) = self.assigned(scope, name) else {
                        self.expr(cx, scope, value, Expect::Unknown);
                        out = None;
                        continue;
                    };
                    let ty = scope.lets[slot].1.clone();
                    let expect = match &ty {
                        Some(ty) => Expect::Type(ty),
                        None => Expect::Unknown,
                    };
                    let typed = self.expr(cx, scope, value, expect);
                    push(&mut out, typed.expr.map(|value| Stmt::Let { slot, value }));
                }
                Statement::LetMany { names, values, var } => {
                    // Every value is computed before a name is in scope
                    // (SPEC.md §7.17.2).
                    let typed: Vec<_> = values
                        .iter()
                        .map(|value| self.expr(cx, scope, value, Expect::Free))
                        .collect();
                    for (name, typed) in names.iter().zip(typed) {
                        self.fresh_name(scope, first, name);
                        let slot = scope.lets.len();
                        if *var {
                            scope.vars.insert(slot);
                        }
                        scope.lets.push((name.text.as_str(), typed.ty.clone()));
                        let_types.push(typed.ty);
                        push(&mut out, typed.expr.map(|value| Stmt::Let { slot, value }));
                    }
                }
                Statement::AssignMany { names, values } => {
                    // Every value is computed before a name gets one
                    // (SPEC.md §7.17.2): each goes to a slot of its own
                    // first.
                    let mut seen: HashMap<&str, Span> = HashMap::new();
                    let mut moves = Vec::new();
                    for (name, value) in names.iter().zip(values) {
                        if let Some(span) = seen.get(name.text.as_str()) {
                            self.report(
                                Diagnostic::new(
                                    Code::DuplicateLet,
                                    scope.path,
                                    name.span,
                                    format!("`{}` gets two values here", name.text),
                                )
                                .with_found(name.text.clone())
                                .with_related(
                                    scope.path,
                                    *span,
                                    "first named here",
                                ),
                            );
                            out = None;
                        } else {
                            seen.insert(&name.text, name.span);
                        }
                        let Some(slot) = self.assigned(scope, name) else {
                            self.expr(cx, scope, value, Expect::Unknown);
                            out = None;
                            continue;
                        };
                        let ty = scope.lets[slot].1.clone();
                        let expect = match &ty {
                            Some(ty) => Expect::Type(ty),
                            None => Expect::Unknown,
                        };
                        let typed = self.expr(cx, scope, value, expect);
                        moves.push((slot, ty, typed.expr));
                    }
                    let mut held = Vec::new();
                    for (slot, ty, value) in moves {
                        let holder = scope.lets.len();
                        scope.lets.push(("", ty.clone()));
                        let_types.push(ty);
                        push(
                            &mut out,
                            value.map(|value| Stmt::Let {
                                slot: holder,
                                value,
                            }),
                        );
                        held.push((slot, holder));
                    }
                    for (slot, holder) in held {
                        push(
                            &mut out,
                            Some(Stmt::Let {
                                slot,
                                value: Expr::Let(holder),
                            }),
                        );
                    }
                }
                Statement::For {
                    name,
                    from,
                    to,
                    invariants,
                    body,
                } => {
                    let from = self.expr(cx, scope, from, Expect::Type(&Ty::Int)).expr;
                    let to = self.expr(cx, scope, to, Expect::Type(&Ty::Int)).expr;
                    self.fresh_name(scope, first, name);
                    let slot = scope.lets.len();
                    scope.lets.push((name.text.as_str(), Some(Ty::Int)));
                    let_types.push(Some(Ty::Int));
                    // The invariants read what is in scope at the loop, and
                    // the loop's name (SPEC.md §7.19.7).
                    let mut named: HashMap<&str, Span> = HashMap::new();
                    let mut kept = Some(Vec::new());
                    for (invariant, e) in invariants {
                        if let Some(span) = named.get(invariant.text.as_str()) {
                            self.duplicate(
                                Code::DuplicateInvariant,
                                scope.path,
                                invariant,
                                *span,
                                "invariant",
                            );
                        } else {
                            named.insert(&invariant.text, invariant.span);
                        }
                        let typed = self.expr(cx, scope, e, Expect::Type(&Ty::Bool));
                        self.sites.push(invariant.span);
                        let site = self.sites.len() - 1;
                        match (kept.as_mut(), typed.expr) {
                            (Some(list), Some(expr)) => list.push(LoopInvariant {
                                name: invariant.text.clone(),
                                expr,
                                site,
                            }),
                            _ => kept = None,
                        }
                    }
                    let body = self.block(cx, scope, first, let_types, result, body);
                    // The loop's name is out of scope after it.
                    first.remove(name.text.as_str());
                    scope.lets[slot].0 = "";
                    push(
                        &mut out,
                        (|| {
                            Some(Stmt::For {
                                slot,
                                from: from?,
                                to: to?,
                                invariants: kept?,
                                body: body?,
                            })
                        })(),
                    );
                }
                Statement::Let { name, value } | Statement::Var { name, value } => {
                    let typed = self.expr(cx, scope, value, Expect::Free);
                    self.fresh_name(scope, first, name);
                    // A let that repeats a name is still in scope under its
                    // slot, so that later lets keep their slots.
                    let slot = scope.lets.len();
                    if matches!(statement, Statement::Var { .. }) {
                        scope.vars.insert(slot);
                    }
                    scope.lets.push((name.text.as_str(), typed.ty.clone()));
                    let_types.push(typed.ty);
                    push(&mut out, typed.expr.map(|value| Stmt::Let { slot, value }));
                }
                Statement::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let cond = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool)).expr;
                    let then = self.block(cx, scope, first, let_types, result, then);
                    let otherwise = match otherwise {
                        Some(block) => self.block(cx, scope, first, let_types, result, block),
                        None => Some(Vec::new()),
                    };
                    push(
                        &mut out,
                        (|| {
                            Some(Stmt::If {
                                cond: cond?,
                                then: then?,
                                otherwise: otherwise?,
                            })
                        })(),
                    );
                }
                Statement::Return(value) => {
                    let expect = match result {
                        Some(ty) => Expect::Type(ty),
                        None => Expect::Unknown,
                    };
                    let typed = self.expr(cx, scope, value, expect);
                    push(&mut out, typed.expr.map(Stmt::Return));
                }
            }
        }
        // The lets of the block are out of scope; their names are free
        // again.
        for (name, _) in &mut scope.lets[start..] {
            first.remove(*name);
            *name = "";
        }
        out
    }

    /// Marks a place where something is proved (SPEC.md §7.19.3).
    fn at(&mut self, span: Span, of: Expr) -> Expr {
        self.sites.push(span);
        Expr::At {
            site: self.sites.len() - 1,
            of: Box::new(of),
        }
    }

    /// The invariants of a value (SPEC.md §7.19.1): `Bool` expressions
    /// over its fields, with unique names.
    fn value_invariants(
        &mut self,
        path: &'a str,
        decl: &'a entia_syntax::ast::Decl,
        signatures: &HashMap<&'a str, Signature>,
        broken: &HashSet<&str>,
    ) {
        let Some(name) = &decl.name else {
            return;
        };
        let scope = Scope {
            path,
            names: "a field of this value",
            params: decl
                .fields
                .iter()
                .map(|f| (f.name.text.as_str(), self.resolve(&f.ty)))
                .collect(),
            lets: Vec::new(),
            vars: HashSet::new(),
        };
        let cx = Cx { signatures, broken };
        let mut first: HashMap<&str, Span> = HashMap::new();
        for invariant in &decl.value_invariants {
            if let Some(span) = first.get(invariant.name.text.as_str()) {
                self.duplicate(
                    Code::DuplicateInvariant,
                    path,
                    &invariant.name,
                    *span,
                    "invariant",
                );
            } else {
                first.insert(&invariant.name.text, invariant.name.span);
            }
            self.sites.clear();
            let before = self.out.len();
            let typed = self.expr(&cx, &scope, &invariant.expr, Expect::Type(&Ty::Bool));
            if let (Some(expr), true, false) = (
                typed.expr,
                self.out.len() == before,
                decl.has_broken_members,
            ) {
                self.invariants.push(crate::run::Invariant {
                    value: self.value_index(&name.text),
                    name: invariant.name.text.clone(),
                    expr,
                    path: path.to_string(),
                    sites: std::mem::take(&mut self.sites),
                });
            }
        }
    }

    fn type_mismatch(&mut self, scope: &Scope<'_>, e: &ValueExpr, expected: &str, found: &str) {
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                scope.path,
                e.span,
                format!("expected {expected}, found {found}"),
            )
            .with_expected(expected.trim_matches('`'))
            .with_found(found.trim_matches('`')),
        );
    }

    /// Makes an expression of type `found` fit `expected`: as it is, or as
    /// the option that holds it (SPEC.md §7.17.5).
    fn coerce(&mut self, scope: &Scope<'_>, e: &ValueExpr, typed: Typed, expected: &Ty) -> Typed {
        let Some(found) = &typed.ty else {
            return Typed::failed();
        };
        let mut layers = 0;
        let mut target = expected;
        loop {
            if target == found {
                let mut expr = typed.expr;
                for _ in 0..layers {
                    expr = expr.map(|e| Expr::Some(Box::new(e)));
                }
                return Typed::of(expected.clone(), expr);
            }
            match target {
                Ty::Option(inner) => {
                    layers += 1;
                    target = inner;
                }
                _ => break,
            }
        }
        let expected = format!("`{}`", ty_text(expected));
        let found = format!("`{}`", ty_text(found));
        self.type_mismatch(scope, e, &expected, &found);
        Typed::failed()
    }

    /// Checks an expression and gives its type and typed form.
    fn expr(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        expect: Expect<'_>,
    ) -> Typed {
        match expect {
            Expect::Type(expected) => self.check(cx, scope, e, expected),
            Expect::Free => self.infer(cx, scope, e, false),
            Expect::Unknown => self.infer(cx, scope, e, true),
        }
    }

    fn expect_of(ty: &Option<Ty>) -> Expect<'_> {
        match ty {
            Some(ty) => Expect::Type(ty),
            None => Expect::Unknown,
        }
    }

    /// An expression where its place says its type.
    fn check(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, expected: &Ty) -> Typed {
        let done = |expr: Expr| Typed::of(expected.clone(), Some(expr));
        match (&e.kind, expected) {
            (ValueExprKind::Group(inner), _) => self.check(cx, scope, inner, expected),
            (ValueExprKind::None, Ty::Option(inner)) => done(Expr::None {
                of: inner.as_ref().clone(),
            }),
            // A literal for an option is the option that holds it.
            (_, Ty::Option(inner)) if flexible(e) => {
                let typed = self.check(cx, scope, e, inner);
                Typed {
                    ty: typed.ty.map(|_| expected.clone()),
                    expr: typed.expr.map(|e| Expr::Some(Box::new(e))),
                }
            }
            (ValueExprKind::Integer(digits), Ty::Int) => match digits.parse::<i64>() {
                Ok(n) => done(Expr::Int(n)),
                Err(_) => {
                    self.report(Diagnostic::new(
                        Code::InvalidLiteral,
                        scope.path,
                        e.span,
                        format!("`{digits}` is above the largest `Int`, 9223372036854775807"),
                    ));
                    Typed::failed()
                }
            },
            (ValueExprKind::Integer(digits) | ValueExprKind::Decimal(digits), Ty::Decimal) => {
                done(Expr::Dec(digits.clone()))
            }
            (ValueExprKind::String(text), Ty::String) => done(Expr::Text(text.clone())),
            (ValueExprKind::String(text), Ty::Date) => {
                if commands::is_date(text) {
                    done(Expr::Text(text.clone()))
                } else {
                    self.report(Diagnostic::new(
                        Code::InvalidLiteral,
                        scope.path,
                        e.span,
                        format!("`{text}` is not a date; a `Date` is written `\"YYYY-MM-DD\"`"),
                    ));
                    Typed::failed()
                }
            }
            (ValueExprKind::String(text), Ty::Instant) => {
                if commands::is_instant(text) {
                    done(Expr::Text(text.clone()))
                } else {
                    self.report(Diagnostic::new(
                        Code::InvalidLiteral,
                        scope.path,
                        e.span,
                        format!(
                            "`{text}` is not an instant; an `Instant` is written \
                             `\"YYYY-MM-DDThh:mm:ssZ\"`"
                        ),
                    ));
                    Typed::failed()
                }
            }
            (ValueExprKind::List(items), Ty::List(element)) => {
                let items: Vec<Typed> = items
                    .iter()
                    .map(|item| self.check(cx, scope, item, element))
                    .collect();
                let exprs: Option<Vec<Expr>> = items.into_iter().map(|t| t.expr).collect();
                Typed::of(
                    expected.clone(),
                    exprs.map(|items| Expr::List {
                        element: element.as_ref().clone(),
                        items,
                    }),
                )
            }
            // Arithmetic on numbers of the expected type.
            (
                ValueExprKind::Unary {
                    op: UnaryOp::Neg,
                    of,
                    ..
                },
                Ty::Int | Ty::Decimal,
            ) => {
                let of = self.check(cx, scope, of, expected);
                Typed::of(
                    expected.clone(),
                    of.expr.map(|of| Expr::Neg {
                        dec: *expected == Ty::Decimal,
                        of: Box::new(of),
                    }),
                )
            }
            (
                ValueExprKind::Binary {
                    op: op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul),
                    left,
                    right,
                    ..
                },
                Ty::Int | Ty::Decimal,
            ) => {
                let left = self.check(cx, scope, left, expected);
                let right = self.check(cx, scope, right, expected);
                Typed::of(
                    expected.clone(),
                    arith(*op, *expected == Ty::Decimal, left.expr, right.expr),
                )
            }
            (
                ValueExprKind::Integer(_)
                | ValueExprKind::Decimal(_)
                | ValueExprKind::String(_)
                | ValueExprKind::None
                | ValueExprKind::List(_),
                _,
            ) => {
                let expected = format!("`{}`", ty_text(expected));
                self.type_mismatch(scope, e, &expected, describe(e));
                Typed::failed()
            }
            _ => {
                let typed = self.infer(cx, scope, e, false);
                self.coerce(scope, e, typed, expected)
            }
        }
    }

    /// The two operands of a comparison or of an arithmetic operator: the
    /// side that is not a literal says the type for the other
    /// (SPEC.md §7.17.5).
    fn operands(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        left: &ValueExpr,
        right: &ValueExpr,
        quiet: bool,
    ) -> (Typed, Typed) {
        if flexible(left) && !flexible(right) {
            let right = self.infer(cx, scope, right, quiet);
            let left = self.expr(cx, scope, left, Self::expect_of(&right.ty));
            (left, right)
        } else {
            let left = self.infer(cx, scope, left, quiet);
            let right = self.expr(cx, scope, right, Self::expect_of(&left.ty));
            (left, right)
        }
    }

    /// An expression whose place does not say its type. `quiet`: the place
    /// would have said it, but that was reported already, so a literal that
    /// needs it is not reported.
    fn infer(&mut self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr, quiet: bool) -> Typed {
        match &e.kind {
            ValueExprKind::Group(inner) => self.infer(cx, scope, inner, quiet),
            ValueExprKind::Integer(_) => self.check(cx, scope, e, &Ty::Int),
            ValueExprKind::Decimal(_) => self.check(cx, scope, e, &Ty::Decimal),
            ValueExprKind::String(text) => Typed::of(Ty::String, Some(Expr::Text(text.clone()))),
            ValueExprKind::Bool(b) => Typed::of(Ty::Bool, Some(Expr::Bool(*b))),
            ValueExprKind::None => {
                if !quiet {
                    self.report(
                        Diagnostic::new(
                            Code::TypeNotKnown,
                            scope.path,
                            e.span,
                            "nothing here says which `Option` this `none` is; give it where a \
                             type is expected (a parameter, a field, the result)",
                        )
                        .with_found("none"),
                    );
                }
                Typed::failed()
            }
            ValueExprKind::List(items) => {
                let Some((first, rest)) = items.split_first() else {
                    if !quiet {
                        self.report(
                            Diagnostic::new(
                                Code::TypeNotKnown,
                                scope.path,
                                e.span,
                                "nothing here says what this empty list holds; give it where \
                                 a type is expected (a parameter, a field, the result)",
                            )
                            .with_found("[]"),
                        );
                    }
                    return Typed::failed();
                };
                let first = self.infer(cx, scope, first, quiet);
                let rest: Vec<Typed> = rest
                    .iter()
                    .map(|item| self.expr(cx, scope, item, Self::expect_of(&first.ty)))
                    .collect();
                let Some(element) = first.ty.clone() else {
                    return Typed::failed();
                };
                let exprs: Option<Vec<Expr>> =
                    std::iter::once(first).chain(rest).map(|t| t.expr).collect();
                Typed::of(
                    Ty::List(Box::new(element.clone())),
                    exprs.map(|items| Expr::List { element, items }),
                )
            }
            ValueExprKind::Name(name) => {
                if let Some(k) = scope.lets.iter().rposition(|(n, _)| n == name) {
                    return Typed {
                        ty: scope.lets[k].1.clone(),
                        expr: Some(Expr::Let(k)),
                    };
                }
                if let Some(k) = scope.params.iter().position(|(n, _)| n == name) {
                    return Typed {
                        ty: scope.params[k].1.clone(),
                        expr: Some(Expr::Param(k)),
                    };
                }
                let as_name = Name {
                    text: name.clone(),
                    span: e.span,
                };
                let candidates = scope
                    .params
                    .iter()
                    .chain(&scope.lets)
                    .map(|(n, _)| *n)
                    .collect::<Vec<_>>();
                self.report(
                    Diagnostic::new(
                        Code::UnknownName,
                        scope.path,
                        e.span,
                        format!("`{name}` is not {}", scope.names),
                    )
                    .with_expected(scope.names)
                    .with_found(name.clone())
                    .with_fix(suggestion(&as_name, candidates)),
                );
                Typed::failed()
            }
            ValueExprKind::Call { name, args, close } => {
                let Some(signature) = cx.signatures.get(name.text.as_str()) else {
                    if !cx.broken.contains(name.text.as_str()) {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownFunction,
                                scope.path,
                                name.span,
                                format!("the program has no function `{}`", name.text),
                            )
                            .with_expected("a function")
                            .with_found(name.text.clone())
                            .with_fix(suggestion(name, cx.signatures.keys().copied())),
                        );
                    }
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed::failed();
                };
                if args.len() != signature.params.len() {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            scope.path,
                            *close,
                            format!(
                                "`{}` takes {} argument(s), found {}",
                                name.text,
                                signature.params.len(),
                                args.len()
                            ),
                        )
                        .with_expected(signature.params.len().to_string())
                        .with_found(args.len().to_string()),
                    );
                    for arg in args {
                        self.infer(cx, scope, arg, true);
                    }
                    return Typed {
                        ty: signature.result.clone(),
                        expr: None,
                    };
                }
                let typed: Vec<Typed> = args
                    .iter()
                    .zip(&signature.params)
                    .map(|(arg, param)| match param {
                        Some(Ty::ValueRef(shape)) if self.is_shape(shape) => {
                            self.fit(cx, scope, arg, shape)
                        }
                        _ => self.expr(cx, scope, arg, Self::expect_of(param)),
                    })
                    .collect();
                let exprs: Option<Vec<Expr>> = typed.into_iter().map(|t| t.expr).collect();
                Typed {
                    ty: signature.result.clone(),
                    expr: exprs.map(|args| {
                        self.at(
                            name.span,
                            Expr::Call {
                                function: signature.index,
                                args,
                            },
                        )
                    }),
                }
            }
            ValueExprKind::Record { name, fields } => {
                let Some(declared) = self.declared.get(name.text.as_str()) else {
                    if !self.unknown_ok.contains(&name.text) {
                        let candidates: Vec<&str> = self
                            .declared
                            .iter()
                            .filter(|(_, d)| d.kind == DeclKind::Value)
                            .map(|(n, _)| *n)
                            .collect();
                        self.report(
                            Diagnostic::new(
                                Code::UnknownType,
                                scope.path,
                                name.span,
                                format!("unknown type `{}`", name.text),
                            )
                            .with_expected("a value")
                            .with_found(name.text.clone())
                            .with_fix(suggestion(name, candidates)),
                        );
                    }
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                };
                let decl = declared.decl;
                if declared.kind != DeclKind::Value {
                    let kind = match declared.kind {
                        DeclKind::Aggregate => "an aggregate",
                        DeclKind::Shape => "a shape",
                        _ => "an entity",
                    };
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            name.span,
                            format!(
                                "`{}` is {kind}; only a value is written `Name {{ ... }}` in an \
                                 expression",
                                name.text
                            ),
                        )
                        .with_expected("a value")
                        .with_found(name.text.clone()),
                    );
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                }
                let given = self.field_values(cx, scope, &name.text, decl, fields);
                let missing: Vec<&str> = decl
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !given.iter().any(|(k, _)| k == i))
                    .map(|(_, f)| f.name.text.as_str())
                    .collect();
                let ty = Ty::ValueRef(name.text.clone());
                if !missing.is_empty() {
                    if !decl.has_broken_members {
                        self.report(
                            Diagnostic::new(
                                Code::MissingField,
                                scope.path,
                                name.span,
                                format!(
                                    "`{} {{ }}` must give every field; missing: {}",
                                    name.text,
                                    missing.join(", ")
                                ),
                            )
                            .with_expected(missing.join(", ")),
                        );
                    }
                    return Typed::of(ty, None);
                }
                let mut ordered: Vec<Option<Expr>> = vec![None; decl.fields.len()];
                for (index, value) in given {
                    ordered[index] = value;
                }
                let exprs: Option<Vec<Expr>> = ordered.into_iter().collect();
                let value = self.value_index(&name.text);
                Typed::of(
                    ty,
                    exprs.map(|fields| self.at(name.span, Expr::Record { value, fields })),
                )
            }
            ValueExprKind::With { base, fields } => {
                let typed = self.infer(cx, scope, base, quiet);
                // A shape is read-only: there is no copy of it (SPEC.md §7.18.4).
                let value = match &typed.ty {
                    Some(Ty::ValueRef(shape)) if self.is_shape(shape) => {
                        let found = format!("the shape `{shape}`");
                        self.type_mismatch(scope, base, "a value", &found);
                        None
                    }
                    _ => self.value_of(scope, base, &typed),
                };
                let Some((name, decl)) = value else {
                    for (_, value) in fields {
                        self.infer(cx, scope, value, true);
                    }
                    return Typed::failed();
                };
                let given = self.field_values(cx, scope, &name, decl, fields);
                let exprs: Option<Vec<(usize, Expr)>> = given
                    .into_iter()
                    .map(|(index, value)| Some((index, value?)))
                    .collect();
                let value = self.value_index(&name);
                let expr = match (typed.expr, exprs) {
                    (Some(base), Some(fields)) => Some(self.at(
                        e.span,
                        Expr::With {
                            base: Box::new(base),
                            value,
                            fields,
                        },
                    )),
                    _ => None,
                };
                Typed::of(Ty::ValueRef(name), expr)
            }
            ValueExprKind::Field { of, field } => {
                let typed = self.infer(cx, scope, of, quiet);
                let Some((name, decl)) = self.value_of(scope, of, &typed) else {
                    return Typed::failed();
                };
                let Some(index) = decl.fields.iter().position(|f| f.name.text == field.text) else {
                    if !decl.has_broken_members {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownField,
                                scope.path,
                                field.span,
                                format!("`{name}` has no field `{}`", field.text),
                            )
                            .with_expected(format!("a field of `{name}`"))
                            .with_found(field.text.clone())
                            .with_fix(suggestion(
                                field,
                                decl.fields.iter().map(|f| f.name.text.as_str()),
                            )),
                        );
                    }
                    return Typed::failed();
                };
                let value = self.value_index(&name);
                Typed {
                    ty: self.resolve(&decl.fields[index].ty),
                    expr: typed.expr.map(|of| Expr::Field {
                        of: Box::new(of),
                        value,
                        field: index,
                    }),
                }
            }
            ValueExprKind::Unary {
                op: UnaryOp::Not,
                of,
                ..
            } => {
                let of = self.check(cx, scope, of, &Ty::Bool);
                Typed::of(Ty::Bool, of.expr.map(|of| Expr::Not(Box::new(of))))
            }
            ValueExprKind::Unary {
                op: UnaryOp::Neg,
                of,
                ..
            } => {
                let typed = self.infer(cx, scope, of, quiet);
                match &typed.ty {
                    Some(ty @ (Ty::Int | Ty::Decimal)) => Typed::of(
                        ty.clone(),
                        typed.expr.map(|of| Expr::Neg {
                            dec: *ty == Ty::Decimal,
                            of: Box::new(of),
                        }),
                    ),
                    Some(other) => {
                        let found = format!("`{}`", ty_text(other));
                        self.type_mismatch(scope, of, "`Int` or `Decimal`", &found);
                        Typed::failed()
                    }
                    None => Typed::failed(),
                }
            }
            ValueExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
                left,
                right,
                ..
            } => {
                let left = self.check(cx, scope, left, &Ty::Bool);
                let right = self.check(cx, scope, right, &Ty::Bool);
                let expr = match (left.expr, right.expr) {
                    (Some(left), Some(right)) => {
                        let (left, right) = (Box::new(left), Box::new(right));
                        Some(match op {
                            BinaryOp::And => Expr::And(left, right),
                            BinaryOp::Or => Expr::Or(left, right),
                            _ => Expr::Implies(left, right),
                        })
                    }
                    _ => None,
                };
                Typed::of(Ty::Bool, expr)
            }
            ValueExprKind::Binary {
                op: op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul),
                left: left_expr,
                right: right_expr,
                ..
            } => {
                let (left, right) = self.operands(cx, scope, left_expr, right_expr, quiet);
                let ty = left.ty.clone().or(right.ty.clone());
                match ty {
                    Some(ty @ (Ty::Int | Ty::Decimal)) => {
                        let expr = arith(*op, ty == Ty::Decimal, left.expr, right.expr);
                        Typed::of(ty, expr)
                    }
                    Some(other) => {
                        let found = format!("`{}`", ty_text(&other));
                        let at = if left.ty.is_some() {
                            left_expr
                        } else {
                            right_expr
                        };
                        self.type_mismatch(scope, at, "`Int` or `Decimal`", &found);
                        Typed::failed()
                    }
                    None => Typed::failed(),
                }
            }
            ValueExprKind::Binary {
                op:
                    op @ (BinaryOp::Less
                    | BinaryOp::LessEqual
                    | BinaryOp::Greater
                    | BinaryOp::GreaterEqual),
                op_span,
                left: left_expr,
                right: right_expr,
            } => {
                let (left, right) = self.operands(cx, scope, left_expr, right_expr, quiet);
                let ty = left.ty.clone().or(right.ty.clone());
                match ty {
                    Some(ty @ (Ty::Int | Ty::Decimal)) => {
                        let expr = match (left.expr, right.expr) {
                            (Some(left), Some(right)) => Some(Expr::Order {
                                op: match op {
                                    BinaryOp::Less => OrderOp::Lt,
                                    BinaryOp::LessEqual => OrderOp::Le,
                                    BinaryOp::Greater => OrderOp::Gt,
                                    _ => OrderOp::Ge,
                                },
                                dec: ty == Ty::Decimal,
                                left: Box::new(left),
                                right: Box::new(right),
                            }),
                            _ => None,
                        };
                        Typed::of(Ty::Bool, expr)
                    }
                    Some(Ty::String | Ty::Date | Ty::Instant) => {
                        self.report(
                            Diagnostic::new(
                                Code::NotYetSupported,
                                scope.path,
                                *op_span,
                                format!(
                                    "`{}` on text, dates and instants is not supported yet",
                                    op.text()
                                ),
                            )
                            .with_found("ordering"),
                        );
                        Typed::of(Ty::Bool, None)
                    }
                    Some(other) => {
                        let found = format!("`{}`", ty_text(&other));
                        let at = if left.ty.is_some() {
                            left_expr
                        } else {
                            right_expr
                        };
                        self.type_mismatch(scope, at, "`Int` or `Decimal`", &found);
                        Typed::of(Ty::Bool, None)
                    }
                    None => Typed::of(Ty::Bool, None),
                }
            }
            ValueExprKind::Binary {
                op: op @ (BinaryOp::Equal | BinaryOp::NotEqual),
                left,
                right,
                ..
            } => {
                let (left_expr, right_expr) = (left, right);
                let (left, right) = self.operands(cx, scope, left, right, quiet);
                // Shapes are not compared: compare their fields (SPEC.md §7.18.4).
                if let Some(ty) = left.ty.as_ref().or(right.ty.as_ref())
                    && self.mentions_shape(ty)
                {
                    let found = format!(
                        "`{}`; a shape is not compared, compare its fields",
                        ty_text(ty)
                    );
                    let at = if left.ty.is_some() {
                        left_expr
                    } else {
                        right_expr
                    };
                    self.type_mismatch(scope, at, "something that can be compared", &found);
                    return Typed::of(Ty::Bool, None);
                }
                let expr = match (left.ty.or(right.ty), left.expr, right.expr) {
                    (Some(ty), Some(left), Some(right)) => {
                        let equal = Expr::Equal {
                            ty,
                            left: Box::new(left),
                            right: Box::new(right),
                        };
                        Some(match op {
                            BinaryOp::Equal => equal,
                            _ => Expr::Not(Box::new(equal)),
                        })
                    }
                    _ => None,
                };
                Typed::of(Ty::Bool, expr)
            }
        }
    }

    /// The value type of an expression that must be a value (before
    /// `.field` or `with`).
    fn value_of(
        &mut self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        typed: &Typed,
    ) -> Option<(String, &'a entia_syntax::ast::Decl)> {
        match typed.ty.as_ref()? {
            Ty::ValueRef(name) => {
                let decl = self.declared.get(name.as_str())?.decl;
                Some((name.clone(), decl))
            }
            other => {
                let found = format!("`{}`", ty_text(other));
                self.type_mismatch(scope, e, "a value", &found);
                None
            }
        }
    }

    /// The fields of a `Name { }` or a `with { }`: each a field of the
    /// value, named once. Returns the field indices with their values, in
    /// the order written.
    fn field_values(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        decl: &'a entia_syntax::ast::Decl,
        fields: &[(Name, ValueExpr)],
    ) -> Vec<(usize, Option<Expr>)> {
        let mut seen: HashMap<&str, Span> = HashMap::new();
        let mut out = Vec::new();
        for (field, value) in fields {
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
                self.infer(cx, scope, value, true);
                continue;
            }
            seen.insert(&field.text, field.span);
            match decl.fields.iter().position(|f| f.name.text == field.text) {
                Some(index) => {
                    let expected = self.resolve(&decl.fields[index].ty);
                    let typed = self.expr(cx, scope, value, Self::expect_of(&expected));
                    out.push((index, typed.expr));
                }
                None => {
                    if !decl.has_broken_members {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownField,
                                scope.path,
                                field.span,
                                format!("`{name}` has no field `{}`", field.text),
                            )
                            .with_expected(format!("a field of `{name}`"))
                            .with_found(field.text.clone())
                            .with_fix(suggestion(
                                field,
                                decl.fields.iter().map(|f| f.name.text.as_str()),
                            )),
                        );
                    }
                    self.infer(cx, scope, value, true);
                }
            }
        }
        out
    }
}

struct Cx<'c, 'a> {
    signatures: &'c HashMap<&'a str, Signature>,
    broken: &'c HashSet<&'c str>,
}

fn mentions_entity(ty: &Ty) -> bool {
    match ty {
        Ty::EntityRef(_) => true,
        Ty::List(inner) | Ty::Option(inner) => mentions_entity(inner),
        _ => false,
    }
}

fn arith(op: BinaryOp, dec: bool, left: Option<Expr>, right: Option<Expr>) -> Option<Expr> {
    Some(Expr::Arith {
        op: match op {
            BinaryOp::Add => ArithOp::Add,
            BinaryOp::Sub => ArithOp::Sub,
            _ => ArithOp::Mul,
        },
        dec,
        left: Box::new(left?),
        right: Box::new(right?),
    })
}
