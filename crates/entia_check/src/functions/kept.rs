//! Functions that are values (SPEC.md §7.50): what a function type is
//! written for (a `let`, a field, an item of a list, a result) holds a lambda
//! or a function given by its name, and `value(args)` calls it.
//!
//! When the program runs there are no functions as values (§7.39.5): each
//! function type that is kept is a choice of the run form, with one
//! case for each function that is kept as one somewhere in the
//! program, holding what that function reads of the place it was written
//! (a lambda's captures). A call of a value is a call of one function of
//! the run form per function type, which tests the case and calls that
//! function. Core, the code generator, the proofs and Lean see only
//! choices, values and calls, as they already do.

use super::fitting::{Fitted, Route};
use super::{Cx, Expect, Given, Instance, Scope, Typed, ty_text};
use crate::Checker;
use crate::core::{Field, Ty};
use crate::run::{Expr, FnStmt, Function as RunFunction, Places, Refined, Role};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Dimension, Name, TypeRef, ValueExpr, ValueExprKind};

/// A function type of values: in the run form the choice named by
/// the type's text, and the function `call` that calls what it holds.
#[derive(Debug, Clone)]
pub(crate) struct KeptType {
    pub(crate) ty: Ty,
    /// The index in the run form of the function that calls the case a
    /// value of the choice holds.
    pub(crate) call: usize,
}

/// One function that is a value: a case of its type's choice.
#[derive(Debug, Clone)]
pub(crate) struct KeptCase {
    /// Its type, among the kept types.
    pub(crate) kind: usize,
    pub(crate) given: Given,
    /// The function that was written, and how it is read as its type: two
    /// cases of one type are the same function where these are the same
    /// (SPEC.md §7.50.8).
    pub(super) written: Written,
    pub(super) route: Route,
    /// Where it was a value of another type first: which of `fitted`, and
    /// the case it was.
    from: Option<(usize, usize)>,
}

/// A function as it was written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Written {
    /// One of the run form, by its index.
    Run(usize),
    /// One that the compiler provides.
    Provided(String),
}

/// What the run form gets of the functions that are values: per kept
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

impl<'a> Checker<'a> {
    /// Whether a value of this type keeps a function somewhere in it
    /// (SPEC.md §7.50.4): such a value does not cross the edge of the
    /// program.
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
                let held = self.held_types(name);
                held.iter().any(|t| self.holds_function_in(t, seen))
            }
            _ => false,
        }
    }

    /// The types of what a value of the declared type `name` holds: its fields,
    /// those of its states, its cases, and what it refines.
    pub(super) fn held_types(&self, name: &str) -> Vec<Ty> {
        let Some(decl) = self.declared.get(name).map(|d| d.decl) else {
            return Vec::new();
        };
        let states = decl.dimensions.iter().flat_map(|d| &d.states);
        let fields = (decl.fields.iter()).chain(states.flat_map(|state| &state.fields));
        (decl.cases.iter())
            .chain(fields.map(|f| &f.ty))
            .chain(&decl.refines)
            .filter_map(|ty| self.resolve(ty))
            .collect()
    }

    /// A value that keeps a function where the program's data or input is:
    /// not yet (SPEC.md §7.50.4).
    pub(crate) fn kept_outside(&mut self, path: &str, ty: &TypeRef, place: &str) {
        let Some(resolved) = self.resolve(ty) else {
            return;
        };
        if self.holds_function(&resolved) {
            self.keeps_outside(path, ty.name.span, &ty_text(&resolved), place);
        }
    }

    /// As `kept_outside`, for the states an aggregate or an entity is in.
    pub(crate) fn kept_in_states(&mut self, path: &str, dimension: &Dimension) {
        let mut fields = dimension.states.iter().flat_map(|state| &state.fields);
        if fields.any(|f| (self.resolve(&f.ty)).is_some_and(|ty| self.holds_function(&ty))) {
            let place = "a field of an aggregate or an entity";
            self.keeps_outside(path, dimension.name.span, &dimension.name.text, place);
        }
    }

    fn keeps_outside(&mut self, path: &str, span: Span, what: &str, place: &str) {
        self.report(
            Diagnostic::new(
                Code::NotYetSupported,
                path,
                span,
                format!("`{what}` keeps a function; such a value is not yet {place}"),
            )
            .with_found(format!("value keeping a function as {place}")),
        );
    }

    /// The kept type `ty`, made the first time: its function of the run
    /// form, whose body is written once every kept function is known
    /// (`kept_bodies`).
    pub(super) fn kept_type(&mut self, ty: &Ty) -> usize {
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
            declared: None,
            role: Role::Plain,
            refined: Refined {
                params: refined,
                result: Some(result.kept()),
                lets: Vec::new(),
                sites: Vec::new(),
                ensures: Vec::new(),
                new: Vec::new(),
                given: Vec::new(),
                as_written: None,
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
        let (written, route) = self.written_by(given.function);
        let known = (self.kept_cases.iter())
            .position(|c| c.kind == kind && c.written == written && c.route == route);
        let global = known.unwrap_or_else(|| self.new_case(kind, given, written, route, None));
        (self.case_place(global), self.kept_record(global))
    }

    /// The written function that the function `function` of the run form is, and
    /// how that is read (SPEC.md §7.63.5).
    pub(super) fn written_by(&self, function: usize) -> (Written, Route) {
        if let Some(called) = self.called_as.iter().find(|c| c.function == function) {
            return (called.written.clone(), called.route.clone());
        }
        let named = (self.named_functions.iter()).find(|f| f.given.function == function);
        match named {
            Some(named) => (named.written.clone(), named.route.clone()),
            None => (Written::Run(function), Route::Same),
        }
    }

    fn new_case(
        &mut self,
        kind: usize,
        mut given: Given,
        written: Written,
        route: Route,
        from: Option<(usize, usize)>,
    ) -> usize {
        // Functions kept as values of other types are told apart by those.
        let taken = |name: &str| self.kept_cases.iter().any(|c| c.given.name == name);
        if taken(&given.name)
            && let Ty::Function { params, result } = &self.kept_types[kind].ty
        {
            let types: Vec<String> = params.iter().map(Ty::text).collect();
            let mut name = format!("{}({})", given.name, types.join(", "));
            if taken(&name) {
                name = format!("{name}: {}", result.text());
            }
            while taken(&name) {
                name.push('\'');
            }
            given.name = name;
        }
        self.kept_cases.push(KeptCase {
            kind,
            given,
            written,
            route,
            from,
        });
        self.kept_cases.len() - 1
    }

    /// The index of a kept case among those of its type.
    fn case_place(&self, global: usize) -> usize {
        let kind = self.kept_cases[global].kind;
        (self.kept_cases[..global].iter())
            .filter(|c| c.kind == kind)
            .count()
    }

    /// The index in the run form's values of what a kept case holds.
    fn kept_record(&self, global: usize) -> usize {
        self.value_order.len() + self.shape_order.len() + global
    }

    /// The index in the run form's choices of a kept type.
    fn kept_choice(&self, kind: usize) -> usize {
        self.choice_order.len() + kind
    }

    /// What is given where a function type is asked for (SPEC.md §7.50.2):
    /// a lambda, the name of a function, a parameter that takes a
    /// function, or any value that is one.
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
        if !self.writes_function(cx, scope, value) {
            // A value that is a function, or anything else, which is then not
            // of the function type.
            let typed = self.infer_for(cx, scope, value, ty);
            return match &typed.ty {
                Some(found) if let Some(way) = self.way(found, ty) => {
                    self.taken(scope.path, value.span, typed.expr, &way, ty)
                }
                Some(found) => {
                    let found = format!("`{}`", ty_text(found));
                    self.type_mismatch(
                        scope,
                        value,
                        &format!(
                            "a lambda, the name of a function or a value that is one (`{}`)",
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
        if let Some(own) = self.own_type(scope, value, params, result)
            && own != *ty
            && let Some(way) = self.way(&own, ty)
        {
            let typed = self.kept_value(cx, scope, field, value, &own);
            return match typed.ty {
                Some(_) => self.taken(scope.path, value.span, typed.expr, &way, ty),
                None => typed,
            };
        }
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
                    written: Places::default(),
                }),
            }),
        )
    }

    /// The type of a lambda whose names have types written, or of a parameter
    /// that takes a function, given where a function of these is asked for.
    pub(super) fn own_type(
        &self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        params: &[Ty],
        result: &Ty,
    ) -> Option<Ty> {
        match &e.ungrouped().kind {
            ValueExprKind::Name(name) => scope.function(name).map(|p| Ty::Function {
                params: p.params.clone(),
                result: Box::new(p.result.clone()),
            }),
            _ => self.lambda_type(e, params, result),
        }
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

    /// A call of what `typed` holds, a function that is written `field`
    /// (SPEC.md §7.50.3): a field, a `let`, an expression.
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
        // One of a refinement is a function as its base is (SPEC.md §7.23.3).
        let Ty::Function { params, result } = ty.plain() else {
            let called = match field.text.is_empty() {
                true => "what is called here".to_string(),
                false => format!("`{}`", field.text),
            };
            let why = match &ty {
                Ty::Option(inner) if matches!(inner.plain(), Ty::Function { .. }) => {
                    "which may be `none`; ask that first"
                }
                _ => "not a function; only a function is called",
            };
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    field.span,
                    format!("{called} is `{}`, {why}", ty_text(&ty)),
                )
                .with_expected("a function")
                .with_found(ty_text(&ty)),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return Typed::failed();
        };
        if args.len() != params.len() {
            let called = match field.text.is_empty() {
                true => "called here".to_string(),
                false => format!("`{}`", field.text),
            };
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    close,
                    format!(
                        "the function {called} takes {} argument(s); {} given",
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
                Some(expr) => exprs.push((arg.span.start, param.clone(), expr)),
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
        let kind = self.kept_type(ty.plain());
        // Its place, as every call has: what it puts in an aggregate is
        // reported there (SPEC.md §7.14.3).
        let span = match field.text.is_empty() {
            true => close,
            false => field.span,
        };
        // What is called comes last, and is written before what it is given.
        exprs.push((field.span.start, ty.kept(), function));
        let function = self.kept_types[kind].call;
        let written = self.places(args.iter().map(|arg| arg.span));
        let call = Expr::in_turn(exprs, |args| {
            let call = Expr::Call {
                function,
                args,
                written,
            };
            self.at(span, call)
        });
        Typed::of(result, Some(call))
    }

    /// A value that is a function, given where a parameter takes one
    /// (SPEC.md §7.50.3): the function that calls it, with the value it holds after the arguments.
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

    /// Makes the case that every function kept as one type is where it is read
    /// as another (SPEC.md §7.63.5), now that every function that is kept is known.
    fn read_cases(&mut self) {
        let mut next = 0;
        while let Some(case) = self.kept_cases.get(next).cloned() {
            for (k, fitted) in self.fitted.clone().into_iter().enumerate() {
                if fitted.call.is_none() || fitted.found != self.kept_types[case.kind].ty {
                    continue;
                }
                let kind = self.kept_type(&fitted.target);
                let route = case.route.clone().then(fitted.route);
                let same =
                    |c: &KeptCase| c.kind == kind && c.written == case.written && c.route == route;
                if !self.kept_cases.iter().any(same) {
                    let given = case.given.clone();
                    self.new_case(kind, given, case.written.clone(), route, Some((k, next)));
                }
            }
            next += 1;
        }
    }

    /// The case that the kept case `global` is as a value of the target of
    /// `fitted`.
    fn read_case(&self, global: usize, fitted: &Fitted) -> usize {
        let case = &self.kept_cases[global];
        let route = case.route.clone().then(fitted.route.clone());
        (self.kept_cases.iter())
            .position(|c| {
                self.kept_types[c.kind].ty == fitted.target
                    && c.written == case.written
                    && c.route == route
            })
            .expect("made by `read_cases`")
    }

    /// The kept case `to` with what the case `from` in `held` holds: the same
    /// function as a value of another type.
    fn case_again(&self, held: Expr, from: usize, to: usize) -> Expr {
        let (one, other) = (&self.kept_cases[from], &self.kept_cases[to]);
        let fields = (0..one.given.captures.len())
            .map(|field| Expr::Field {
                of: Box::new(Expr::CaseOf {
                    of: Box::new(held.clone()),
                    choice: self.kept_choice(one.kind),
                    case: self.case_place(from),
                }),
                value: self.kept_record(from),
                field,
            })
            .collect();
        Expr::Case {
            choice: self.kept_choice(other.kind),
            case: self.case_place(to),
            of: Box::new(Expr::Record {
                value: self.kept_record(to),
                fields,
                written: Places::default(),
            }),
        }
    }

    /// Writes the body of the function of each kept type and of each reading of
    /// one as another, now that every function that is kept is known: a `when`
    /// on the case, each arm calling its function with the arguments and
    /// then what it kept, or making the case that it is of the other type.
    pub(super) fn kept_bodies(&mut self, out: &mut [RunFunction]) {
        self.read_cases();
        let of_kind = |kind: usize| {
            let cases = self.kept_cases.iter().enumerate();
            cases.filter(move |(_, c)| c.kind == kind)
        };
        let mut bodies = Vec::new();
        for (kind, kept) in self.kept_types.iter().enumerate() {
            let Ty::Function { params, .. } = &kept.ty else {
                continue;
            };
            let held = params.len();
            let arms = of_kind(kind).map(|(global, case)| {
                let mut args: Vec<Expr> = (0..held).map(Expr::Param).collect();
                // One that is read as this type is called as what it was.
                if let Some((fitted, before)) = case.from {
                    args.push(self.case_again(Expr::Param(held), global, before));
                    let function = self.fitted[fitted].call.expect("of function types");
                    return Expr::Call {
                        function,
                        args,
                        written: Places::default(),
                    };
                }
                let value = self.kept_record(global);
                args.extend((0..case.given.captures.len()).map(|field| Expr::Field {
                    of: Box::new(Expr::CaseOf {
                        of: Box::new(Expr::Param(held)),
                        choice: self.kept_choice(kind),
                        case: self.case_place(global),
                    }),
                    value,
                    field,
                }));
                Expr::Call {
                    function: case.given.function,
                    args,
                    written: Places::default(),
                }
            });
            bodies.push((kept.call, held, arms.collect::<Vec<Expr>>()));
        }
        for fitted in self.fitted.iter().filter(|f| f.call.is_some()) {
            let kind = (self.kept_types.iter())
                .position(|k| k.ty == fitted.found)
                .expect("a kept type");
            let arms = of_kind(kind)
                .map(|(k, _)| self.case_again(Expr::Param(0), k, self.read_case(k, fitted)));
            bodies.push((fitted.function, 0, arms.collect()));
        }
        for (index, held, arms) in bodies {
            let name = &self.instances[index - self.instance_base].name;
            if let Some(function) = out.iter_mut().find(|f| f.name == *name) {
                function.body = match arms.is_empty() {
                    // No function is kept as this type yet, so no value of
                    // it exists and the call is never made; its body only
                    // has to be of the type (SPEC.md §7.50.5).
                    true => vec![FnStmt::Return(Expr::Call {
                        function: index,
                        args: (0..=held).map(Expr::Param).collect(),
                        written: Places::default(),
                    })],
                    false => vec![FnStmt::Match {
                        of: Expr::Param(held),
                        arms: (arms.into_iter())
                            .map(|e| vec![FnStmt::Return(e)])
                            .collect(),
                    }],
                };
            }
        }
    }

    /// Whether a function of this type can be given, or give, one of the same
    /// type, or of one that is read as it or that it is read as: such a
    /// type is in what its own types hold.
    pub(super) fn takes_itself(&self, ty: &Ty) -> bool {
        let all = self.read_with(ty);
        let mut seen = Vec::new();
        self.types_of(&all)
            .any(|inner| self.holds_type(inner, &all, &mut seen))
    }

    /// What functions of these types are given and give.
    fn types_of<'t>(&self, all: &'t [Ty]) -> impl Iterator<Item = &'t Ty> {
        all.iter().flat_map(|ty| match ty {
            Ty::Function { params, result } => params.iter().chain([&**result]).collect(),
            _ => Vec::new(),
        })
    }

    fn holds_type(&self, ty: &Ty, sought: &[Ty], seen: &mut Vec<Ty>) -> bool {
        if sought.iter().any(|sought| ty.erased() == sought.erased()) {
            return true;
        }
        if seen.contains(ty) {
            return false;
        }
        seen.push(ty.clone());
        match ty {
            Ty::Function { .. } => {
                let all = self.read_with(ty);
                self.types_of(&all)
                    .any(|t| self.holds_type(t, sought, seen))
            }
            Ty::List(inner) | Ty::Option(inner) => self.holds_type(inner, sought, seen),
            Ty::Refined { base, .. } => self.holds_type(base, sought, seen),
            Ty::ValueRef(name) | Ty::Choice(name) => {
                let held = self.held_types(name);
                held.iter().any(|t| self.holds_type(t, sought, seen))
            }
            _ => false,
        }
    }

    /// The functions that a body makes into values.
    pub(super) fn made_functions(&self, body: &[FnStmt], out: &mut Vec<usize>) {
        let declared = self.choice_order.len();
        super::typed_each(body, &mut |e| {
            if let Expr::Case { choice, case, .. } = e
                && let Some(kind) = choice.checked_sub(declared)
            {
                let mut cases = self.kept_cases.iter().filter(|c| c.kind == kind);
                out.extend(cases.nth(*case).map(|c| c.given.function));
            }
        });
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

    /// Whether a side of `=` or `/=` is a lambda (SPEC.md §7.50.8): written
    /// there, it is a function of its own, never equal to another (`E0226`).
    pub(super) fn lambda_compared(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        left: &ValueExpr,
        right: &ValueExpr,
    ) -> bool {
        let lambda = |e: &ValueExpr| matches!(e.ungrouped().kind, ValueExprKind::Lambda { .. });
        let Some(at) = [left, right].into_iter().find(|e| lambda(e)) else {
            return false;
        };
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
                 another; compare with a value that is a function or the name of one",
            )
            .with_expected("something that can be compared")
            .with_found("lambda"),
        );
        true
    }
}
