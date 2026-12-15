//! Values with type parameters in the checker (SPEC.md §7.49): their
//! declaration, checked for every type, and a written use
//! `Counted<String>`, which names the value made for those types.

use crate::core::Ty;
use crate::generics::{self, Request};
use crate::{Checker, Declared};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Decl, DeclKind, Name, TypeRef};

impl<'a> Checker<'a> {
    /// The value with type parameters `name`, when it is one.
    pub(crate) fn generic_value(&self, name: &str) -> Option<&'a Decl> {
        self.declared
            .get(name)
            .filter(|d| d.kind == DeclKind::Value && !d.decl.type_parameters.is_empty())
            .map(|d| d.decl)
    }

    /// `Counted<String>`: the value made from `generic` for the types `t`
    /// gives. When it is not made yet, the checker asks for it
    /// (SPEC.md §7.49.6) and the type does not resolve meanwhile.
    pub(crate) fn instance_type(&self, t: &TypeRef, generic: &Decl) -> Option<Ty> {
        let args = t.args.as_deref()?;
        if args.len() != generic.type_parameters.len() {
            return None;
        }
        let mut written = Vec::with_capacity(args.len());
        let mut stand_in = false;
        for arg in args {
            let ty = self.resolve(arg)?;
            stand_in |= self.mentions_type_parameter(&ty);
            written.push(self.written_type(&ty, arg.name.span)?);
        }
        self.made_value(&t.name.text, written, stand_in)
    }

    /// The value made from `generic` for the types `written`, asked for
    /// when it is not made yet.
    fn made_value(&self, generic: &str, written: Vec<TypeRef>, stand_in: bool) -> Option<Ty> {
        let name = generics::instance_name(generic, &written);
        if self
            .declared
            .get(name.as_str())
            .is_some_and(|d| d.kind == DeclKind::Value)
        {
            return Some(Ty::ValueRef(name));
        }
        self.requests
            .borrow_mut()
            .entry(name)
            .or_insert_with(|| Request {
                generic: generic.to_string(),
                args: written,
                stand_in,
            });
        None
    }

    /// The value made from `generic` for these types (SPEC.md §7.49.4).
    pub(crate) fn instance_of_types(&self, generic: &str, types: &[Ty], span: Span) -> Option<Ty> {
        let mut written = Vec::with_capacity(types.len());
        let mut stand_in = false;
        for ty in types {
            stand_in |= self.mentions_type_parameter(ty);
            written.push(self.written_type(ty, span)?);
        }
        self.made_value(generic, written, stand_in)
    }

    /// Whether `ty` has a type parameter of the function or value being
    /// checked for every type in it.
    fn mentions_type_parameter(&self, ty: &Ty) -> bool {
        match ty {
            Ty::ValueRef(name) => {
                self.limits.contains_key(name) || self.stand_in_names.contains(name)
            }
            Ty::List(inner) | Ty::Option(inner) => self.mentions_type_parameter(inner),
            _ => false,
        }
    }

    /// `ty` written as a type, at `span`; `None` for a type that cannot be
    /// written (an aggregate itself, a function).
    pub(crate) fn written_type(&self, ty: &Ty, span: Span) -> Option<TypeRef> {
        let named = |text: &str| TypeRef {
            name: Name {
                text: text.to_string(),
                span,
            },
            args: None,
        };
        let applied = |text: &str, inner: &Ty| {
            Some(TypeRef {
                name: Name {
                    text: text.to_string(),
                    span,
                },
                args: Some(vec![self.written_type(inner, span)?]),
            })
        };
        Some(match ty {
            Ty::Bool => named("Bool"),
            Ty::Int => named("Int"),
            Ty::Decimal => named("Decimal"),
            Ty::String => named("String"),
            Ty::Date => named("Date"),
            Ty::Instant => named("Instant"),
            Ty::List(inner) => applied("List", inner)?,
            Ty::Option(inner) => applied("Option", inner)?,
            Ty::ValueRef(name) | Ty::EntityRef(name) | Ty::Choice(name) => named(name),
            Ty::Refined { name, .. } => named(name),
            // A reference to an aggregate is written with its name
            // (SPEC.md §7.33.2).
            Ty::Identity { entity, .. } if self.is_aggregate(entity) => named(entity),
            Ty::Identity { entity, .. } => TypeRef {
                name: Name {
                    text: "Identity".to_string(),
                    span,
                },
                args: Some(vec![named(entity)]),
            },
            Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Function { .. } => return None,
        })
    }

    /// What §7.49.1 asks of the type parameters of a value: `true` when
    /// it can be checked for every type. Reported when `report`.
    pub(crate) fn value_type_parameters(
        &mut self,
        path: &'a str,
        decl: &'a Decl,
        report: bool,
    ) -> bool {
        let mut problems: Vec<(Code, Span, String, String)> = Vec::new();
        let first = &decl.type_parameters[0];
        if decl.refines.is_some() || !decl.cases.is_empty() || !decl.sides.is_empty() {
            if report {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        first.name.span,
                        "only a value with fields can have type parameters so far, not a \
                         refinement, a choice or a combination",
                    )
                    .with_found("type parameters on a refinement, a choice or a combination"),
                );
            }
            return false;
        }
        // A type parameter without its limit is `E0100` (§7.22.1).
        if decl.type_parameters.iter().any(|t| t.limit.text.is_empty()) {
            return false;
        }
        // `Grow<List<Item>>` in `Grow<Item>` would make ever bigger types
        // of itself (SPEC.md §7.49.7).
        let own = decl.name.as_ref().map_or("", |n| n.text.as_str());
        for field in &decl.fields {
            if let Some(other) = generics::other_types_of(&field.ty, own, &decl.type_parameters) {
                problems.push((
                    Code::NotYetSupported,
                    other,
                    format!(
                        "`{own}` holds itself here with other types than its own type \
                         parameters, which would make ever bigger types of it"
                    ),
                    "value that holds itself with other types".to_string(),
                ));
            }
        }
        let mut seen: Vec<&str> = Vec::new();
        for type_parameter in &decl.type_parameters {
            let name = type_parameter.name.text.as_str();
            if seen.contains(&name) {
                problems.push((
                    Code::DuplicateDeclaration,
                    type_parameter.name.span,
                    format!("the type parameter `{name}` is declared twice"),
                    name.to_string(),
                ));
            } else if (self.declared.contains_key(name) && !path.starts_with(".entia/libraries/"))
                || self.library.is_type(name)
                || matches!(name, "Type" | "Value" | "Entity" | "Aggregate")
            {
                problems.push((
                    Code::DuplicateDeclaration,
                    type_parameter.name.span,
                    format!(
                        "`{name}` is already the name of a type; a type parameter needs a name \
                         of its own"
                    ),
                    name.to_string(),
                ));
            }
            seen.push(name);
            let limit = type_parameter.limit.text.as_str();
            match limit {
                "Type" | "Value" => {}
                "Entity" | "Aggregate" => problems.push((
                    Code::NotYetSupported,
                    type_parameter.limit.span,
                    format!(
                        "a value holds only values, so `{name}` cannot be limited to `{limit}`; \
                         write `Type` or `Value`"
                    ),
                    "type parameter limited to an entity".to_string(),
                )),
                shape if self.shape_decl(shape).is_some() => problems.push((
                    Code::NotYetSupported,
                    type_parameter.limit.span,
                    format!(
                        "a type parameter of a value is limited to `Type` or `Value` so far, \
                         not to the shape `{shape}`"
                    ),
                    "type parameter of a value limited by a shape".to_string(),
                )),
                other => problems.push((
                    Code::UnknownLimit,
                    type_parameter.limit.span,
                    format!(
                        "`{other}` is not a limit of a type parameter; write `Type` (any type) \
                         or `Value`"
                    ),
                    name.to_string(),
                )),
            }
            if !decl
                .fields
                .iter()
                .any(|f| super::shapes::mentions(&f.ty, name))
            {
                problems.push((
                    Code::TypeParameterNotInParameters,
                    type_parameter.name.span,
                    format!(
                        "no field has `{name}` in its type, so a value of it cannot tell what \
                         `{name}` stands for"
                    ),
                    name.to_string(),
                ));
            }
        }
        let ok = problems.is_empty();
        if report {
            for (code, span, message, found) in problems {
                self.report(Diagnostic::new(code, path, span, message).with_found(found));
            }
        }
        ok
    }

    /// The type parameters of a value, declared as shapes without fields
    /// while it is checked for every type (SPEC.md §7.49.2), as those of a
    /// function are (§7.22.3).
    pub(crate) fn enter_value_type_parameters(&mut self, path: &'a str, decl: &'a Decl) {
        for type_parameter in &decl.type_parameters {
            let hidden = self.declared.insert(
                &type_parameter.name.text,
                Declared {
                    kind: DeclKind::Shape,
                    path,
                    decl: &type_parameter.unknown,
                },
            );
            if let Some(hidden) = hidden {
                self.hidden.push((&type_parameter.name.text, hidden));
            }
            self.limits.insert(
                type_parameter.name.text.clone(),
                type_parameter.limit.text == "Value",
            );
        }
    }

    pub(crate) fn leave_value_type_parameters(&mut self, decl: &'a Decl) {
        for type_parameter in &decl.type_parameters {
            self.declared.remove(type_parameter.name.text.as_str());
            self.limits.remove(&type_parameter.name.text);
        }
        for (name, hidden) in std::mem::take(&mut self.hidden) {
            self.declared.insert(name, hidden);
        }
    }

    /// Whether the type `found` can stand for a type parameter with this
    /// limit (SPEC.md §7.49.3): any type for `Type`; for `Value` one that
    /// is compared with `=`.
    pub(crate) fn fits_limit(&self, found: &Ty, limit: &str) -> bool {
        limit != "Value" || self.not_compared(found).is_none()
    }
}

/// What the field values of `Counted { ... }` say each type parameter
/// stands for (SPEC.md §7.49.4).
pub(super) enum Bound {
    Types(Vec<Ty>),
    /// Nothing says what this type parameter stands for.
    Unknown(String),
    /// Two field values give this type parameter two types: the later
    /// value, what it stands for already, and what that value gives.
    Twice(Span, String, Ty, Ty),
}

impl<'a> Checker<'a> {
    /// What the type parameters of `generic` stand for when a value of
    /// type `found` is given for a field of the written type `t`: a type
    /// parameter, inside `List` or `Option`, or inside another value with
    /// type parameters (`inner: Box<Item>` given a `Box<Int>`). A second
    /// type for a type parameter is the error: its name, the first type
    /// and the second.
    fn bind_written(
        &self,
        t: &TypeRef,
        found: &Ty,
        generic: &Decl,
        params: &[(String, bool)],
        bound: &mut std::collections::HashMap<String, Ty>,
    ) -> Result<(), (String, Ty, Ty)> {
        if t.args.is_none()
            && generic
                .type_parameters
                .iter()
                .any(|p| p.name.text == t.name.text)
        {
            let pattern = Ty::ValueRef(t.name.text.clone());
            return self
                .bind(&pattern, found, params, bound)
                .map_err(|(name, first)| (name, first, found.clone()));
        }
        match (t.name.text.as_str(), t.args.as_deref(), found) {
            ("List", Some([inner]), Ty::List(found))
            | ("Option", Some([inner]), Ty::Option(found)) => {
                self.bind_written(inner, found, generic, params, bound)
            }
            (name, Some(args), Ty::ValueRef(made)) => match self.made_parts(made) {
                Some((other, founds)) if other == name && founds.len() == args.len() => {
                    for (arg, found) in args.iter().zip(&founds) {
                        self.bind_written(arg, found, generic, params, bound)?;
                    }
                    Ok(())
                }
                _ => Ok(()),
            },
            _ => Ok(()),
        }
    }

    /// What the field values of a `Counted { ... }` without types say
    /// each type parameter of `generic` stands for (SPEC.md §7.49.4): a
    /// value whose type is known without help first, then a number, a
    /// text or a list read as on its own, as for a use of a generic
    /// function (§7.22.4).
    pub(super) fn bound_types(
        &self,
        cx: &super::Cx<'_, 'a>,
        scope: &super::Scope<'_>,
        generic: &'a Decl,
        fields: &[(Name, entia_syntax::ast::ValueExpr)],
    ) -> Bound {
        let params: Vec<(String, bool)> = generic
            .type_parameters
            .iter()
            .map(|p| (p.name.text.clone(), p.limit.text == "Value"))
            .collect();
        let mut bound = std::collections::HashMap::new();
        for literal in [false, true] {
            for (field, value) in fields {
                let Some(declared) = generic.fields.iter().find(|f| f.name.text == field.text)
                else {
                    continue;
                };
                let found = match literal {
                    false => self.peek(cx, scope, value),
                    true => match self.peek(cx, scope, value) {
                        None => self.guess(cx, scope, value),
                        Some(_) => None,
                    },
                };
                let Some(found) = found else {
                    continue;
                };
                if let Err((name, first, given)) =
                    self.bind_written(&declared.ty, &found, generic, &params, &mut bound)
                {
                    return Bound::Twice(value.span, name, first, given);
                }
            }
        }
        let mut types = Vec::with_capacity(params.len());
        for (name, _) in &params {
            match bound.get(name) {
                Some(ty) => types.push(ty.clone()),
                None => return Bound::Unknown(name.clone()),
            }
        }
        Bound::Types(types)
    }

    /// The type of `Counted { ... }` or `Counted<String> { ... }` as far
    /// as it is known without reporting anything.
    pub(super) fn peek_generic_record(
        &self,
        cx: &super::Cx<'_, 'a>,
        scope: &super::Scope<'_>,
        name: &Name,
        args: Option<&[TypeRef]>,
        fields: &[(Name, entia_syntax::ast::ValueExpr)],
        generic: &'a Decl,
    ) -> Option<Ty> {
        match args {
            Some(args) => self.resolve(&TypeRef {
                name: name.clone(),
                args: Some(args.to_vec()),
            }),
            None => match self.bound_types(cx, scope, generic, fields) {
                Bound::Types(types) => self.instance_of_types(&name.text, &types, name.span),
                _ => None,
            },
        }
    }

    /// `Counted { key := "a"  count := 1 }` or `Counted<String> { ... }`:
    /// a value of the value made for the types its fields, or the types
    /// written, say (SPEC.md §7.49.4). `hint` is the value the place asks
    /// for, when it is one made from `generic`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn generic_record(
        &mut self,
        cx: &super::Cx<'_, 'a>,
        scope: &super::Scope<'_>,
        name: &Name,
        args: Option<&[TypeRef]>,
        fields: &[(Name, entia_syntax::ast::ValueExpr)],
        generic: &'a Decl,
        hint: Option<&str>,
    ) -> super::Typed {
        let failed = |checker: &mut Self| {
            for (_, value) in fields {
                checker.infer(cx, scope, value, true);
            }
            super::Typed::failed()
        };
        let generic_name = name.text.as_str();
        let types: Vec<Ty> = match (args, hint) {
            (Some(args), _) => {
                if args.len() != generic.type_parameters.len() {
                    self.report(
                        Diagnostic::new(
                            Code::WrongTypeArity,
                            scope.path,
                            name.span,
                            format!(
                                "`{generic_name}` takes exactly {} type argument{}",
                                generic.type_parameters.len(),
                                if generic.type_parameters.len() == 1 {
                                    ""
                                } else {
                                    "s"
                                }
                            ),
                        )
                        .with_expected(generic.type_parameters.len().to_string())
                        .with_found(args.len().to_string()),
                    );
                    return failed(self);
                }
                let before = self.out.len();
                for arg in args {
                    self.type_ref(scope.path, arg);
                }
                if self.out.len() != before {
                    return failed(self);
                }
                match args
                    .iter()
                    .map(|a| self.resolve(a))
                    .collect::<Option<Vec<_>>>()
                {
                    Some(types) => types,
                    None => return failed(self),
                }
            }
            (None, Some(hint)) => {
                let declared = self.declared.get(hint).map(|d| d.decl);
                return match declared {
                    Some(decl) => self.plain_record(cx, scope, name.span, hint, decl, fields),
                    None => failed(self),
                };
            }
            (None, None) => match self.bound_types(cx, scope, generic, fields) {
                Bound::Types(types) => types,
                Bound::Unknown(parameter) => {
                    // A field that would say it is missing: that is
                    // reported instead (SPEC.md §7.49.4).
                    let missing: Vec<&str> = generic
                        .fields
                        .iter()
                        .filter(|f| super::shapes::mentions(&f.ty, &parameter))
                        .filter(|f| !fields.iter().any(|(n, _)| n.text == f.name.text))
                        .map(|f| f.name.text.as_str())
                        .collect();
                    if !missing.is_empty() {
                        self.report(
                            Diagnostic::new(
                                Code::MissingField,
                                scope.path,
                                name.span,
                                format!(
                                    "`{generic_name} {{ }}` must give every field; missing: {}",
                                    missing.join(", ")
                                ),
                            )
                            .with_expected(missing.join(", ")),
                        );
                        return failed(self);
                    }
                    self.report(
                        Diagnostic::new(
                            Code::TypeNotKnown,
                            scope.path,
                            name.span,
                            format!(
                                "nothing here says what `{parameter}` of `{generic_name}` stands \
                                 for; write the types, as in `{generic_name}<String> {{ ... }}`"
                            ),
                        )
                        .with_found(generic_name.to_string()),
                    );
                    return failed(self);
                }
                Bound::Twice(span, parameter, first, found) => {
                    let first = super::ty_text(&first);
                    let found = super::ty_text(&found);
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            span,
                            format!(
                                "`{parameter}` of `{generic_name}` stands for `{first}` here, \
                                 and this is `{found}`"
                            ),
                        )
                        .with_expected(first)
                        .with_found(found),
                    );
                    return failed(self);
                }
            },
        };
        for (ty, type_parameter) in types.iter().zip(&generic.type_parameters) {
            if !self.fits_limit(ty, &type_parameter.limit.text) {
                let found = super::ty_text(ty);
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        scope.path,
                        name.span,
                        format!(
                            "`{}` stands for a `Value` in `{generic_name}`, and `{found}` is not \
                             compared with `=`",
                            type_parameter.name.text
                        ),
                    )
                    .with_expected("Value")
                    .with_found(found),
                );
                return failed(self);
            }
        }
        if types
            .iter()
            .any(|t| self.written_type(t, name.span).is_none())
        {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    scope.path,
                    name.span,
                    format!("`{generic_name}` holds only values, not an aggregate or a function"),
                )
                .with_found("value with type parameters of an aggregate or a function"),
            );
            return failed(self);
        }
        // Not made yet: the checker has asked for it (SPEC.md §7.49.6).
        let Some(Ty::ValueRef(instance)) = self.instance_of_types(generic_name, &types, name.span)
        else {
            return failed(self);
        };
        let decl = self.declared[instance.as_str()].decl;
        self.plain_record(cx, scope, name.span, &instance, decl, fields)
    }
}

impl<'a> Checker<'a> {
    /// The value with type parameters a made value was made from, and the
    /// types it was made for, a type parameter as the value type of its
    /// name (SPEC.md §7.49.5); `None` for any other name.
    pub(super) fn made_parts(&self, name: &str) -> Option<(String, Vec<Ty>)> {
        let decl = self.declared.get(name)?.decl;
        let generic = decl.instance_of.clone()?;
        let args = decl
            .instance_args
            .iter()
            .map(|a| self.pattern_ty(a))
            .collect::<Option<Vec<_>>>()?;
        Some((generic, args))
    }

    /// A written type as a pattern: a name that is not a type is a type
    /// parameter.
    fn pattern_ty(&self, t: &TypeRef) -> Option<Ty> {
        if let Some(ty) = self.resolve(t) {
            return Some(ty);
        }
        match (t.name.text.as_str(), t.args.as_deref()) {
            (name, None) if !self.declared.contains_key(name) && !self.library.is_type(name) => {
                Some(Ty::ValueRef(name.to_string()))
            }
            ("List", Some([inner])) => Some(Ty::List(Box::new(self.pattern_ty(inner)?))),
            ("Option", Some([inner])) => Some(Ty::Option(Box::new(self.pattern_ty(inner)?))),
            (generic, Some(args)) if self.generic_value(generic).is_some() => {
                let types = args
                    .iter()
                    .map(|a| self.pattern_ty(a))
                    .collect::<Option<Vec<_>>>()?;
                Some(Ty::ValueRef(self.made_name(generic, &types)?))
            }
            _ => None,
        }
    }

    /// The name of the value made from `generic` for these types, which
    /// is asked for when it is not made yet (SPEC.md §7.49.6).
    pub(super) fn made_name(&self, generic: &str, types: &[Ty]) -> Option<String> {
        let span = self.generic_value(generic)?.name.as_ref()?.span;
        let mut written = Vec::with_capacity(types.len());
        for ty in types {
            written.push(self.written_type(ty, span)?);
        }
        let name = generics::instance_name(generic, &written);
        let _ = self.instance_of_types(generic, types, span);
        Some(name)
    }
}
