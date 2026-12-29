//! Constants (SPEC.md §7.42): `constant Int.zero := 0`, used as
//! `Int.zero`, and `constant howTrue := [1, 2]`, used as `howTrue`. A
//! constant is checked and run as a function without
//! parameters (`constant_function_name`); a use is a call of it. In a function whose
//! type parameter a shape limits, `Item.zero` is the constant the shape asks
//! for, and in each use of the function the constant of the type that
//! stands for `Item`.

use super::shapes::mentions;
use super::{Cx, Scope, Typed, is_constant, ty_text};
use crate::core::Ty;
use crate::{Checker, suggestion};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    Decl, Function, Name, TypeRef, ValueExpr, ValueExprKind, constant_function_name,
    is_constant_name,
};

/// The owner of a constant's name, `Int` of `Int.zero`, with its span.
fn owner_of(function: &Function) -> Name {
    let text = function
        .name
        .text
        .split_once('.')
        .map(|(owner, _)| owner)
        .unwrap_or(&function.name.text)
        .to_string();
    let mut span = function.name.span;
    span.end.line = span.start.line;
    span.end.column = span.start.column + text.chars().count() as u32;
    Name { text, span }
}

impl<'a> Checker<'a> {
    /// What §7.42.1 asks of the type a constant belongs to: a type the file
    /// sees, not a shape and not one that takes types.
    pub(super) fn constant_owner(&mut self, path: &str, function: &Function) {
        debug_assert!(is_constant(function));
        if !function.name.text.starts_with(char::is_uppercase) {
            // One on its own belongs to no type.
            return;
        }
        let owner = owner_of(function);
        let ty = TypeRef {
            name: owner.clone(),
            args: None,
        };
        if self.is_shape(&owner.text) {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    path,
                    owner.span,
                    format!(
                        "`{}` is a shape; a constant belongs to a type, and a shape asks for \
                         constants with `constant Item.name: Type`",
                        owner.text
                    ),
                )
                .with_expected("a type")
                .with_found(format!("the shape `{}`", owner.text)),
            );
            return;
        }
        if matches!(
            owner.text.as_str(),
            "List" | "Option" | "Identity" | "Unidentified"
        ) {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    path,
                    owner.span,
                    format!(
                        "`{}` takes a type; a constant belongs to a type that takes none",
                        owner.text
                    ),
                )
                .with_expected("a type that takes no type")
                .with_found(owner.text.clone()),
            );
            return;
        }
        self.type_ref(path, &ty);
    }

    /// What §7.42.2 asks of the type `ty` of a constant, or of one that a shape
    /// asks for: a value of it holds no aggregate and no entity. A function
    /// may give one, since it makes it anew. `at` is where the type is told.
    pub(super) fn constant_type(&mut self, path: &str, at: Span, ty: &Ty) {
        let Some(own) = self.never_constant(ty) else {
            return;
        };
        let written = ty_text(ty);
        let (code, is) = match &own {
            Ty::EntityRef(name) => (Code::MisplacedEntity, format!("`{name}` is an entity")),
            Ty::ValueRef(name) => {
                let kind = match self.kind_miss(&own, "Aggregate") {
                    None => (Code::MisplacedAggregate, "an aggregate"),
                    Some(_) => (Code::MisplacedEntity, "an entity"),
                };
                (kind.0, format!("`{name}` stands for {}", kind.1))
            }
            Ty::Aggregate(name) => (
                Code::MisplacedAggregate,
                format!("`{name}` is an aggregate"),
            ),
            _ => (
                Code::MisplacedAggregate,
                format!("`{}` is an aggregate", ty_text(&own)),
            ),
        };
        self.report(
            Diagnostic::new(
                code,
                path,
                at,
                format!(
                    "a constant holds a value or a function, and never changes; {is}, which has \
                     an identity and changes: make one where it is used, or keep its values in \
                     the constant"
                ),
            )
            .with_expected("a value or a function")
            .with_found(format!("`{written}`")),
        );
    }

    /// The aggregate or entity that a value of type `ty` may have in it, which
    /// no constant has (SPEC.md §7.42.2).
    fn never_constant(&self, ty: &Ty) -> Option<Ty> {
        self.found_in(ty, false, &|ty| match ty {
            Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Deleted(_) | Ty::EntityRef(_) => true,
            // A type parameter that stands for one.
            Ty::ValueRef(name) => {
                self.limits.contains_key(name) && self.kind_miss(ty, "Entity").is_none()
            }
            _ => false,
        })
    }

    /// The part of the written type `ty` that names what is no constant.
    pub(super) fn constant_type_written(&mut self, path: &str, ty: &TypeRef) {
        let Some(whole) = self.resolve(ty) else {
            return;
        };
        let mut at = ty;
        while let Some(inner) = (at.args.iter().flatten()).find(|inner| {
            let inner = self.resolve(inner);
            inner.is_some_and(|inner| self.never_constant(&inner).is_some())
        }) && at.name.text != "function"
            && at.name.text != "Unidentified"
            && at.name.text != "Deleted"
        {
            at = inner;
        }
        self.constant_type(path, at.name.span, &whole);
    }

    /// What §7.42.5 asks of the constants a shape asks for: each belongs
    /// to the shape's type parameter, once per name. Its type may be written with that
    /// one, which is known here where it is right, `entered`.
    pub(super) fn shape_constants(&mut self, path: &str, decl: &Decl, entered: bool) {
        let stand_in = decl.type_parameters.first().map(|t| t.name.text.as_str());
        let mut seen: Vec<&str> = Vec::new();
        for constant in &decl.constants {
            if stand_in != Some(constant.owner.text.as_str()) {
                let message = match stand_in {
                    Some(s) => format!(
                        "a shape asks for constants of the type that fits it: write \
                         `constant {s}.{}`",
                        constant.name.text
                    ),
                    None => "a shape asks for constants of the type that fits it; give the \
                             shape a type parameter, as in `shape Addable<Item: Type>`"
                        .to_string(),
                };
                self.report(
                    Diagnostic::new(Code::TypeMismatch, path, constant.owner.span, message)
                        .with_expected(
                            stand_in
                                .map(|s| format!("`{s}`"))
                                .unwrap_or_else(|| "a type parameter".to_string()),
                        )
                        .with_found(constant.owner.text.clone()),
                );
                continue;
            }
            if seen.contains(&constant.name.text.as_str()) {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateDeclaration,
                        path,
                        constant.name.span,
                        format!(
                            "the shape asks for the constant `{}` twice",
                            constant.name.text
                        ),
                    )
                    .with_found(constant.name.text.clone()),
                );
                continue;
            }
            seen.push(&constant.name.text);
            if entered || !mentions(&constant.ty, &constant.owner.text) {
                let before = self.out.len();
                self.type_ref(path, &constant.ty);
                if self.out.len() == before {
                    self.constant_type_written(path, &constant.ty);
                }
            }
        }
    }

    /// The name of the constant `owner.name` stands for here: `Int.zero`
    /// for `Item.zero` where `Item` stands for `Int`. `None` when `owner`
    /// is a type parameter that a shape limits, in the check of the
    /// function for every type.
    pub(super) fn constant_name(&self, owner: Option<&Name>, name: &Name) -> Option<String> {
        let Some(owner) = owner else {
            return Some(constant_function_name(None, name));
        };
        match self.type_parameters.get(&owner.text) {
            Some(ty) => Some(format!("{}.{}", ty_text(ty), name.text)),
            None if self.limits.contains_key(&owner.text) => None,
            None => Some(format!("{}.{}", owner.text, name.text)),
        }
    }

    /// The type of a constant without checking it, as `peek` sees it.
    pub(super) fn peek_constant(
        &self,
        cx: &Cx<'_, 'a>,
        owner: Option<&Name>,
        name: &Name,
    ) -> Option<Ty> {
        match self.constant_name(owner, name) {
            Some(full) => cx.signatures.get(full.as_str())?.result.clone(),
            None => {
                let owner = owner?;
                let shape = self.shape_limits.get(&owner.text)?;
                let asked = shape.constants.iter().find(|c| c.name.text == name.text)?;
                self.with_stand_in(shape, &asked.ty, &Ty::ValueRef(owner.text.clone()))
            }
        }
    }

    /// `Int.zero` (SPEC.md §7.42.3): a call of the constant's function, or
    /// in a function that a shape limits, what the shape asks for.
    pub(super) fn constant_use(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        owner: Option<&Name>,
        name: &Name,
        quiet: bool,
    ) -> Typed {
        let full = self.constant_name(owner, name);
        let Some(owner) = owner else {
            // Which names are constants is known, so there is one.
            return self.constant_call(cx, scope, e, full.unwrap_or_default(), quiet);
        };
        let Some(full) = full else {
            // A type parameter: the shape that limits it says.
            let found = self.shape_limits.get(&owner.text).and_then(|shape| {
                let asked = shape.constants.iter().find(|c| c.name.text == name.text)?;
                Some(self.with_stand_in(shape, &asked.ty, &Ty::ValueRef(owner.text.clone())))
            });
            return match found {
                Some(Some(ty)) => {
                    let asked = Typed {
                        ty: Some(ty),
                        expr: None,
                    };
                    self.gives_of_limit(scope, e, &asked);
                    asked
                }
                Some(None) => Typed::failed(),
                None => {
                    let Some(limit) = self.shape_limit_name(&owner.text) else {
                        self.report(
                            Diagnostic::new(
                                Code::UnknownConstant,
                                scope.path,
                                e.span,
                                format!(
                                    "`{}` stands for any type, so it has no constant `{}`; \
                                     limit it with a shape that asks for one",
                                    owner.text, name.text
                                ),
                            )
                            .with_expected("a constant that a shape asks for")
                            .with_found(format!("{}.{}", owner.text, name.text)),
                        );
                        return Typed::failed();
                    };
                    self.report(
                        Diagnostic::new(
                            Code::UnknownConstant,
                            scope.path,
                            e.span,
                            format!(
                                "`{}` is limited to `{limit}`, which asks for no constant `{}`",
                                owner.text, name.text
                            ),
                        )
                        .with_expected(format!("a constant that `{limit}` asks for"))
                        .with_found(format!("{}.{}", owner.text, name.text)),
                    );
                    Typed::failed()
                }
            };
        };
        if !cx.signatures.contains_key(full.as_str()) {
            // One that did not parse has its report (SPEC.md §3.4).
            if cx.broken.contains(format!("{full}.constant").as_str()) {
                return Typed::failed();
            }
            let of_type = format!("{}.", owner.text);
            // `a |> Console.print()`.
            if self.library.is_effect(&owner.text)
                && !self.declared.contains_key(owner.text.as_str())
            {
                self.report(
                    Diagnostic::new(
                        Code::UnknownConstant,
                        scope.path,
                        e.span,
                        format!(
                            "`{}` is an effect, which has no constants; an operation of one is \
                             called `{full}(...)`, not after `|>`",
                            owner.text
                        ),
                    )
                    .with_expected("a constant, as in `Int.zero`")
                    .with_found(full),
                );
                self.mark_used(owner);
                return Typed::failed();
            }
            if self.type_parameters.is_empty() || !quiet {
                // The type must be one the file sees.
                if !self.type_parameters.contains_key(&owner.text) {
                    let before = self.out.len();
                    self.type_ref(
                        scope.path,
                        &TypeRef {
                            name: owner.clone(),
                            args: None,
                        },
                    );
                    if self.out.len() != before {
                        return Typed::failed();
                    }
                }
                self.report(
                    Diagnostic::new(
                        Code::UnknownConstant,
                        scope.path,
                        e.span,
                        format!("`{full}` is not a constant"),
                    )
                    .with_expected("a constant, as in `Int.zero`")
                    .with_found(full.clone())
                    .with_fix(suggestion(
                        &Name {
                            text: full.clone(),
                            span: e.span,
                        },
                        (cx.signatures.keys().copied())
                            .filter(|k| is_constant_name(k) && k.starts_with(&of_type)),
                    )),
                );
            }
            return Typed::failed();
        }
        self.constant_call(cx, scope, e, full, quiet)
    }

    /// The call that a use `e` of a constant is.
    fn constant_call(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        function: String,
        quiet: bool,
    ) -> Typed {
        let call = ValueExpr {
            kind: ValueExprKind::Call {
                name: Name {
                    text: function,
                    span: e.span,
                },
                args: Vec::new(),
                close: e.span,
            },
            span: e.span,
        };
        self.infer(cx, scope, &call, quiet)
    }
}

impl<'a> Checker<'a> {
    /// `constantsOf()` (SPEC.md §7.42.9): where a `List<Language>` is
    /// expected, the list of every constant of `Language` that is a
    /// `Language`, by name: `[Language.english, Language.swedish]`, checked
    /// as if it were written so. `expected` is `None` where nothing says
    /// the type.
    /// Whether a call is of the standard library's `constantsOf`.
    pub(super) fn is_constants_of(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &Name,
        args: &[ValueExpr],
    ) -> bool {
        name.text == crate::standard::CONSTANTS_OF
            && self.library.constants_of()
            && !self.own(cx, scope, &name.text, args, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn constants_of(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        name: &Name,
        args: &[ValueExpr],
        close: Span,
        expected: Option<&Ty>,
        quiet: bool,
    ) -> Typed {
        self.chose_provided(scope.path, name);
        if !args.is_empty() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    scope.path,
                    close,
                    format!("`{}` takes 0 argument(s), found {}", name.text, args.len()),
                )
                .with_expected("0")
                .with_found(args.len().to_string()),
            );
            for arg in args {
                self.infer(cx, scope, arg, true);
            }
            return Typed::failed();
        }
        let element = match expected {
            Some(Ty::List(element)) => (**element).clone(),
            Some(other) => {
                let found = format!("a `List` of constants from `{}()`", name.text);
                self.type_mismatch(scope, e, &format!("`{}`", ty_text(other)), &found);
                return Typed::failed();
            }
            None => {
                if !quiet {
                    self.report(
                        Diagnostic::new(
                            Code::TypeNotKnown,
                            scope.path,
                            name.span,
                            format!(
                                "nothing here says the constants of which type `{}` gives; \
                                 write the type where the list goes: `let languages: \
                                 List<Language> := {}()`",
                                name.text, name.text
                            ),
                        )
                        .with_found(format!("{}()", name.text)),
                    );
                }
                return Typed::failed();
            }
        };
        let owner = ty_text(&element);
        let stand_in = match &element {
            Ty::ValueRef(n) => {
                self.limits.contains_key(n.as_str())
                    || self.type_parameters.contains_key(n.as_str())
            }
            _ => false,
        };
        if stand_in {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    scope.path,
                    name.span,
                    format!(
                        "`{owner}` stands for a type that each use gives, so its constants are \
                         not known here; call `{}()` where the type is named",
                        name.text
                    ),
                )
                .with_found("constants of a type parameter"),
            );
            return Typed::failed();
        }
        if owner.contains(['<', '(', ' ']) {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!(
                        "`{owner}` has no constants: a constant belongs to a type that takes no \
                         type (§7.42.1)"
                    ),
                )
                .with_expected("a `List` of a type that has constants")
                .with_found(format!("List<{owner}>")),
            );
            return Typed::failed();
        }
        if self.never_constant(&element).is_some() {
            self.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    scope.path,
                    e.span,
                    format!(
                        "no constant is of the type `{owner}`: a constant holds a value or a \
                         function (§7.42.2)"
                    ),
                )
                .with_expected("a `List` of a type that has constants")
                .with_found(format!("List<{owner}>")),
            );
            return Typed::failed();
        }
        // Every constant of the type whose own type is the type, wherever in
        // the program it is declared: no import is needed for them.
        let mut names: Vec<&str> = cx
            .signatures
            .iter()
            .filter(|(key, signature)| {
                key.split_once('.').is_some_and(|(of, constant)| {
                    of == owner && !constant.contains('.') && !constant.is_empty()
                }) && signature.params.is_empty()
                    && signature.type_parameters.is_empty()
                    && signature.result.as_ref() == Some(&element)
            })
            .map(|(key, _)| *key)
            .collect();
        names.sort_unstable();
        // The cases of an enumeration, in the order written, and only
        // they (SPEC.md §7.53.4).
        let ordered: Vec<String>;
        if let Some(cases) = self.enumeration_cases(&owner) {
            ordered = cases
                .iter()
                .map(|c| format!("{owner}.{}", c.name.text))
                .filter(|full| names.contains(&full.as_str()))
                .collect();
            names = ordered.iter().map(String::as_str).collect();
        }
        let items = names
            .into_iter()
            .map(|full| {
                let (of, constant) = full.split_once('.').expect("a constant's name has a dot");
                ValueExpr {
                    kind: ValueExprKind::Constant {
                        owner: Some(Name {
                            text: of.to_string(),
                            span: name.span,
                        }),
                        name: Name {
                            text: constant.to_string(),
                            span: name.span,
                        },
                    },
                    span: e.span,
                }
            })
            .collect();
        let list = ValueExpr {
            kind: ValueExprKind::List(items),
            span: e.span,
        };
        let expected = Ty::List(Box::new(element));
        self.check(cx, scope, &list, &expected)
    }
}
