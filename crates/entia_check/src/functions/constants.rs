//! Constants (SPEC.md §7.42): `constant Int.zero: Int := 0`, used as
//! `Int.zero`. A constant is checked and run as a function without
//! parameters named `Int.zero`; a use is a call of it. In a function whose
//! type parameter a shape limits, `Item.zero` is the constant the shape asks
//! for, and in each use of the function the constant of the type that
//! stands for `Item`.

use super::{Cx, Scope, Typed, is_constant, ty_text};
use crate::Checker;
use crate::core::Ty;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Decl, Function, Name, TypeRef, ValueExpr, ValueExprKind};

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

    /// What §7.42.5 asks of the constants a shape asks for: each belongs
    /// to the shape's type parameter, once per name.
    pub(crate) fn shape_constants(&mut self, path: &str, decl: &Decl) {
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
            if constant.ty.name.text != constant.owner.text || constant.ty.args.is_some() {
                self.type_ref(path, &constant.ty);
            }
        }
    }

    /// The name of the constant `owner.name` stands for here: `Int.zero`
    /// for `Item.zero` where `Item` stands for `Int`. `None` when `owner`
    /// is a type parameter that a shape limits, in the check of the
    /// function for every type.
    fn constant_name(&self, owner: &Name, name: &Name) -> Option<String> {
        match self.type_parameters.get(&owner.text) {
            Some(ty) => Some(format!("{}.{}", ty_text(ty), name.text)),
            None if self.limits.contains_key(&owner.text) => None,
            None => Some(format!("{}.{}", owner.text, name.text)),
        }
    }

    /// The type of a constant without checking it, as `peek` sees it.
    pub(super) fn peek_constant(&self, cx: &Cx<'_, 'a>, owner: &Name, name: &Name) -> Option<Ty> {
        match self.constant_name(owner, name) {
            Some(full) => cx.signatures.get(full.as_str())?.result.clone(),
            None => {
                let shape = self.shape_limits.get(&owner.text)?;
                let asked = shape.constants.iter().find(|c| c.name.text == name.text)?;
                self.constant_of_stand_in(shape, &asked.ty, &owner.text)
            }
        }
    }

    fn constant_of_stand_in(&self, shape: &Decl, ty: &TypeRef, type_parameter: &str) -> Option<Ty> {
        let stand_in = shape.type_parameters.first().map(|t| t.name.text.as_str());
        match ty.args.is_none() && stand_in == Some(ty.name.text.as_str()) {
            true => Some(Ty::ValueRef(type_parameter.to_string())),
            false => self.resolve(ty),
        }
    }

    /// `Int.zero` (SPEC.md §7.42.3): a call of the constant's function, or
    /// in a function that a shape limits, what the shape asks for.
    pub(super) fn constant_use(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        owner: &Name,
        name: &Name,
        quiet: bool,
    ) -> Typed {
        let Some(full) = self.constant_name(owner, name) else {
            // A type parameter: the shape that limits it says.
            let found = self.shape_limits.get(&owner.text).and_then(|shape| {
                let asked = shape.constants.iter().find(|c| c.name.text == name.text)?;
                Some(self.constant_of_stand_in(shape, &asked.ty, &owner.text))
            });
            return match found {
                Some(Some(ty)) => Typed {
                    ty: Some(ty),
                    expr: None,
                },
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
                    .with_found(full.clone()),
                );
            }
            return Typed::failed();
        }
        let call = ValueExpr {
            kind: ValueExprKind::Call {
                name: Name {
                    text: full,
                    span: Span {
                        start: owner.span.start,
                        end: name.span.end,
                    },
                },
                args: Vec::new(),
                close: name.span,
            },
            span: e.span,
        };
        self.infer(cx, scope, &call, quiet)
    }
}
