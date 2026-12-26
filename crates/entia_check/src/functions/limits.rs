//! The limits of type parameters (SPEC.md §7.22.1): which limits a
//! declaration may give one, and the one check of what a type parameter
//! stands for, wherever one is filled in (§7.22.4): by a call of a function,
//! a use of an operator, the choice between functions of one name, a value
//! with type parameters, a shape, and the types of the standard library.

use super::{Cx, Signature, ty_text};
use crate::Checker;
use crate::core::Ty;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Decl, Function, TypeParameter, TypeRef};
use std::collections::{HashMap, HashSet};

/// A type parameter's name and its limit, as they are written.
pub(crate) type Limited = (String, String);

/// What a type parameter belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Owner {
    /// A function or an operator.
    Function,
    Shape,
    Value,
}

pub(crate) fn limits_of(type_parameters: &[TypeParameter]) -> Vec<Limited> {
    (type_parameters.iter())
        .map(|p| (p.name.text.clone(), p.limit.text.clone()))
        .collect()
}

/// Whether everything within the kind `limit` is within the kind `of`.
fn implies(limit: &str, of: &str) -> bool {
    limit == of || of == "Type" || limit == "Aggregate" && of == "Entity"
}

/// Whether `ty` is the type parameter `name`, or a list or an option of it.
fn stands_whole(ty: &TypeRef, name: &str) -> bool {
    ty.name.text == name
        || matches!(ty.name.text.as_str(), "List" | "Option")
            && (ty.args.iter().flatten()).any(|arg| stands_whole(arg, name))
}

/// What makes a type one whose expressions are not compared.
enum NoValue<'t> {
    /// A type parameter that also stands for other types than values.
    Parameter(&'t str),
    Shape,
    Aggregate,
    Entity,
}

impl<'a> Checker<'a> {
    /// Why a type parameter of `owner` cannot have the limit that is written:
    /// the code, the message and what was found (SPEC.md §7.22.1, §7.24.1,
    /// §7.49.1).
    pub(crate) fn limit_problem(
        &self,
        type_parameter: &TypeParameter,
        owner: Owner,
    ) -> Option<(Code, Span, String, String)> {
        let name = &type_parameter.name.text;
        let limit = type_parameter.limit.text.as_str();
        let (code, message, found) = match limit {
            "Type" | "Value" => return None,
            "Entity" | "Aggregate" if owner != Owner::Value => return None,
            "Entity" | "Aggregate" => (
                Code::NotYetSupported,
                format!(
                    "a value holds only values, so `{name}` cannot be limited to `{limit}`; \
                     write `Type` or `Value`"
                ),
                "type parameter limited to an entity".to_string(),
            ),
            shape if self.shape_decl(shape).is_some() => match owner {
                Owner::Function => return None,
                Owner::Shape => (
                    Code::NotYetSupported,
                    "the type parameter of a shape cannot be limited to a shape yet; write \
                     `Type`, `Value`, `Entity` or `Aggregate`"
                        .to_string(),
                    "shape limited by a shape".to_string(),
                ),
                Owner::Value => (
                    Code::NotYetSupported,
                    format!(
                        "a type parameter of a value is limited to `Type` or `Value` so far, \
                         not to the shape `{shape}`"
                    ),
                    "type parameter of a value limited by a shape".to_string(),
                ),
            },
            other => {
                let may = match owner {
                    Owner::Function => {
                        "`Type` (any type), `Value`, `Entity`, `Aggregate` or a shape"
                    }
                    Owner::Shape => "`Type` (any type), `Value`, `Entity` or `Aggregate`",
                    Owner::Value => "`Type` (any type) or `Value`",
                };
                (
                    Code::UnknownLimit,
                    format!("`{other}` is not a limit of a type parameter; write {may}"),
                    other.to_string(),
                )
            }
        };
        Some((code, type_parameter.limit.span, message, found))
    }

    /// The kind that everything within `limit` is of: a kind itself; for a
    /// shape the limit of its own type parameter. A shape without one asks for
    /// fields only, which only values have (SPEC.md §7.24.3).
    pub(super) fn kind_of_limit<'s>(&self, limit: &'s str) -> &'s str
    where
        'a: 's,
    {
        match self.shape_decl(limit) {
            None => limit,
            Some(shape) => kind_of_shape(shape),
        }
    }

    /// Whether every type within the limit `own` is within `limit`.
    pub(super) fn limit_within(&self, own: &str, limit: &str) -> bool {
        own == limit || self.shape_decl(limit).is_none() && implies(self.kind_of_limit(own), limit)
    }

    /// The kind of what the type parameter `name`, whose function, shape or
    /// value is being checked for every type, stands for.
    pub(crate) fn kind_of_parameter(&self, name: &str) -> Option<&str> {
        (self.limits.get(name)).map(|limit| self.kind_of_limit(limit))
    }

    /// Why `ty` is not of the kind `kind`: `Type`, `Value`, `Entity` or
    /// `Aggregate`.
    pub(crate) fn kind_miss(&self, ty: &Ty, kind: &str) -> Option<String> {
        if let Some(shape) = self.shape_in(ty) {
            return Some(format!(
                "`{shape}` is a shape; a type parameter does not stand for a shape"
            ));
        }
        match (kind, ty) {
            // The `String` that stands for every entity (SPEC.md §7.22.6).
            ("Entity" | "Aggregate", Ty::String) if self.for_every => None,
            ("Value", _) => self.no_value(ty).map(|no| match no {
                NoValue::Parameter(name) => {
                    format!(
                        "`{name}` is limited to `{}`; {}",
                        self.limits[name],
                        self.as_value(name)
                    )
                }
                NoValue::Shape => unreachable!("no shape is in it"),
                NoValue::Aggregate => "an aggregate is no value".to_string(),
                NoValue::Entity => "an entity is no value".to_string(),
            }),
            ("Entity" | "Aggregate", Ty::Aggregate(_)) | ("Entity", Ty::EntityRef(_)) => None,
            ("Entity" | "Aggregate", Ty::ValueRef(name)) if self.limits.contains_key(name) => {
                let own = self.kind_of_parameter(name)?;
                (!implies(own, kind)).then(|| {
                    format!(
                        "`{name}` is limited to `{}`; give it the limit `{kind}`",
                        self.limits[name]
                    )
                })
            }
            ("Aggregate", Ty::EntityRef(_)) => {
                Some("it is an entity inside an aggregate".to_string())
            }
            ("Entity" | "Aggregate", Ty::Unidentified(_)) => {
                Some("it has no identity yet".to_string())
            }
            ("Entity", _) => Some("it is no entity and no aggregate".to_string()),
            ("Aggregate", _) => Some("it is no aggregate".to_string()),
            _ => None,
        }
    }

    /// What in `ty` is no value: only values are compared with `=`
    /// (SPEC.md §7.17.5).
    fn no_value<'t>(&self, ty: &'t Ty) -> Option<NoValue<'t>> {
        match ty {
            // One that the header puts in a value stands for values only. A
            // shape does not say whether they are compared; `Type` says that
            // they are not.
            Ty::ValueRef(name)
                if self.held_in_values.contains(name) && self.shape_limits.contains_key(name) =>
            {
                None
            }
            Ty::ValueRef(name) => match self.kind_of_parameter(name) {
                Some(kind) => (!implies(kind, "Value")).then_some(NoValue::Parameter(name)),
                None => self.is_shape(name).then_some(NoValue::Shape),
            },
            Ty::List(inner) | Ty::Option(inner) => self.no_value(inner),
            Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Deleted(_) => Some(NoValue::Aggregate),
            Ty::EntityRef(_) => Some(NoValue::Entity),
            // A value that keeps a function is compared too: two kept
            // functions are equal when they are the same written function
            // (SPEC.md §7.50.8).
            _ => None,
        }
    }

    /// How the type parameter `name` is made one that stands for values only.
    fn as_value(&self, name: &str) -> String {
        match self.shape_decl(&self.limits[name]) {
            None => "give it the limit `Value`".to_string(),
            Some(_) => "a shape whose own type parameter is limited to `Value` is for values only"
                .to_string(),
        }
    }

    /// Why expressions of the type `ty` are not compared with `=`
    /// (SPEC.md §7.17.5); `None` when they are.
    pub(super) fn not_compared(&self, ty: &Ty) -> Option<String> {
        Some(match self.no_value(ty)? {
            NoValue::Parameter(name) if self.limits[name] == "Type" => {
                format!("`{name}` stands for any type; give it the limit `Value` to compare it")
            }
            NoValue::Parameter(name) => format!(
                "`{name}` is limited to `{}`, and only values are compared; {}",
                self.limits[name],
                self.as_value(name)
            ),
            NoValue::Shape => "a shape is not compared, compare its fields".to_string(),
            // Compare their ids or fields (SPEC.md §7.28.2).
            NoValue::Aggregate => "an aggregate is not compared, compare its fields".to_string(),
            // Like an aggregate (SPEC.md §7.54): an entity is not a value.
            NoValue::Entity => {
                "an entity is not compared, compare its identity or fields".to_string()
            }
        })
    }

    /// The type parameter whose identity `ty` is, in the check for every type:
    /// what such an identity holds is not known (SPEC.md §7.22.3).
    pub(super) fn identity_of_parameter<'t>(&self, ty: &'t Ty) -> Option<&'t str> {
        match ty {
            Ty::Identity { entity, .. } if self.limits.contains_key(entity) => Some(entity),
            _ => None,
        }
    }

    /// `E0226` where a body reads or makes what an `Identity<Item>` holds.
    pub(super) fn identity_not_known(&mut self, path: &str, at: Span, name: &str) {
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                path,
                at,
                format!(
                    "`{name}` stands for any `{}`, so what an `Identity<{name}>` holds is not \
                     known here; it can only be given on and compared",
                    self.limits[name]
                ),
            )
            .with_found(format!("the value of an `Identity<{name}>`")),
        );
    }

    /// A shape in `ty` that is no type parameter.
    fn shape_in<'t>(&self, ty: &'t Ty) -> Option<&'t str> {
        match ty {
            Ty::ValueRef(name) if self.is_shape(name) && !self.limits.contains_key(name) => {
                Some(name)
            }
            Ty::List(inner) | Ty::Option(inner) => self.shape_in(inner),
            _ => None,
        }
    }

    /// Why `ty` is not within `limit`, a kind or a shape: empty when it is.
    pub(super) fn limit_misses(
        &self,
        cx: &Cx<'_, 'a>,
        ty: &Ty,
        limit: &str,
        depth: usize,
    ) -> Vec<String> {
        match self.shape_decl(limit) {
            Some(shape) => self.misfit(cx, ty, shape, depth),
            None => self.kind_miss(ty, limit).into_iter().collect(),
        }
    }

    /// Why the type parameter `name` of a function does not stand for `ty`: it
    /// is not within the limit, or no value where the header puts the type
    /// parameter in one (SPEC.md §7.22.4). Empty when it does.
    pub(super) fn stands_for_misses(
        &self,
        cx: &Cx<'_, 'a>,
        signature: &Signature,
        name: &str,
        limit: &str,
        ty: &Ty,
        depth: usize,
    ) -> Vec<String> {
        let mut why = self.limit_misses(cx, ty, limit, depth);
        if why.is_empty() && signature.held_in_values.contains(name) {
            why.extend(self.not_held(ty));
        }
        why
    }

    /// Why a value does not hold a `ty` (SPEC.md §7.49.3): it has something in
    /// it that is no value.
    pub(crate) fn not_held(&self, ty: &Ty) -> Option<String> {
        if let Some(NoValue::Parameter(name)) = self.no_value(ty)
            && self.held_in_values.contains(name)
        {
            return None;
        }
        let why = self.kind_miss(ty, "Value")?;
        Some(format!(
            "it is held in a value, and a value holds only values: {why}"
        ))
    }

    /// Whether a type parameter of the signature is limited by a shape.
    pub(super) fn limited_by_a_shape(&self, signature: &Signature) -> bool {
        (signature.type_parameters.iter()).any(|(_, limit)| self.shape_decl(limit).is_some())
    }

    /// The type parameters of `function` that stand in a value with type
    /// parameters in its header, as `Item` in `Box<Item>` does.
    pub(super) fn held_in_values(&self, function: &Function) -> HashSet<String> {
        let types = (function.params.iter().map(|p| &p.ty)).chain([&function.result]);
        (function.type_parameters.iter())
            .map(|p| &p.name.text)
            .filter(|name| {
                (types.clone()).any(|ty| self.held_in(ty, false, name, &mut HashSet::new()))
            })
            .cloned()
            .collect()
    }

    /// Whether a value made from `generic` holds what its type parameter
    /// `name` stands for: not where that is only what a kept function takes
    /// or gives, or what an identity is of (SPEC.md §7.49.3).
    pub(super) fn value_holds(&self, generic: &Decl, name: &str) -> bool {
        self.fields_hold(generic, name, &mut HashSet::new())
    }

    /// Why the type parameter of the value `generic` does not stand for `ty`:
    /// it is not within the limit, or no value where the value holds it.
    pub(crate) fn value_misses(
        &self,
        generic: &Decl,
        type_parameter: &TypeParameter,
        ty: &Ty,
    ) -> Option<String> {
        self.kind_miss(ty, &type_parameter.limit.text).or_else(|| {
            let held = self.value_holds(generic, &type_parameter.name.text);
            held.then(|| self.not_held(ty)).flatten()
        })
    }

    /// [`Self::value_holds`]; `seen` are the type parameters of
    /// values that were looked at.
    fn fields_hold(
        &self,
        generic: &Decl,
        name: &str,
        seen: &mut HashSet<(String, String)>,
    ) -> bool {
        let of = generic.name.as_ref().map_or("", |name| name.text.as_str());
        seen.insert((of.to_string(), name.to_string()))
            && (generic.fields.iter()).any(|field| self.held_in(&field.ty, true, name, seen))
    }

    /// Whether the type parameter `name` stands in `ty` where a value holds
    /// it; `held` says whether a value holds the `ty` itself.
    fn held_in(
        &self,
        ty: &TypeRef,
        held: bool,
        name: &str,
        seen: &mut HashSet<(String, String)>,
    ) -> bool {
        let of = ty.name.text.as_str();
        if held && of == name {
            return true;
        }
        let args = ty.args.as_deref().unwrap_or_default();
        if let Some(generic) = self.generic_value(of) {
            // One looked at before holds nothing, or this had ended there.
            return (args.iter().zip(&generic.type_parameters)).any(|(arg, parameter)| {
                self.held_in(arg, false, name, seen)
                    || stands_whole(arg, name)
                        && self.fields_hold(generic, &parameter.name.text, seen)
            });
        }
        let held = held && !matches!(of, "Identity" | "function");
        args.iter().any(|arg| self.held_in(arg, held, name, seen))
    }

    /// Whether what the type parameters stand for is within their limits.
    pub(super) fn within_limits(
        &self,
        cx: &Cx<'_, 'a>,
        signature: &Signature,
        bound: &HashMap<String, Ty>,
        depth: usize,
    ) -> bool {
        (signature.type_parameters.iter()).all(|(name, limit)| {
            (bound.get(name)).is_some_and(|ty| {
                self.stands_for_misses(cx, signature, name, limit, ty, depth + 1)
                    .is_empty()
            })
        })
    }

    /// `E0226` where the type parameter of `of` stands for `ty`, which is not
    /// within its limit, for the reasons `why` (SPEC.md §7.22.4).
    pub(crate) fn beyond_limit(
        &mut self,
        path: &str,
        at: Span,
        ty: &Ty,
        (name, limit): (&str, &str),
        of: &str,
        why: &[String],
    ) {
        let found = ty_text(ty);
        let (says, expected) = match limit {
            "Type" => (
                format!("is not a type that `{name}` of `{of}` stands for"),
                "a type".to_string(),
            ),
            "Value" => (
                format!("is not a `Value`, the limit of `{name}` of `{of}`"),
                "a `Value`".to_string(),
            ),
            "Entity" | "Aggregate" => (
                format!("is not an `{limit}`, the limit of `{name}` of `{of}`"),
                format!("an `{limit}`"),
            ),
            shape => (
                format!("does not fit the shape `{shape}`, the limit of `{name}` of `{of}`"),
                format!("a type that fits the shape `{shape}`"),
            ),
        };
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                path,
                at,
                format!("`{found}` {says}: {}", why.join(", ")),
            )
            .with_expected(expected)
            .with_found(found),
        );
    }
}

/// The kind of what fits `shape`.
pub(super) fn kind_of_shape(shape: &Decl) -> &str {
    (shape.type_parameters.first()).map_or("Value", |p| p.limit.text.as_str())
}
