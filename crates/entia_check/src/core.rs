//! The types and declarations of a checked program (SPEC.md §11). Mirrors
//! `proofs/Entia/Core/Syntax.lean`.

use crate::File;
use crate::run::Aggregate;
use entia_syntax::ast::{Decl, DeclKind, Field as AstField, TypeRef};
use serde::Serialize;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Ty {
    Bool,
    Int,
    Decimal,
    String,
    Date,
    Instant,
    List(Box<Ty>),
    Option(Box<Ty>),
    ValueRef(std::string::String),
    EntityRef(std::string::String),
    /// An aggregate itself, with its fields and states: what a `let` of a
    /// command holds after a constructor or a store gave it
    /// (SPEC.md §7.28.2). Core and the run form of a command without
    /// effects never have it.
    Aggregate(std::string::String),
    /// A refinement (SPEC.md §7.23): its base with rules. Only the checker
    /// and the proofs see it; Core and the run form have the base.
    Refined {
        name: std::string::String,
        base: Box<Ty>,
    },
    /// A choice (SPEC.md §7.29): one of its cases.
    Choice(std::string::String),
    /// `Identity<OrderLine>`, the identity of an entity (SPEC.md §7.14.9):
    /// a type of its own over the type of the entity's `identity` field.
    /// Like a refinement, only the checker and the proofs see it; Core and
    /// the run form have the base.
    Identity {
        entity: std::string::String,
        base: Box<Ty>,
    },
    /// `Unidentified<Order>` (SPEC.md §7.34): an aggregate whose
    /// constructor left its identity to a store. In the run form it is the
    /// aggregate with nothing yet in its identity.
    Unidentified(std::string::String),
    /// `Deleted<Order>` (SPEC.md §7.16.3): what a deletion gave of an
    /// aggregate that is gone. It has nothing to read; in the run form it
    /// is `true`.
    Deleted(std::string::String),
    /// `function(Item): Bool` (SPEC.md §7.39.1): what a parameter that
    /// takes a function asks for. Only the checker sees it: in the run
    /// form a function is given by naming it in each use (§7.39.5).
    Function {
        params: Vec<Ty>,
        result: Box<Ty>,
    },
}

impl Ty {
    /// The type with every refinement replaced by its base: what the
    /// program has when it runs (SPEC.md §7.23.6).
    pub fn erased(&self) -> Ty {
        match self {
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => base.erased(),
            // The aggregate as it was, for a store to find.
            Ty::Deleted(of) => Ty::Aggregate(of.clone()),
            Ty::List(inner) => Ty::List(Box::new(inner.erased())),
            Ty::Option(inner) => Ty::Option(Box::new(inner.erased())),
            // A function kept in a field is, when the program runs, the
            // choice of the functions kept so (SPEC.md §7.50.5).
            Ty::Function { .. } => Ty::Choice(self.text()),
            other => other.clone(),
        }
    }

    /// Whether it is a function type, or a `List` or an `Option` of one.
    pub fn has_function(&self) -> bool {
        match self {
            Ty::Function { .. } => true,
            Ty::List(of) | Ty::Option(of) | Ty::Refined { base: of, .. } => of.has_function(),
            _ => false,
        }
    }

    /// The type as it is written: `List<Int>`, `function(Int): Bool`.
    pub fn text(&self) -> String {
        match self {
            Ty::Bool => "Bool".to_string(),
            Ty::Int => "Int".to_string(),
            Ty::Decimal => "Decimal".to_string(),
            Ty::String => "String".to_string(),
            Ty::Date => "Date".to_string(),
            Ty::Instant => "Instant".to_string(),
            Ty::List(element) => format!("List<{}>", element.text()),
            Ty::Option(inner) => format!("Option<{}>", inner.text()),
            Ty::ValueRef(name) | Ty::EntityRef(name) | Ty::Aggregate(name) => name.clone(),
            Ty::Refined { name, .. } => name.clone(),
            Ty::Choice(name) => name.clone(),
            Ty::Identity { entity, .. } => format!("Identity<{entity}>"),
            Ty::Unidentified(name) => format!("Unidentified<{name}>"),
            Ty::Deleted(name) => format!("Deleted<{name}>"),
            Ty::Function { params, result } => format!(
                "function({}): {}",
                params.iter().map(Ty::text).collect::<Vec<_>>().join(", "),
                result.text()
            ),
        }
    }

    /// The type with each function type in it as the choice it is when
    /// the program runs (SPEC.md §7.50.5), its refinements kept: what the
    /// proofs read of a field.
    pub fn kept(&self) -> Ty {
        match self {
            Ty::Function { .. } => self.erased(),
            Ty::List(inner) => Ty::List(Box::new(inner.kept())),
            Ty::Option(inner) => Ty::Option(Box::new(inner.kept())),
            Ty::Refined { name, base } => Ty::Refined {
                name: name.clone(),
                base: Box::new(base.kept()),
            },
            other => other.clone(),
        }
    }

    /// The type without the refinements on top of it: `Int` for a
    /// `PositiveInt`, `Money` for a refinement of `Money`.
    pub fn plain(&self) -> &Ty {
        match self {
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => base.plain(),
            other => other,
        }
    }
}

/// A refinement: a value declared `value Name refines Base` (SPEC.md
/// §7.23). Not part of Core; the run form lists them for the proofs, with
/// the base as the checker has it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Refinement {
    pub name: String,
    pub base: Ty,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Field {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: Ty,
}

/// A choice (SPEC.md §7.29.2): its cases, in the order declared.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChoiceDecl {
    pub name: String,
    pub cases: Vec<Ty>,
    /// The name of each case, as JSON writes it (SPEC.md §7.29.6).
    pub names: Vec<String>,
    /// The cases with their refinements, as `Program::value_fields`.
    #[serde(skip)]
    pub typed: Vec<Ty>,
}

impl ChoiceDecl {
    /// The choice `name` of values of the run form, each under its own name.
    pub(crate) fn of_values(name: String, values: Vec<String>) -> Self {
        let cases: Vec<Ty> = values.iter().cloned().map(Ty::ValueRef).collect();
        ChoiceDecl {
            name,
            typed: cases.clone(),
            cases,
            names: values,
        }
    }
}

/// A value.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ValueDecl {
    pub name: String,
    pub fields: Vec<Field>,
}

/// An entity (SPEC.md §7.14.1): an owned, keyed part of an aggregate with
/// its own state dimensions. `key` indexes `fields`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntityDecl {
    pub name: String,
    pub fields: Vec<Field>,
    pub key: usize,
    pub dims: Vec<Dimension>,
    /// Per dimension, the states marked `start` (SPEC.md §7.1).
    pub starts: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct State {
    pub name: String,
    pub fields: Vec<Field>,
}

/// A state dimension; its first state is the initial state (SPEC.md §7.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Dimension {
    pub name: String,
    pub states: Vec<State>,
}

/// The declarations of a program, each kind in path order.
#[derive(Default)]
pub(crate) struct Declarations {
    pub(crate) values: Vec<ValueDecl>,
    /// The shapes (SPEC.md §7.18): the run form lists them after the values.
    pub(crate) shapes: Vec<ValueDecl>,
    pub(crate) choices: Vec<ChoiceDecl>,
    pub(crate) entities: Vec<EntityDecl>,
    pub(crate) aggregates: Vec<Aggregate>,
}

/// A declared value or aggregate, by name.
pub(crate) type Declared<'a> = HashMap<&'a str, (&'a str, &'a Decl)>;

/// The declarations of files whose combinations and values made from values
/// with type parameters are there already. Only defined for programs the
/// checker accepted: it panics on names that do not resolve.
pub(crate) fn declarations(files: &[File<'_>]) -> Declarations {
    let declared: Declared<'_> = files
        .iter()
        .filter_map(|f| Some((f.path, f.syntax.decl.as_ref()?)))
        .filter_map(|(path, d)| d.name.as_ref().map(|n| (n.text.as_str(), (path, d))))
        .collect();
    let mut out = Declarations::default();
    for decl in files.iter().filter_map(|f| f.syntax.decl.as_ref()) {
        let name = decl.name.as_ref().expect("accepted program").text.clone();
        // A refinement is its base here (SPEC.md §7.23.6), and a value with
        // type parameters is the values made from it (§7.49.6).
        if decl.refines.is_some() || !decl.type_parameters.is_empty() {
            continue;
        }
        if !decl.cases.is_empty() {
            let cases: Vec<Ty> = decl.cases.iter().map(|c| ty(&declared, c)).collect();
            out.choices.push(ChoiceDecl {
                name,
                typed: cases.clone(),
                cases,
                names: decl.cases.iter().map(crate::generics::type_text).collect(),
            });
            continue;
        }
        // A `state` is part of the aggregates and entities that use it
        // (SPEC.md §7.1).
        if decl.kind == DeclKind::State {
            // Its states are the cases of a choice where it is a value
            // (SPEC.md §7.1.3).
            let cases: Vec<String> = (decl.dimensions.iter().flat_map(|d| &d.states))
                .map(|s| crate::generics::state_value(&name, &s.name.text))
                .filter(|case| declared.contains_key(case.as_str()))
                .collect();
            if !cases.is_empty() {
                out.choices.push(ChoiceDecl::of_values(name, cases));
            }
            continue;
        }
        let fields = fields(&declared, &decl.fields);
        let key = || {
            (decl.fields.iter())
                .position(|f| f.identity.is_some())
                .expect("it declares its identity (SPEC.md §7.36)")
        };
        match decl.kind {
            DeclKind::State => {}
            DeclKind::Value => out.values.push(ValueDecl { name, fields }),
            DeclKind::Shape => out.shapes.push(ValueDecl { name, fields }),
            DeclKind::Entity => out.entities.push(EntityDecl {
                name,
                key: key(),
                fields,
                dims: dimensions(&declared, decl),
                starts: start_states(decl),
            }),
            DeclKind::Aggregate => out.aggregates.push(Aggregate {
                name,
                key: key(),
                lists: (0..fields.len())
                    .filter(|&f| {
                        matches!(&fields[f].ty, Ty::List(of) if matches!(**of, Ty::EntityRef(_)))
                    })
                    .collect(),
                fields,
                dims: dimensions(&declared, decl),
            }),
        }
    }
    out
}

pub(crate) fn fields(declared: &Declared<'_>, fields: &[AstField]) -> Vec<Field> {
    fields
        .iter()
        .map(|f| Field {
            name: f.name.text.clone(),
            ty: ty(declared, &f.ty),
        })
        .collect()
}

/// Per dimension of `decl`, the states marked `start` (SPEC.md §7.1); the
/// first state when none is (`E0290` is reported then).
pub fn start_states(decl: &Decl) -> Vec<Vec<usize>> {
    decl.dimensions
        .iter()
        .map(|d| {
            let marked: Vec<usize> = (0..d.states.len())
                .filter(|&k| d.states[k].start.is_some())
                .collect();
            if marked.is_empty() { vec![0] } else { marked }
        })
        .collect()
}

pub(crate) fn dimensions(declared: &Declared<'_>, decl: &Decl) -> Vec<Dimension> {
    decl.dimensions
        .iter()
        .map(|d| Dimension {
            name: d.name.text.clone(),
            states: d
                .states
                .iter()
                .map(|s| State {
                    name: s.name.text.clone(),
                    fields: fields(declared, &s.fields),
                })
                .collect(),
        })
        .collect()
}

pub(crate) fn ty(declared: &Declared<'_>, t: &TypeRef) -> Ty {
    let library = crate::standard::load();
    match t.name.text.as_str() {
        // `Identity<OrderLine>` holds a value of the entity's `identity`
        // field (SPEC.md §7.14.3).
        "Identity"
            if let Some([arg]) = t.args.as_deref()
                && let Some((_, entity)) = declared
                    .get(arg.name.text.as_str())
                    .filter(|(_, d)| matches!(d.kind, DeclKind::Entity | DeclKind::Aggregate))
                && let Some(field) = entity.fields.iter().find(|f| f.identity.is_some()) =>
        {
            ty(declared, &field.ty)
        }
        // What a kept function takes: the declaration names the aggregate.
        "Unidentified" | "Deleted" if let Some([of]) = t.args.as_deref() => {
            match t.name.text.as_str() {
                "Deleted" => Ty::Deleted(of.name.text.clone()),
                _ => Ty::Unidentified(of.name.text.clone()),
            }
        }
        // A function kept in a field of a value (SPEC.md §7.50.5); the
        // run form names its choice with the refinements the checker
        // sees (`run::elaborate`).
        "function" => {
            let mut types: Vec<Ty> = t.args.iter().flatten().map(|a| ty(declared, a)).collect();
            let result = Box::new(types.pop().expect("a function type has a result"));
            Ty::Function {
                params: types,
                result,
            }
            .erased()
        }
        name if library.is_type(name) => {
            let arg = t.args.as_ref().map(|args| ty(declared, &args[0]));
            library.ty(name, arg).expect("arity checked")
        }
        // `Counted<String>`: the value made for those types (SPEC.md
        // §7.49.6).
        name if t.args.is_some()
            && declared
                .get(name)
                .is_some_and(|(_, d)| !d.type_parameters.is_empty()) =>
        {
            ty(
                declared,
                &TypeRef {
                    name: entia_syntax::ast::Name {
                        text: crate::generics::type_text(t),
                        span: t.name.span,
                    },
                    args: None,
                },
            )
        }
        name => match declared.get(name).map(|(_, d)| (d.kind, d)) {
            // Core has no refinements: one is its base (SPEC.md §7.23.6).
            Some((DeclKind::Value, d)) if d.refines.is_some() => {
                ty(declared, d.refines.as_ref().expect("a refinement"))
            }
            Some((DeclKind::Value, d)) if !d.cases.is_empty() => Ty::Choice(name.to_string()),
            Some((DeclKind::Value | DeclKind::Shape, _)) => Ty::ValueRef(name.to_string()),
            Some((DeclKind::Entity, _)) => Ty::EntityRef(name.to_string()),
            Some((DeclKind::State, _)) => Ty::Choice(name.to_string()),
            // The name of an aggregate means the whole aggregate (SPEC.md
            // §7.58); a reference is `Identity<Order>`, its base above.
            Some((DeclKind::Aggregate, _)) => Ty::Aggregate(name.to_string()),
            None => panic!("unresolved type `{name}` in an accepted program"),
        },
    }
}

/// The entity of an owned list field (`List<L>`, `L` an entity,
/// SPEC.md §7.14.1), with the file that declares it.
pub(crate) fn line_type<'a>(
    field: &AstField,
    lookup: impl Fn(&str) -> Option<(&'a str, &'a Decl)>,
) -> Option<(&'a str, &'a Decl)> {
    let args = field.ty.args.as_ref()?;
    if field.ty.name.text != "List" || args.len() != 1 || args[0].args.is_some() {
        return None;
    }
    lookup(&args[0].name.text).filter(|(_, d)| d.kind == DeclKind::Entity)
}
