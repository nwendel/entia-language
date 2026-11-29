//! Entia Core IR v0, entities fragment (SPEC.md §11), and the elaboration of
//! a checked program into it. Mirrors `proofs/Entia/Core/Syntax.lean`; the
//! JSON form is what `entia core` prints and what an external model checker
//! reads (SPEC.md §11.1).

use crate::File;
use entia_diagnostics::Span;
use entia_syntax::ast::{Decl, DeclKind, Expr, Field as AstField, TypeRef};
use serde::Serialize;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Field {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: Ty,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ValueDecl {
    pub name: String,
    pub fields: Vec<Field>,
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

/// Tag expressions over abstract states, with names resolved to indices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum TagExpr {
    Is(usize, Vec<usize>),
    Not(Box<TagExpr>),
    And(Box<TagExpr>, Box<TagExpr>),
    Or(Box<TagExpr>, Box<TagExpr>),
    Lit(bool),
}

impl TagExpr {
    /// SPEC.md §7.7.
    pub fn eval(&self, state: &[usize]) -> bool {
        match self {
            TagExpr::Is(d, states) => states.contains(&state[*d]),
            TagExpr::Not(e) => !e.eval(state),
            TagExpr::And(a, b) => a.eval(state) && b.eval(state),
            TagExpr::Or(a, b) => a.eval(state) || b.eval(state),
            TagExpr::Lit(b) => *b,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Transition {
    pub dim: usize,
    pub sources: Vec<usize>,
    pub target: usize,
    pub guard: TagExpr,
}

impl Transition {
    /// SPEC.md §7.5.
    pub fn enabled(&self, state: &[usize]) -> bool {
        self.sources.contains(&state[self.dim]) && self.guard.eval(state)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Invariant {
    pub name: String,
    pub expr: TagExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntityDecl {
    pub name: String,
    pub fields: Vec<Field>,
    pub dims: Vec<Dimension>,
    pub transitions: Vec<Transition>,
    pub invariants: Vec<Invariant>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct Program {
    pub values: Vec<ValueDecl>,
    pub entities: Vec<EntityDecl>,
}

/// Where the pieces of one Core entity came from, for diagnostics.
#[derive(Debug, Clone)]
pub struct EntitySource {
    pub file: String,
    /// Per dimension, the span of each state's name.
    pub states: Vec<Vec<Span>>,
    /// Per transition, the span of its dimension name.
    pub transitions: Vec<Span>,
    /// Per invariant, the span of its name.
    pub invariants: Vec<Span>,
}

/// A Core program plus, for each entity, its source locations.
#[derive(Debug, Clone, Default)]
pub struct Elaborated {
    pub program: Program,
    pub sources: Vec<EntitySource>,
}

/// Elaborates a program into Core (SPEC.md §11). Only defined for programs
/// the front end accepted: it panics on names that do not resolve.
pub fn elaborate(files: &[File<'_>]) -> Elaborated {
    let kinds: HashMap<&str, DeclKind> = files
        .iter()
        .filter_map(|f| f.syntax.decl.as_ref())
        .filter_map(|d| d.name.as_ref().map(|n| (n.text.as_str(), d.kind)))
        .collect();
    let mut out = Elaborated::default();
    for file in files {
        let Some(decl) = &file.syntax.decl else {
            continue;
        };
        let name = decl.name.as_ref().expect("accepted program").text.clone();
        let fields = fields(&kinds, &decl.fields);
        match decl.kind {
            DeclKind::Value => out.program.values.push(ValueDecl { name, fields }),
            DeclKind::Entity => {
                let (entity, source) = entity(&kinds, file.path, name, fields, decl);
                out.program.entities.push(entity);
                out.sources.push(source);
            }
        }
    }
    out
}

fn fields(kinds: &HashMap<&str, DeclKind>, fields: &[AstField]) -> Vec<Field> {
    fields
        .iter()
        .map(|f| Field {
            name: f.name.text.clone(),
            ty: ty(kinds, &f.ty),
        })
        .collect()
}

fn ty(kinds: &HashMap<&str, DeclKind>, t: &TypeRef) -> Ty {
    let arg = || Box::new(ty(kinds, &t.args.as_ref().expect("arity checked")[0]));
    match t.name.text.as_str() {
        "Bool" => Ty::Bool,
        "Int" => Ty::Int,
        "Decimal" => Ty::Decimal,
        "String" => Ty::String,
        "Date" => Ty::Date,
        "Instant" => Ty::Instant,
        "List" => Ty::List(arg()),
        "Option" => Ty::Option(arg()),
        name => match kinds.get(name) {
            Some(DeclKind::Value) => Ty::ValueRef(name.to_string()),
            Some(DeclKind::Entity) => Ty::EntityRef(name.to_string()),
            None => panic!("unresolved type `{name}` in an accepted program"),
        },
    }
}

fn entity(
    kinds: &HashMap<&str, DeclKind>,
    path: &str,
    name: String,
    fields: Vec<Field>,
    decl: &Decl,
) -> (EntityDecl, EntitySource) {
    let dims: Vec<Dimension> = decl
        .dimensions
        .iter()
        .map(|d| Dimension {
            name: d.name.text.clone(),
            states: d
                .states
                .iter()
                .map(|s| State {
                    name: s.name.text.clone(),
                    fields: self::fields(kinds, &s.fields),
                })
                .collect(),
        })
        .collect();
    let dim_index = |name: &str| {
        dims.iter()
            .position(|d| d.name == name)
            .expect("dimension resolved")
    };
    let state_index = |dim: usize, name: &str| {
        dims[dim]
            .states
            .iter()
            .position(|s| s.name == name)
            .expect("state resolved")
    };
    let elaborate_expr = |e: &Expr| tag_expr(e, &dim_index, &state_index);
    let mut transitions = Vec::new();
    let mut transition_spans = Vec::new();
    for t in decl.transitions.iter().flat_map(|b| &b.transitions) {
        let dim = dim_index(&t.dimension.text);
        transitions.push(Transition {
            dim,
            sources: t
                .sources
                .iter()
                .map(|s| state_index(dim, &s.text))
                .collect(),
            target: state_index(dim, &t.target.text),
            guard: t.guard.as_ref().map_or(TagExpr::Lit(true), &elaborate_expr),
        });
        transition_spans.push(t.dimension.span);
    }
    let invariants = decl
        .invariants
        .iter()
        .map(|i| Invariant {
            name: i.name.text.clone(),
            expr: elaborate_expr(&i.expr),
        })
        .collect();
    let source = EntitySource {
        file: path.to_string(),
        states: decl
            .dimensions
            .iter()
            .map(|d| d.states.iter().map(|s| s.name.span).collect())
            .collect(),
        transitions: transition_spans,
        invariants: decl.invariants.iter().map(|i| i.name.span).collect(),
    };
    let entity = EntityDecl {
        name,
        fields,
        dims,
        transitions,
        invariants,
    };
    (entity, source)
}

/// `implies` becomes `Or (Not a) b` (SPEC.md §11).
fn tag_expr(
    e: &Expr,
    dim_index: &dyn Fn(&str) -> usize,
    state_index: &dyn Fn(usize, &str) -> usize,
) -> TagExpr {
    let go = |e: &Expr| Box::new(tag_expr(e, dim_index, state_index));
    match e {
        Expr::Is { dimension, states } => {
            let d = dim_index(&dimension.text);
            TagExpr::Is(d, states.iter().map(|s| state_index(d, &s.text)).collect())
        }
        Expr::Literal(b) => TagExpr::Lit(*b),
        Expr::Not(a) => TagExpr::Not(go(a)),
        Expr::And(a, b) => TagExpr::And(go(a), go(b)),
        Expr::Or(a, b) => TagExpr::Or(go(a), go(b)),
        Expr::Implies(a, b) => TagExpr::Or(Box::new(TagExpr::Not(go(a))), go(b)),
    }
}
