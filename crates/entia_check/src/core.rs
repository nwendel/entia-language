//! Entia Core IR v1, entities fragment (SPEC.md §11), and the elaboration of
//! a checked program into it. Mirrors `proofs/Entia/Core/Syntax.lean`; the
//! JSON form is what `entia core` prints and what an external model checker
//! reads (SPEC.md §11.1).

use crate::File;
use entia_diagnostics::Span;
use entia_syntax::ast::{
    Action as AstAction, ActionKind, Decl, DeclKind, Expr, Field as AstField, TypeRef,
};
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

/// `dim: sources -> target`, one dimension an action moves.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Move {
    pub dim: usize,
    pub sources: Vec<usize>,
    pub target: usize,
}

/// A change action (`delete` false) or a delete action (SPEC.md §7.12).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Action {
    pub name: String,
    pub delete: bool,
    pub moves: Vec<Move>,
    pub guard: TagExpr,
}

impl Action {
    /// SPEC.md §7.12.5 (and §7.12.7 for delete actions).
    pub fn enabled(&self, state: &[usize]) -> bool {
        self.moves.iter().all(|m| m.sources.contains(&state[m.dim])) && self.guard.eval(state)
    }

    /// The successor state of a change action.
    pub fn fire(&self, state: &[usize]) -> Vec<usize> {
        let mut next = state.to_vec();
        for m in &self.moves {
            next[m.dim] = m.target;
        }
        next
    }
}

/// A `new` action: its name and the start state it creates (SPEC.md §7.12.4).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Create {
    pub name: String,
    pub start: Vec<usize>,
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
    pub creates: Vec<Create>,
    pub actions: Vec<Action>,
    pub invariants: Vec<Invariant>,
}

impl EntityDecl {
    /// The initial abstract states (SPEC.md §7.6, §11).
    pub fn initials(&self) -> Vec<Vec<usize>> {
        if self.creates.is_empty() {
            vec![vec![0; self.dims.len()]]
        } else {
            self.creates.iter().map(|c| c.start.clone()).collect()
        }
    }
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
    /// Per action (change and delete), its file and the span of its name.
    pub actions: Vec<(String, Span)>,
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
                // The entity's actions, in action (file path) order (§7.12.8).
                let actions: Vec<(&str, &AstAction)> = files
                    .iter()
                    .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
                    .filter(|(_, a)| a.entity.text == name)
                    .collect();
                let (entity, source) = entity(&kinds, file.path, name, fields, decl, &actions);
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
    actions: &[(&str, &AstAction)],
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
    let mut creates = Vec::new();
    let mut core_actions = Vec::new();
    let mut action_spans = Vec::new();
    for (path, a) in actions {
        let moves = a
            .moves
            .iter()
            .map(|m| {
                let dim = dim_index(&m.dimension.text);
                Move {
                    dim,
                    sources: m
                        .sources
                        .iter()
                        .map(|s| state_index(dim, &s.text))
                        .collect(),
                    target: state_index(dim, &m.target.text),
                }
            })
            .collect();
        let guard = a.guard.as_ref().map_or(TagExpr::Lit(true), &elaborate_expr);
        match a.kind {
            ActionKind::New => {
                let mut start = vec![0; dims.len()];
                for s in &a.starts {
                    let d = dim_index(&s.dimension.text);
                    start[d] = state_index(d, &s.state.text);
                }
                creates.push(Create {
                    name: a.name.text.clone(),
                    start,
                });
            }
            ActionKind::Change | ActionKind::Delete => {
                core_actions.push(Action {
                    name: a.name.text.clone(),
                    delete: a.kind == ActionKind::Delete,
                    moves,
                    guard,
                });
                action_spans.push((path.to_string(), a.name.span));
            }
        }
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
        actions: action_spans,
        invariants: decl.invariants.iter().map(|i| i.name.span).collect(),
    };
    let entity = EntityDecl {
        name,
        fields,
        dims,
        creates,
        actions: core_actions,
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
