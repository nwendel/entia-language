//! Entia Core IR v3, aggregates fragment (SPEC.md §11), and the elaboration of
//! a checked program into it. Mirrors `proofs/Entia/Core/Syntax.lean` and
//! `proofs/Entia/Core/Lines.lean`; the
//! JSON form is what `entia core` prints and what an external model checker
//! reads (SPEC.md §11.1).

use crate::File;
use entia_diagnostics::Span;
use entia_syntax::ast::{
    Action as AstAction, ActionKind, Decl, DeclKind, Expr, Field as AstField, FieldEdit,
    LineChange, Quantifier, Stmt as AstStmt, StmtKind, TypeRef,
};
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
    /// command with effects holds after a constructor or a store gave it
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
    /// constructor left its identity to a store. Only the checker sees it;
    /// the run form has the aggregate, with nothing yet in its identity.
    Unidentified(std::string::String),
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
            Ty::Unidentified(name) => Ty::Aggregate(name.clone()),
            Ty::List(inner) => Ty::List(Box::new(inner.erased())),
            Ty::Option(inner) => Ty::Option(Box::new(inner.erased())),
            // A function kept in a field is, when the program runs, the
            // choice of the functions kept so (SPEC.md §7.50.5).
            Ty::Function { .. } => Ty::Choice(self.text()),
            other => other.clone(),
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

/// Tag expressions, with names resolved to indices. `All` and `Any` read
/// the lines of an owned list (list, line dimension, states; SPEC.md
/// §7.14.5); `Each` holds when every entity of an owned list satisfies a
/// condition on the entity's own dimensions, which is how an invariant
/// written inside an entity is checked (SPEC.md §7.14.8); `Line` reads the
/// loop's line inside a `for each` (line dimension, states); `Sub` reads
/// one of the loop entity's own owned lists inside a `for each` (`true` for
/// `all`, `false` for `any`; the entity's list, the dimension of that list's
/// entities, states; SPEC.md §7.14.10); `Data` is a condition on data of
/// the loop's entity inside a `for each` over the aggregate's owned list
/// (list, number), which may hold for some entities and not for others
/// (SPEC.md §7.56): in the run form its number is the let slot of the
/// loop's value that holds it for every entity, in Core a number of its
/// own per loop.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum TagExpr {
    Is(usize, Vec<usize>),
    Not(Box<TagExpr>),
    And(Box<TagExpr>, Box<TagExpr>),
    Or(Box<TagExpr>, Box<TagExpr>),
    Lit(bool),
    All(usize, usize, Vec<usize>),
    Any(usize, usize, Vec<usize>),
    Each(usize, Box<TagExpr>),
    Line(usize, Vec<usize>),
    Sub(bool, usize, usize, Vec<usize>),
    Data(usize, usize),
}

impl TagExpr {
    /// SPEC.md §7.7, on an abstract state of the lowered aggregate. Quantifiers
    /// and loop-line atoms are gone after lowering (SPEC.md §11.2); here
    /// they read as false.
    pub fn eval(&self, state: &[usize]) -> bool {
        match self {
            TagExpr::Is(d, states) => states.contains(&state[*d]),
            TagExpr::Not(e) => !e.eval(state),
            TagExpr::And(a, b) => a.eval(state) && b.eval(state),
            TagExpr::Or(a, b) => a.eval(state) || b.eval(state),
            TagExpr::Lit(b) => *b,
            TagExpr::All(..)
            | TagExpr::Any(..)
            | TagExpr::Each(..)
            | TagExpr::Line(..)
            | TagExpr::Sub(..)
            | TagExpr::Data(..) => false,
        }
    }

    /// The `Sub` and `Data` atoms of the expression, which the tags of
    /// the loop's entity do not decide, in order, without repeats.
    pub fn subs(&self, out: &mut Vec<TagExpr>) {
        match self {
            TagExpr::Sub(..) | TagExpr::Data(..) => {
                if !out.contains(self) {
                    out.push(self.clone());
                }
            }
            TagExpr::Not(e) => e.subs(out),
            TagExpr::And(a, b) | TagExpr::Or(a, b) => {
                a.subs(out);
                b.subs(out);
            }
            _ => {}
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

/// A member of a change action's body, in body order (SPEC.md §11).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Stmt {
    /// A move of an aggregate dimension; inside `ForEach`, of a dimension of
    /// the loop's line, where it is a filter (SPEC.md §7.14.4).
    Move(Move),
    /// A call of a private action, by its index in the aggregate's `actions`.
    Call(usize),
    /// `lines[key].dim: sources -> target`: a move of one line.
    Line {
        list: usize,
        dim: usize,
        sources: Vec<usize>,
        target: usize,
    },
    /// `lines[key].field = param`: the line must exist.
    Touch(usize),
    Append(usize),
    Remove(usize),
    ForEach {
        list: usize,
        body: Vec<Stmt>,
    },
    If {
        cond: TagExpr,
        then: Vec<Stmt>,
        #[serde(rename = "else")]
        otherwise: Vec<Stmt>,
    },
}

/// A change action (`delete` false) or a delete action (SPEC.md §7.12), as
/// written: its guard and its body, calls included (SPEC.md §7.13).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Action {
    pub name: String,
    pub delete: bool,
    pub private: bool,
    pub guard: TagExpr,
    pub body: Vec<Stmt>,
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

/// An owned list (SPEC.md §7.14.1): the field's name, its entity, the
/// entity's dimensions and, per dimension, the states marked `start`
/// (SPEC.md §7.1), which a new entity may be in.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OwnedList {
    pub name: String,
    pub entity: String,
    pub dims: Vec<Dimension>,
    pub starts: Vec<Vec<usize>>,
    /// The entity's own owned lists: field name and the dimensions of their
    /// entity, for conditions on them in `for each` (SPEC.md §7.14.10).
    #[serde(skip)]
    pub lists: Vec<(String, Vec<Dimension>)>,
}

/// The loop's entity inside a `for each`: its dimensions and its own owned
/// lists (field name, dimensions of their entity).
#[derive(Clone, Copy)]
pub(crate) struct LoopEntity<'a> {
    pub(crate) dims: &'a [Dimension],
    pub(crate) lists: &'a [(String, Vec<Dimension>)],
}

/// The owned lists of an entity, as `OwnedList::lists` has them.
pub(crate) fn sub_lists(declared: &Declared<'_>, entity: &Decl) -> Vec<(String, Vec<Dimension>)> {
    entity
        .fields
        .iter()
        .filter_map(|f| {
            let (_, child) = line_type(f, |n| declared.get(n).copied())?;
            Some((f.name.text.clone(), dimensions(declared, child)))
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AggregateDecl {
    pub name: String,
    pub fields: Vec<Field>,
    pub dims: Vec<Dimension>,
    pub lists: Vec<OwnedList>,
    pub creates: Vec<Create>,
    pub actions: Vec<Action>,
    pub invariants: Vec<Invariant>,
}

impl AggregateDecl {
    /// Whether some public action's expansion includes action `k`.
    pub fn used(&self, k: usize) -> bool {
        let mut reached = vec![false; self.actions.len()];
        let mut stack: Vec<usize> = (0..self.actions.len())
            .filter(|&i| !self.actions[i].private)
            .collect();
        while let Some(i) = stack.pop() {
            if i < reached.len() && !std::mem::replace(&mut reached[i], true) {
                stack.extend(self.actions[i].body.iter().filter_map(|s| match s {
                    Stmt::Call(callee) => Some(*callee),
                    _ => None,
                }));
            }
        }
        reached.get(k).copied().unwrap_or(false)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct Program {
    pub values: Vec<ValueDecl>,
    pub entities: Vec<EntityDecl>,
    pub aggregates: Vec<AggregateDecl>,
    /// One per entity that owns lists of entities: what the actions of
    /// every aggregate can do to one such entity, checked like an
    /// aggregate (SPEC.md §7.14.10, §11.4). Absent from the JSON when
    /// empty, so Core v3 programs read the same.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub levels: Vec<AggregateDecl>,
}

/// Where the pieces of one Core aggregate came from, for diagnostics.
#[derive(Debug, Clone)]
pub struct AggregateSource {
    pub file: String,
    /// Per dimension, the file of its `state` declaration and the span of
    /// each state's name (SPEC.md §7.1).
    pub states: Vec<(String, Vec<Span>)>,
    /// Per owned list: per line dimension, the file of its `state`
    /// declaration and the span of each state's name.
    pub line_states: Vec<Vec<(String, Vec<Span>)>>,
    /// Per action (change and delete), its file and the span of its name.
    pub actions: Vec<(String, Span)>,
    /// Per invariant, the file and the span of its name: the aggregate's
    /// own, then per owned list those of its entity (SPEC.md §7.14.8).
    pub invariants: Vec<(String, Span)>,
    /// A level of an entity (SPEC.md §7.14.10): its actions are named by
    /// the aggregate action they come from, its own dimensions are reported
    /// on the owner, and it has no dead actions.
    pub level: bool,
}

/// A Core program plus, for each aggregate, its source locations.
#[derive(Debug, Clone, Default)]
pub struct Elaborated {
    pub program: Program,
    /// The shapes, in path order (SPEC.md §7.18): not part of Core; the
    /// run form lists them after the values.
    pub shapes: Vec<ValueDecl>,
    /// The choices, in path order (SPEC.md §7.29.8): the run form lists
    /// them.
    pub choices: Vec<ChoiceDecl>,
    pub sources: Vec<AggregateSource>,
    /// For each of `program.levels`, its source locations.
    pub level_sources: Vec<AggregateSource>,
}

/// A declared value or aggregate, by name.
pub(crate) type Declared<'a> = HashMap<&'a str, (&'a str, &'a Decl)>;

/// Elaborates a program into Core (SPEC.md §11). Only defined for programs
/// the front end accepted: it panics on names that do not resolve.
pub fn elaborate(files: &[File<'_>]) -> Elaborated {
    // A combination is a value with the fields of its sides (SPEC.md
    // §7.31.6).
    let expanded = crate::combination::expand(files);
    let files = &expanded.files(files)[..];
    // A value with type parameters is the values made from it (SPEC.md
    // §7.49.6).
    let instances = crate::expand(files, crate::standard::load(), false);
    let expanded_files = &instances.files(files)[..];
    let mut out = elaborate_expanded(expanded_files);
    name_nested_conditions(&mut out.program, files);
    out
}

/// The conditions on data in the levels' loops over a target's own lists
/// (SPEC.md §7.56) get the names the run form gives them: the loop's
/// number and the argument that holds the condition's values, so that the
/// Lean reference finds every step of the run form in the level (PLAN.md
/// E7c).
fn name_nested_conditions(program: &mut Program, files: &[File<'_>]) {
    fn has(body: &[Stmt]) -> bool {
        body.iter().any(|s| match s {
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let mut cond = cond.clone();
                matches!(data_atom(&mut cond), Some(TagExpr::Data(usize::MAX, _)))
                    || has(then)
                    || has(otherwise)
            }
            Stmt::ForEach { body, .. } => has(body),
            _ => false,
        })
    }
    if !program
        .levels
        .iter()
        .any(|l| l.actions.iter().any(|a| has(&a.body)))
    {
        return;
    }
    let run = crate::run::elaborate(files);
    let named: HashMap<(String, usize), TagExpr> = run
        .aggregates
        .iter()
        .flat_map(|a| {
            a.actions.iter().flat_map(move |act| {
                act.nested_conditions.iter().map(move |(at, atom)| {
                    let TagExpr::Data(_, code) = crate::levels::nested_condition(*at) else {
                        unreachable!("a data atom")
                    };
                    ((format!("{}.{}", a.name, act.name), code), atom.clone())
                })
            })
        })
        .collect();
    fn rename(body: &mut [Stmt], action: &str, named: &HashMap<(String, usize), TagExpr>) {
        for stmt in body {
            match stmt {
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    if let Some(data) = data_atom(cond)
                        && let TagExpr::Data(usize::MAX, code) = data
                        && let Some(atom) = named.get(&(action.to_string(), *code))
                    {
                        *data = atom.clone();
                    }
                    rename(then, action, named);
                    rename(otherwise, action, named);
                }
                Stmt::ForEach { body, .. } => rename(body, action, named),
                _ => {}
            }
        }
    }
    for level in &mut program.levels {
        for action in &mut level.actions {
            let name = action.name.clone();
            rename(&mut action.body, &name, &named);
        }
    }
}

/// `elaborate` of files whose combinations and values made from values
/// with type parameters are there already.
pub(crate) fn elaborate_expanded(files: &[File<'_>]) -> Elaborated {
    let declared: Declared<'_> = files
        .iter()
        .filter_map(|f| Some((f.path, f.syntax.decl.as_ref()?)))
        .filter_map(|(path, d)| d.name.as_ref().map(|n| (n.text.as_str(), (path, d))))
        .collect();
    let mut out = Elaborated::default();
    for file in files {
        let Some(decl) = &file.syntax.decl else {
            continue;
        };
        let name = decl.name.as_ref().expect("accepted program").text.clone();
        // A refinement is not part of Core (SPEC.md §7.23.6), and neither
        // is a value with type parameters (§7.49.6).
        if decl.refines.is_some() || !decl.type_parameters.is_empty() {
            continue;
        }
        if !decl.cases.is_empty() {
            let cases = decl.cases.iter().map(|c| ty(&declared, c)).collect();
            out.choices.push(ChoiceDecl { name, cases });
            continue;
        }
        // A `state` is part of the aggregates and entities that use it
        // (SPEC.md §7.1).
        if decl.kind == DeclKind::State {
            continue;
        }
        let fields = fields(&declared, &decl.fields);
        match decl.kind {
            DeclKind::State => {}
            DeclKind::Value => out.program.values.push(ValueDecl { name, fields }),
            DeclKind::Shape => out.shapes.push(ValueDecl { name, fields }),
            DeclKind::Entity => out.program.entities.push(EntityDecl {
                name,
                key: decl
                    .fields
                    .iter()
                    .position(|f| f.identity.is_some())
                    .expect("accepted program"),
                fields,
                dims: dimensions(&declared, decl),
                starts: start_states(decl),
            }),
            DeclKind::Aggregate => {
                // The aggregate's actions, in action (file path) order (§7.12.8).
                let actions: Vec<(&str, &AstAction)> = files
                    .iter()
                    .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
                    .filter(|(_, a)| a.aggregate.text == name)
                    .collect();
                let (aggregate, source) =
                    aggregate(&declared, file.path, name, fields, decl, &actions);
                out.program.aggregates.push(aggregate);
                out.sources.push(source);
            }
        }
    }
    for (level, source) in crate::levels::levels(&declared, files) {
        out.program.levels.push(level);
        out.level_sources.push(source);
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
            Some((DeclKind::State, _)) => panic!("a state as a type in an accepted program"),
            // A reference holds the identity of its aggregate, as its type
            // (SPEC.md §7.33.2, §7.36).
            Some((DeclKind::Aggregate, d)) => {
                match d.fields.iter().find(|f| f.identity.is_some()) {
                    Some(field) => ty(declared, &field.ty),
                    None => panic!("an aggregate without an identity in an accepted program"),
                }
            }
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

/// Resolves the names of one aggregate to Core indices.
pub(crate) struct Names<'a> {
    pub(crate) dims: &'a [Dimension],
    pub(crate) lists: &'a [OwnedList],
}

impl Names<'_> {
    pub(crate) fn dim(&self, name: &str) -> usize {
        position(self.dims.iter().map(|d| &d.name), name)
    }

    pub(crate) fn state(dims: &[Dimension], dim: usize, name: &str) -> usize {
        position(dims[dim].states.iter().map(|s| &s.name), name)
    }

    pub(crate) fn list(&self, name: &str) -> usize {
        position(self.lists.iter().map(|l| &l.name), name)
    }

    pub(crate) fn mv(dims: &[Dimension], m: &entia_syntax::ast::Move) -> Move {
        let dim = position(dims.iter().map(|d| &d.name), &m.dimension.text);
        Move {
            dim,
            sources: m
                .sources
                .iter()
                .map(|s| Self::state(dims, dim, &s.text))
                .collect(),
            target: Self::state(dims, dim, &m.target.text),
        }
    }

    /// `implies` becomes `Or (Not a) b`, `no` becomes `Not (Any ..)`
    /// (SPEC.md §11). `line` is the list a `for each` runs over.
    pub(crate) fn expr(&self, e: &Expr, line: Option<usize>) -> TagExpr {
        self.expr_in(
            e,
            line.map(|l| LoopEntity {
                dims: &self.lists[l].dims,
                lists: &self.lists[l].lists,
            }),
        )
    }

    /// `expr` with the loop's entity given by its dimensions: the entity
    /// of a list of an entity too (SPEC.md §7.14.10).
    pub(crate) fn expr_in(&self, e: &Expr, line: Option<LoopEntity<'_>>) -> TagExpr {
        let go = |e: &Expr| Box::new(self.expr_in(e, line));
        let states = |dims: &[Dimension], d: usize, states: &[entia_syntax::ast::Name]| {
            states
                .iter()
                .map(|s| Self::state(dims, d, &s.text))
                .collect()
        };
        match e {
            Expr::Is {
                dimension,
                states: s,
            } => {
                let d = self.dim(&dimension.text);
                TagExpr::Is(d, states(self.dims, d, s))
            }
            // `line.parcels |> all(..)`: the loop entity's own list (SPEC.md
            // §7.14.10); the front end allows it only there.
            Expr::Quant {
                quantifier,
                owner: Some(_),
                list,
                dimension,
                states: s,
            } => {
                let entity = line.expect("loop line resolved");
                let l = position(entity.lists.iter().map(|(n, _)| n), &list.text);
                let dims = &entity.lists[l].1;
                let d = position(dims.iter().map(|d| &d.name), &dimension.text);
                let s = states(dims, d, s);
                match quantifier {
                    Quantifier::All => TagExpr::Sub(true, l, d, s),
                    Quantifier::Any => TagExpr::Sub(false, l, d, s),
                    Quantifier::No => TagExpr::Not(Box::new(TagExpr::Sub(false, l, d, s))),
                }
            }
            Expr::Quant {
                quantifier,
                list,
                dimension,
                states: s,
                ..
            } => {
                let l = self.list(&list.text);
                let dims = &self.lists[l].dims;
                let d = position(dims.iter().map(|d| &d.name), &dimension.text);
                let s = states(dims, d, s);
                match quantifier {
                    Quantifier::All => TagExpr::All(l, d, s),
                    Quantifier::Any => TagExpr::Any(l, d, s),
                    Quantifier::No => TagExpr::Not(Box::new(TagExpr::Any(l, d, s))),
                }
            }
            Expr::LineIs {
                dimension,
                states: s,
                ..
            } => {
                let dims = line.expect("loop line resolved").dims;
                let d = position(dims.iter().map(|d| &d.name), &dimension.text);
                TagExpr::Line(d, states(dims, d, s))
            }
            Expr::Literal(b) => TagExpr::Lit(*b),
            // Reported before lowering (SPEC.md §7.7).
            Expr::Data(_) => unreachable!("a rule on data reaches the state checker"),
            Expr::Not(a) => TagExpr::Not(go(a)),
            Expr::And(a, b) => TagExpr::And(go(a), go(b)),
            Expr::Or(a, b) => TagExpr::Or(go(a), go(b)),
            Expr::Implies(a, b) => TagExpr::Or(Box::new(TagExpr::Not(go(a))), go(b)),
        }
    }

    /// A body in Core. Field edits that do not change tags are left out;
    /// `line` is the list of the enclosing `for each`.
    fn body(
        &self,
        body: &[AstStmt],
        line: Option<usize>,
        calls: &HashMap<&str, usize>,
    ) -> Vec<Stmt> {
        let mut out = Vec::new();
        for stmt in body {
            match &stmt.kind {
                StmtKind::Move(m) => out.push(Stmt::Move(Self::mv(self.dims, m))),
                StmtKind::Edit(FieldEdit::Assign { .. } | FieldEdit::Compute { .. })
                | StmtKind::Let { .. } => {}
                StmtKind::Edit(FieldEdit::List {
                    field, operation, ..
                }) => {
                    if let Some(l) = self.lists.iter().position(|l| l.name == field.text) {
                        out.push(if operation.text == "append" {
                            Stmt::Append(l)
                        } else {
                            Stmt::Remove(l)
                        });
                    }
                }
                StmtKind::Call(c) => out.push(Stmt::Call(calls[c.name.text.as_str()])),
                StmtKind::Line { list, change, .. } => {
                    let l = self.list(&list.text);
                    out.push(match change {
                        LineChange::Move(m) => {
                            let m = Self::mv(&self.lists[l].dims, m);
                            Stmt::Line {
                                list: l,
                                dim: m.dim,
                                sources: m.sources,
                                target: m.target,
                            }
                        }
                        // A change further down needs the entity to exist;
                        // its own level sees the rest (SPEC.md §7.14.10).
                        LineChange::Assign { .. }
                        | LineChange::Compute { .. }
                        | LineChange::List { .. }
                        | LineChange::Nested { .. }
                        | LineChange::Drop { .. } => Stmt::Touch(l),
                    });
                }
                StmtKind::Each { change, .. } => {
                    if let (LineChange::Move(m), Some(l)) = (change, line) {
                        out.push(Stmt::Move(Self::mv(&self.lists[l].dims, m)));
                    }
                }
                // A `for each` over a list of the loop's entity changes
                // nothing this level counts (SPEC.md §7.14.10).
                StmtKind::ForEach(each) if each.owner.is_some() => {}
                StmtKind::ForEach(each) => {
                    let l = self.list(&each.list.text);
                    let mut body = self.body(&each.body, Some(l), calls);
                    number_data(&mut body, &mut 0);
                    out.push(Stmt::ForEach { list: l, body });
                }
                // A condition on data of the loop's entity: it may hold for
                // some entities and not for others (SPEC.md §7.56); numbered
                // once the loop is done.
                // The entity takes `then` where the condition may hold and
                // `else` where it may fail; where both may, its data
                // decides (SPEC.md §7.7.1).
                StmtKind::If(i) if i.data().is_some() && line.is_some() => out.push(Stmt::If {
                    cond: either_way(
                        self.expr(&entia_syntax::ast::may_hold(&i.reading), line),
                        self.expr(&entia_syntax::ast::may_fail(&i.reading), line),
                        TagExpr::Data(line.unwrap_or(0), 0),
                    ),
                    then: self.body(&i.then, line, calls),
                    otherwise: self.body(&i.otherwise, line, calls),
                }),
                StmtKind::If(i) => out.push(Stmt::If {
                    cond: self.expr(&i.reading, line),
                    then: self.body(&i.then, line, calls),
                    otherwise: self.body(&i.otherwise, line, calls),
                }),
            }
        }
        out
    }
}

/// A condition with data as the model checker reads it (SPEC.md
/// §7.7.1): `then` where `holds` may be true, `else` where `fails` may be,
/// and where both may, as `unknown` says.
pub(crate) fn either_way(holds: TagExpr, fails: TagExpr, unknown: TagExpr) -> TagExpr {
    match (holds, fails) {
        (TagExpr::Lit(true), TagExpr::Lit(true)) => unknown,
        (holds, TagExpr::Lit(true)) => TagExpr::And(Box::new(holds), Box::new(unknown)),
        (holds, fails) => TagExpr::And(
            Box::new(holds),
            Box::new(TagExpr::Or(
                Box::new(TagExpr::Not(Box::new(fails))),
                Box::new(unknown),
            )),
        ),
    }
}

/// The `Data` atom of a condition read by [`either_way`].
pub(crate) fn data_atom(cond: &mut TagExpr) -> Option<&mut TagExpr> {
    match cond {
        TagExpr::Data(..) => Some(cond),
        TagExpr::Not(a) => data_atom(a),
        TagExpr::And(a, b) | TagExpr::Or(a, b) => match data_atom(a) {
            Some(d) => Some(d),
            None => data_atom(b),
        },
        _ => None,
    }
}

/// Numbers the conditions on data of a `for each` body in the order
/// written, from `next` (SPEC.md §7.56).
fn number_data(body: &mut [Stmt], next: &mut usize) {
    for stmt in body {
        if let Stmt::If {
            cond,
            then,
            otherwise,
        } = stmt
        {
            if let Some(TagExpr::Data(_, k)) = data_atom(cond) {
                *k = *next;
                *next += 1;
            }
            number_data(then, next);
            number_data(otherwise, next);
        }
    }
}

/// The bodies an action has with each condition on data taken one way or
/// the other: one body when it has none.
pub(crate) fn data_variants(body: &[AstStmt]) -> Vec<Vec<AstStmt>> {
    let mut out: Vec<Vec<AstStmt>> = vec![Vec::new()];
    for stmt in body {
        let ways: Vec<AstStmt> = match &stmt.kind {
            StmtKind::If(i) if i.data().is_some() => {
                // Each branch is a way of its own, taken where the
                // condition may hold (`then`) or may fail (`else`) for some
                // values of its parts on data (SPEC.md §7.7.1); elsewhere
                // the way changes nothing.
                let mut ways = Vec::new();
                let readings = [
                    entia_syntax::ast::may_hold(&i.reading),
                    entia_syntax::ast::may_fail(&i.reading),
                ];
                for (branch, reading) in [&i.then, &i.otherwise].into_iter().zip(readings) {
                    for variant in data_variants(branch) {
                        let mut then = stmt.clone();
                        if let StmtKind::If(w) = &mut then.kind {
                            w.cond = entia_syntax::ast::ValueExpr {
                                kind: entia_syntax::ast::ValueExprKind::Bool(true),
                                span: w.cond.span,
                            };
                            w.reading = reading.clone();
                            w.then = variant;
                            w.otherwise = Vec::new();
                        }
                        ways.push(then);
                    }
                }
                ways
            }
            StmtKind::If(i) => {
                let thens = data_variants(&i.then);
                let elses = data_variants(&i.otherwise);
                let mut ways = Vec::new();
                for t in &thens {
                    for e in &elses {
                        let mut way = stmt.clone();
                        if let StmtKind::If(w) = &mut way.kind {
                            w.then = t.clone();
                            w.otherwise = e.clone();
                        }
                        ways.push(way);
                    }
                }
                ways
            }
            _ => vec![stmt.clone()],
        };
        out = out
            .iter()
            .flat_map(|before| {
                ways.iter().map(move |way| {
                    let mut next = before.clone();
                    next.push(way.clone());
                    next
                })
            })
            .collect();
    }
    out
}

/// Whether a tag expression has a quantifier (SPEC.md §7.14.5).
pub(crate) fn reads_lists(e: &Expr) -> bool {
    e.leaves().iter().any(|l| matches!(l, Expr::Quant { .. }))
}

/// The number of the loop over the owned lists at `path` from the
/// aggregate (SPEC.md §7.12.13, Lean `loopPaths`): the aggregate's
/// owned lists are loops 0 to n-1 (`top`); then, per owned list of the
/// aggregate in order, every path of owned lists below its entity, a list
/// before the lists of its entity. One numbering at every depth;
/// `children` gives an entity's owned lists' entities in order.
pub(crate) fn loop_number<E: Copy>(
    top: &[E],
    children: &dyn Fn(E) -> Vec<E>,
    path: &[usize],
) -> usize {
    // How many paths there are below an entity.
    fn below<E: Copy>(children: &dyn Fn(E) -> Vec<E>, e: E) -> usize {
        children(e)
            .into_iter()
            .map(|c| 1 + below(children, c))
            .sum()
    }
    // The position of `path` among the paths below `e`.
    fn within<E: Copy>(children: &dyn Fn(E) -> Vec<E>, e: E, path: &[usize]) -> usize {
        let kids = children(e);
        let (i, rest) = path.split_first().expect("a path below the entity");
        let before: usize = kids[..*i].iter().map(|c| 1 + below(children, *c)).sum();
        match rest.is_empty() {
            true => before,
            false => before + 1 + within(children, kids[*i], rest),
        }
    }
    match path {
        [o] => *o,
        [o, rest @ ..] => {
            top.len()
                + top[..*o].iter().map(|e| below(children, *e)).sum::<usize>()
                + within(children, top[*o], rest)
        }
        [] => unreachable!("a loop is over a list"),
    }
}

pub(crate) fn position<'n>(mut names: impl Iterator<Item = &'n String>, name: &str) -> usize {
    names
        .position(|n| n == name)
        .unwrap_or_else(|| panic!("unresolved name `{name}` in an accepted program"))
}

fn aggregate(
    declared: &Declared<'_>,
    path: &str,
    name: String,
    fields: Vec<Field>,
    decl: &Decl,
    actions: &[(&str, &AstAction)],
) -> (AggregateDecl, AggregateSource) {
    let dims = dimensions(declared, decl);
    // Owned lists, in field order (SPEC.md §7.14.1).
    let owned: Vec<(&AstField, &str, &Decl)> = decl
        .fields
        .iter()
        .filter_map(|f| {
            let (file, line) = line_type(f, |n| declared.get(n).copied())?;
            Some((f, file, line))
        })
        .collect();
    let lists: Vec<OwnedList> = owned
        .iter()
        .map(|(f, _, line)| OwnedList {
            name: f.name.text.clone(),
            entity: line.name.as_ref().expect("declared").text.clone(),
            dims: dimensions(declared, line),
            starts: start_states(line),
            lists: sub_lists(declared, line),
        })
        .collect();
    let names = Names {
        dims: &dims,
        lists: &lists,
    };
    let mut creates = Vec::new();
    let mut other_creates = Vec::new();
    let mut core_actions = Vec::new();
    let mut extra = Vec::new();
    let mut action_spans = Vec::new();
    // Calls name change actions by their position in `actions` (Core).
    let position: HashMap<&str, usize> = actions
        .iter()
        .filter(|(_, a)| a.kind != ActionKind::New)
        .enumerate()
        .map(|(k, (_, a))| (a.name.text.as_str(), k))
        .collect();
    for (path, a) in actions {
        let guard = a
            .guard()
            .map_or(TagExpr::Lit(true), |g| names.expr(&g, None));
        match a.kind {
            // Each return of a constructor is a start (SPEC.md §7.57); the
            // returns after the first come after every constructor's first,
            // as in the run form.
            ActionKind::New => {
                for (k, one) in a.returns().iter().enumerate() {
                    let mut start = vec![0; dims.len()];
                    for s in &one.starts {
                        let d = names.dim(&s.dimension.text);
                        start[d] = Names::state(&dims, d, &s.state.text);
                    }
                    let create = Create {
                        name: a.name.text.clone(),
                        start,
                    };
                    match k {
                        0 => creates.push(create),
                        _ => other_creates.push(create),
                    }
                }
            }
            ActionKind::Change | ActionKind::Delete => {
                // A condition on data may be either way: each way is an
                // action of its own for the checker, under the same name
                // (SPEC.md §7.12.11). Its rules on data are left out, so
                // it may run whenever its rules on the states hold.
                let mut variants = data_variants(&a.body).into_iter();
                let first = variants.next().unwrap_or_default();
                core_actions.push(Action {
                    name: a.name.text.clone(),
                    delete: a.kind == ActionKind::Delete,
                    private: a.private.is_some(),
                    guard: guard.clone(),
                    body: names.body(&first, None, &position),
                });
                action_spans.push((path.to_string(), a.name.span));
                for body in variants {
                    extra.push((
                        Action {
                            name: a.name.text.clone(),
                            delete: a.kind == ActionKind::Delete,
                            private: a.private.is_some(),
                            guard: guard.clone(),
                            body: names.body(&body, None, &position),
                        },
                        (path.to_string(), a.name.span),
                    ));
                }
            }
        }
    }
    creates.extend(other_creates);
    // Without constructors an aggregate starts in the first `start` state
    // of every dimension (SPEC.md §7.6); Core's default is the first state.
    let firsts: Vec<usize> = decl
        .dimensions
        .iter()
        .map(|d| d.states.iter().position(|s| s.start.is_some()).unwrap_or(0))
        .collect();
    if creates.is_empty() && firsts.iter().any(|&k| k != 0) {
        creates.push(Create {
            name: String::new(),
            start: firsts,
        });
    }
    // After every declared action, so that calls keep their positions.
    for (action, span) in extra {
        core_actions.push(action);
        action_spans.push(span);
    }
    // An invariant that reads data is proved, not model-checked (SPEC.md
    // §7.7, §7.44).
    let mut invariants: Vec<Invariant> = decl
        .invariants
        .iter()
        .filter(|i| !i.reads_data())
        .map(|i| Invariant {
            name: i.name.text.clone(),
            expr: names.expr(&i.reading, None),
        })
        .collect();
    let mut invariant_spans: Vec<(String, Span)> = decl
        .invariants
        .iter()
        .filter(|i| !i.reads_data())
        .map(|i| (path.to_string(), i.name.span))
        .collect();
    // An invariant inside an entity holds for every entity of every list
    // of it (SPEC.md §7.14.8).
    for (l, (field, file, entity)) in owned.iter().enumerate() {
        let own = Names {
            dims: &lists[l].dims,
            lists: &[],
        };
        // One that reads the entity's own lists is checked on its level
        // (SPEC.md §7.14.10).
        for i in entity
            .invariants
            .iter()
            .filter(|i| !i.reads_data() && !reads_lists(&i.reading))
        {
            invariants.push(Invariant {
                name: format!("{}.{}", field.name.text, i.name.text),
                expr: TagExpr::Each(l, Box::new(own.expr(&i.reading, None))),
            });
            invariant_spans.push((file.to_string(), i.name.span));
        }
    }
    let state_spans = |file: &str, d: &Decl| -> Vec<(String, Vec<Span>)> {
        d.dimensions
            .iter()
            .map(|d| {
                (
                    d.from.clone().unwrap_or_else(|| file.to_string()),
                    d.states.iter().map(|s| s.name.span).collect(),
                )
            })
            .collect()
    };
    let source = AggregateSource {
        file: path.to_string(),
        states: state_spans(path, decl),
        line_states: owned
            .iter()
            .map(|(_, file, line)| state_spans(file, line))
            .collect(),
        actions: action_spans,
        invariants: invariant_spans,
        level: false,
    };
    let aggregate = AggregateDecl {
        name,
        fields,
        dims,
        lists,
        creates,
        actions: core_actions,
        invariants,
    };
    (aggregate, source)
}
