//! The run form of a checked program (SPEC.md §11.3): its declarations and
//! every body, typed, with called actions and operators in place. The state
//! checker, the prover, the code generator (`entia_codegen`) and the Lean
//! reference all read this form.

use crate::File;
use crate::core::{self, Dimension, EntityDecl, Field, Ty, ValueDecl};
use entia_diagnostics::{Span, written};
use serde::Serialize;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Aggregate {
    pub name: String,
    pub fields: Vec<Field>,
    /// The field declared as the aggregate's identity, as an index into
    /// `fields` (SPEC.md §7.33.1, §7.36).
    pub key: usize,
    pub dims: Vec<Dimension>,
    /// The owned lists, as indices into `fields`.
    pub lists: Vec<usize>,
}

/// The types inside a value, a choice, an entity or an aggregate, with their
/// refinements: what a value from outside is checked against (SPEC.md
/// §7.37.1).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct Members {
    pub name: String,
    /// Of its fields; of a choice, of its cases.
    pub fields: Vec<Ty>,
    /// Per dimension, per state, of its fields.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub states: Vec<Vec<Vec<Ty>>>,
}

/// The fields of an aggregate or an entity and of each state of each of
/// its dimensions, with their refinements; `None` for a type the checker
/// gives none (the run form's type is then used). Only checking a value an
/// operation gives reads them (SPEC.md §7.37).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RefinedShape {
    pub fields: Vec<Option<Ty>>,
    /// Per dimension, per state, its fields.
    pub states: Vec<Vec<Vec<Option<Ty>>>>,
}

/// The arithmetic operators (SPEC.md §7.17.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
}

/// The order operators (SPEC.md §7.17.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum OrderOp {
    Lt,
    Le,
    Gt,
    Ge,
}

/// Where an operator is written, by its place among the sites of the body
/// it is in; none for one the compiler adds. It says where a computation is
/// that always fails (SPEC.md §7.62), and nothing of what is computed: two
/// expressions are equal wherever they are written.
#[derive(Debug, Clone, Copy, Default)]
pub struct Written(pub Option<usize>);

impl PartialEq for Written {
    fn eq(&self, _: &Written) -> bool {
        true
    }
}

impl Eq for Written {}

/// Where the parts of a value, or the arguments of a call, are written, each
/// by its place among the sites of the body it is in, in the order the
/// expression has them; nothing for what the compiler adds. An error points at
/// the part that breaks a rule (SPEC.md §10.4). As [`Written`] it says nothing
/// of what is computed.
#[derive(Debug, Clone, Default)]
pub struct Places(pub Vec<usize>);

impl PartialEq for Places {
    fn eq(&self, _: &Places) -> bool {
        true
    }
}

impl Eq for Places {}

/// An expression as the only thing its variant has: not where it is written.
fn alone<S: serde::Serializer>(of: &Expr, _: &Places, to: S) -> Result<S::Ok, S::Error> {
    of.serialize(to)
}

/// An expression as the checker typed it (SPEC.md §7.17.5, §11.3): every
/// literal has its type, a value given for an option is wrapped in `Some`,
/// and names are indices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Expr {
    Bool(bool),
    Int(i64),
    /// A `String`, `Date` or `Instant`, as its text.
    Text(String),
    /// A `Decimal`, with the digits as written.
    Dec(String),
    /// `none` of an `Option<of>`.
    None {
        of: Ty,
    },
    Some(Box<Expr>),
    List {
        element: Ty,
        items: Vec<Expr>,
        /// Where each is written.
        #[serde(skip)]
        written: Places,
    },
    /// A new value: its fields in declaration order.
    Record {
        value: usize,
        fields: Vec<Expr>,
        /// Where each is written.
        #[serde(skip)]
        written: Places,
    },
    /// A copy of the value `base` (of the value type `value`) with fields
    /// replaced.
    With {
        base: Box<Expr>,
        value: usize,
        fields: Vec<(usize, Expr)>,
        /// Where each is written, and then `base`.
        #[serde(skip)]
        written: Places,
    },
    /// The fields `fields` of `of`, in this order, as the shape `shape`
    /// (an index into the values, where the shapes follow the values):
    /// what a function with a shape parameter receives (SPEC.md §7.18).
    Shape {
        of: Box<Expr>,
        shape: usize,
        fields: Vec<usize>,
    },
    /// `of`, marked as the place `site` of its function or invariant: a
    /// `Name { }`, a `with { }` or a call, where something is proved
    /// (SPEC.md §7.19.3). It means what `of` means.
    At {
        site: usize,
        of: Box<Expr>,
    },
    /// A field of a value of the value type `value`.
    Field {
        of: Box<Expr>,
        value: usize,
        field: usize,
    },
    Param(usize),
    Let(usize),
    Call {
        function: usize,
        args: Vec<Expr>,
        /// Where each is written.
        #[serde(skip)]
        written: Places,
    },
    Neg {
        dec: bool,
        of: Box<Expr>,
        #[serde(skip)]
        written: Written,
    },
    Arith {
        op: ArithOp,
        dec: bool,
        left: Box<Expr>,
        right: Box<Expr>,
        #[serde(skip)]
        written: Written,
    },
    Order {
        op: OrderOp,
        dec: bool,
        left: Box<Expr>,
        right: Box<Expr>,
        #[serde(skip)]
        written: Written,
    },
    Equal {
        ty: Ty,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Not(Box<Expr>),
    /// The number of characters of a text (SPEC.md §7.23.7).
    Length(Box<Expr>),
    /// The text without the white space at its start and end (SPEC.md
    /// §7.23.8).
    Trim(Box<Expr>),
    /// How many items a list has (SPEC.md §7.40.1).
    ListCount(Box<Expr>),
    /// The item of the list `of` at `position`, the first at 0 (SPEC.md
    /// §7.40.2). Called only where the position is proved to be from 0 to
    /// the count less one.
    ListAt {
        element: Ty,
        of: Box<Expr>,
        position: Box<Expr>,
        /// Where the list and the position are written.
        #[serde(skip)]
        written: Places,
    },
    /// The list `of` with `item` after its items (SPEC.md §7.40.3).
    ListAppend {
        element: Ty,
        of: Box<Expr>,
        item: Box<Expr>,
        /// Where the item is written.
        #[serde(skip)]
        written: Places,
    },
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    /// `remainder(a, b)` (SPEC.md §7.26.7): the `r` with `0 <= r < b` such
    /// that `a - r` is a multiple of `b`. Called only with `b > 0`. With where
    /// the two are written.
    Remainder(Box<Expr>, Box<Expr>, #[serde(skip)] Places),
    /// `a < b` on two texts, dates or instants, the type `of` (SPEC.md
    /// §7.17.7).
    TextBefore {
        of: Ty,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// `isInt(text)` (SPEC.md §7.27.2): whether the text says a whole
    /// number.
    IsInt(Box<Expr>),
    /// `toInt(text)` (SPEC.md §7.27.2): the whole number the text says.
    /// Called only where `isInt(text)` is proved. With where the text is
    /// written.
    #[serde(serialize_with = "alone")]
    ToInt(Box<Expr>, Places),
    /// A text with expressions inside (SPEC.md §7.30.3): the parts, each a
    /// `String`, an `Int` or a `Bool`, as text one after the other.
    Join(Vec<Expr>),
    /// `name is none` (SPEC.md §7.27.3): whether the option holds nothing.
    IsNone(Box<Expr>),
    /// Whether no two entities of one type in the aggregate or entity `of`,
    /// at any depth, have the same identity (SPEC.md §7.14.1). Only needs
    /// ask it.
    Distinct {
        entity: String,
        of: Box<Expr>,
    },
    /// What the option holds, where a test told that it holds something
    /// (SPEC.md §7.27.4).
    Held(Box<Expr>),
    /// `option else fallback` (SPEC.md §7.27.8): what `of` holds, or
    /// `otherwise` when it holds nothing. With `keep`, both are options
    /// and the result is `of` itself when it holds something.
    Else {
        of: Box<Expr>,
        otherwise: Box<Expr>,
        keep: bool,
    },
    /// A field of an aggregate in a command (SPEC.md §7.28.2),
    /// by the aggregate's name and the field's index among its fields.
    AggregateField {
        of: Box<Expr>,
        aggregate: String,
        field: usize,
    },
    /// A field of an entity (SPEC.md §7.45.8), by the entity's name and
    /// the field's index among its fields.
    EntityField {
        of: Box<Expr>,
        entity: String,
        field: usize,
    },
    /// The index of the state the dimension `dim` of the entity `of` is
    /// in (SPEC.md §7.45.9). Proof steps and the values of a loop
    /// (§7.12.13) have it.
    EntityState {
        of: Box<Expr>,
        entity: String,
        dim: usize,
    },
    /// The entity `of` with the fields `fields` set (SPEC.md §7.45.9).
    /// Only proof steps have it.
    EntityWith {
        of: Box<Expr>,
        entity: String,
        fields: Vec<(usize, Expr)>,
        /// Where each is written.
        #[serde(skip)]
        written: Places,
    },
    /// The position, from 0, of the first item of the list `of` (its items
    /// of type `element`) that is `key`, or, with `field`, of the first
    /// entity whose identity `key` is, `field` being the identity among its
    /// fields; -1 when there is none (SPEC.md §7.45.9). Only proof steps
    /// and the rules of drops (SPEC.md §7.25.2) have it.
    ListFind {
        of: Box<Expr>,
        element: Ty,
        field: Option<usize>,
        key: Box<Expr>,
    },
    /// The list `of` with its item at `position` (from 0) made into
    /// `item`, which reads that item as parameter 0 and the parameters
    /// around it after it (SPEC.md §7.45.9). Only proof steps have it.
    ListUpdate {
        of: Box<Expr>,
        position: Box<Expr>,
        item: Box<Expr>,
    },
    /// The entity `of` with its dimension `dim` in the state `target`,
    /// whose fields hold `fields`, in order (SPEC.md §7.45.9). Only proof
    /// steps have it.
    EntityMove {
        of: Box<Expr>,
        entity: String,
        dim: usize,
        target: usize,
        fields: Vec<Expr>,
        /// Where the state is written, and each of its fields.
        #[serde(skip)]
        written: Places,
    },
    /// Field `index` of the state `state` that the dimension `dim` of the
    /// entity `of` is in; read only where it is known to be in that state
    /// (SPEC.md §7.12.12).
    StateField {
        of: Box<Expr>,
        entity: String,
        dim: usize,
        state: usize,
        index: usize,
    },
    /// A new aggregate or entity: its fields in declaration order, and per
    /// dimension the state it starts in (SPEC.md §7.25.1): a [`Expr::State`],
    /// or a choice between some.
    Entity {
        entity: String,
        fields: Vec<Expr>,
        start: Vec<Expr>,
        /// Where each field is written, then each state.
        #[serde(skip)]
        written: Places,
    },
    /// The state `state` of the dimension `dim` of `entity` with its fields.
    /// Only the `start` of an [`Expr::Entity`] has it.
    State {
        entity: String,
        dim: usize,
        state: usize,
        fields: Vec<Expr>,
        /// Where each field is written.
        #[serde(skip)]
        written: Places,
    },
    /// The list `of` without its item at `position` (from 0) (SPEC.md
    /// §7.45.9). Only proof steps have it.
    ListRemoveAt {
        of: Box<Expr>,
        position: Box<Expr>,
        /// Where it is written that it goes.
        #[serde(skip)]
        written: Places,
    },
    /// Every item of the list `of`, its items of type `from`, made into
    /// `item`, of type `to`, which reads the item as parameter 0 and nothing
    /// else: a list where a list of a wider type is expected (SPEC.md
    /// §7.63.4).
    ListMap {
        from: Ty,
        to: Ty,
        of: Box<Expr>,
        item: Box<Expr>,
    },
    /// Whether `item` is true for every item of the list `of`, its items of
    /// type `element`; `item` reads the item as parameter 0 and the
    /// parameters around it after it. What a step proves of the entities of
    /// an owned list at any depth (SPEC.md §7.45.3). Only proof steps have
    /// it.
    ListAll {
        element: Ty,
        of: Box<Expr>,
        item: Box<Expr>,
    },
    /// Whether `item` is true for all valid values of these types, which it reads
    /// as its first parameters, with the parameters around it after them: what
    /// is proved of a function that becomes one of another type (SPEC.md
    /// §7.63.7). Only what such a function `requires` has it.
    ForEvery {
        params: Vec<Ty>,
        item: Box<Expr>,
    },
    /// Works `of` out, once, and gives `item`, which reads it as parameter
    /// 0 and the parameters around it after it: what is written once and
    /// read twice, and what is read in another order than it is written
    /// (SPEC.md §7.17.2).
    Once {
        /// The type of `of`.
        ty: Ty,
        of: Box<Expr>,
        item: Box<Expr>,
    },
    /// `then` when `cond` is true, `otherwise` when it is false (SPEC.md
    /// §7.45.9). Proof steps and the values of a loop (§7.12.13) have it.
    Choose {
        cond: Box<Expr>,
        then: Box<Expr>,
        otherwise: Box<Expr>,
    },
    /// The choice `choice` holding `of` as its case `case` (SPEC.md
    /// §7.29.4).
    Case {
        choice: usize,
        case: usize,
        of: Box<Expr>,
    },
    /// Whether the choice `of`, of the choice type `choice`, is of its case
    /// `case` (SPEC.md §7.61.1).
    IsCase {
        choice: usize,
        case: usize,
        of: Box<Expr>,
    },
    /// What the choice `of` holds, where a test told that it holds its
    /// case `case` (SPEC.md §7.61.3).
    CaseOf {
        of: Box<Expr>,
        choice: usize,
        case: usize,
    },
}

/// The expressions directly inside `$of`, in one order for both forms.
macro_rules! children {
    ($of:expr, $iter:ident, $unbox:ident) => {
        match $of {
            Expr::Bool(_)
            | Expr::Int(_)
            | Expr::Text(_)
            | Expr::Dec(_)
            | Expr::None { .. }
            | Expr::Param(_)
            | Expr::Let(_) => Vec::new(),
            Expr::Some(of)
            | Expr::Shape { of, .. }
            | Expr::At { of, .. }
            | Expr::Field { of, .. }
            | Expr::Neg { of, .. }
            | Expr::Not(of)
            | Expr::Length(of)
            | Expr::Trim(of)
            | Expr::ListCount(of)
            | Expr::IsInt(of)
            | Expr::ToInt(of, _)
            | Expr::IsNone(of)
            | Expr::IsCase { of, .. }
            | Expr::Distinct { of, .. }
            | Expr::Held(of)
            | Expr::AggregateField { of, .. }
            | Expr::EntityField { of, .. }
            | Expr::EntityState { of, .. }
            | Expr::StateField { of, .. }
            | Expr::Case { of, .. }
            | Expr::ForEvery { item: of, .. }
            | Expr::CaseOf { of, .. } => vec![of.$unbox()],
            Expr::List { items, .. } | Expr::Record { fields: items, .. } | Expr::Join(items) => {
                items.$iter().collect()
            }
            Expr::Call { args, .. } => args.$iter().collect(),
            Expr::With { base, fields, .. } => std::iter::once(base.$unbox())
                .chain(fields.$iter().map(|(_, e)| e))
                .collect(),
            Expr::EntityMove { of, fields, .. } => {
                std::iter::once(of.$unbox()).chain(fields.$iter()).collect()
            }
            Expr::Entity { fields, start, .. } => fields.$iter().chain(start.$iter()).collect(),
            Expr::State { fields, .. } => fields.$iter().collect(),
            Expr::EntityWith { of, fields, .. } => std::iter::once(of.$unbox())
                .chain(fields.$iter().map(|(_, e)| e))
                .collect(),
            Expr::Arith { left, right, .. }
            | Expr::Order { left, right, .. }
            | Expr::TextBefore { left, right, .. }
            | Expr::Equal { left, right, .. }
            | Expr::And(left, right)
            | Expr::Or(left, right)
            | Expr::Implies(left, right)
            | Expr::Remainder(left, right, _) => vec![left.$unbox(), right.$unbox()],
            Expr::ListAt { of, position, .. } | Expr::ListRemoveAt { of, position, .. } => {
                vec![of.$unbox(), position.$unbox()]
            }
            Expr::ListAppend { of, item, .. }
            | Expr::ListMap { of, item, .. }
            | Expr::ListAll { of, item, .. }
            | Expr::Once { of, item, .. } => vec![of.$unbox(), item.$unbox()],
            Expr::Else { of, otherwise, .. } => vec![of.$unbox(), otherwise.$unbox()],
            Expr::ListFind { of, key, .. } => vec![of.$unbox(), key.$unbox()],
            Expr::ListUpdate { of, position, item } => {
                vec![of.$unbox(), position.$unbox(), item.$unbox()]
            }
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => vec![cond.$unbox(), then.$unbox(), otherwise.$unbox()],
        }
    };
}

impl Expr {
    /// The places it has itself, not those of what is in it.
    pub fn sites(&self) -> &[usize] {
        match self {
            Expr::At { site, .. } => std::slice::from_ref(site),
            Expr::List { written, .. }
            | Expr::Record { written, .. }
            | Expr::With { written, .. }
            | Expr::Call { written, .. }
            | Expr::ListAt { written, .. }
            | Expr::ListAppend { written, .. }
            | Expr::ListRemoveAt { written, .. }
            | Expr::Entity { written, .. }
            | Expr::EntityWith { written, .. }
            | Expr::EntityMove { written, .. }
            | Expr::State { written, .. }
            | Expr::Remainder(.., written)
            | Expr::ToInt(_, written) => &written.0,
            _ => &[],
        }
    }

    /// Makes every place in it, by its number, the one `by` places further on: it
    /// is put in a body whose places have others in front.
    pub(crate) fn move_sites(&mut self, by: usize) {
        let own = match self {
            Expr::At { site, .. } => std::slice::from_mut(site),
            Expr::List { written, .. }
            | Expr::Record { written, .. }
            | Expr::With { written, .. }
            | Expr::Call { written, .. }
            | Expr::ListAt { written, .. }
            | Expr::ListAppend { written, .. }
            | Expr::ListRemoveAt { written, .. }
            | Expr::Entity { written, .. }
            | Expr::EntityWith { written, .. }
            | Expr::EntityMove { written, .. }
            | Expr::State { written, .. }
            | Expr::Remainder(.., written)
            | Expr::ToInt(_, written) => &mut written.0,
            Expr::Neg { written, .. }
            | Expr::Arith { written, .. }
            | Expr::Order { written, .. } => written.0.as_mut_slice(),
            _ => &mut [],
        };
        for site in own {
            *site += by;
        }
        for part in self.children_mut() {
            part.move_sites(by);
        }
    }

    /// The states that one of the `start` of an [`Expr::Entity`] may be.
    pub(crate) fn states(&self) -> Vec<usize> {
        match self {
            Expr::State { state, .. } => vec![*state],
            Expr::At { of, .. } => of.states(),
            Expr::Choose {
                then, otherwise, ..
            } => {
                let mut all = then.states();
                for state in otherwise.states() {
                    if !all.contains(&state) {
                        all.push(state);
                    }
                }
                all
            }
            other => unreachable!("a start state: {other:?}"),
        }
    }

    /// The expressions directly inside this one.
    pub fn children(&self) -> Vec<&Expr> {
        children!(self, iter, as_ref)
    }

    pub fn children_mut(&mut self) -> Vec<&mut Expr> {
        children!(self, iter_mut, as_mut)
    }

    /// What `item` makes of `of`, of type `ty`, which it is given to read as
    /// often as it likes: `of` is worked out once. `item` gives an expression that reads
    /// no parameter but in what it is given.
    pub fn once(ty: &Ty, of: Expr, item: impl FnOnce(&Expr) -> Expr) -> Expr {
        if of.still() {
            return item(&of);
        }
        let item = item(&Expr::Param(0));
        match item.reads_of(0) {
            1 => item.substitute(&|_| of.clone(), &Expr::Let),
            _ => Expr::Once {
                ty: ty.erased(),
                of: Box::new(of),
                item: Box::new(item),
            },
        }
    }

    /// What `made` makes of `parts`, which it reads in this order, each
    /// once; with each is its place among them as they are written, and its
    /// type. In that order they are worked out. `made` gives an expression that reads
    /// no parameter but in what it is given.
    pub fn in_turn<K: Ord>(
        parts: Vec<(K, Ty, Expr)>,
        made: impl FnOnce(Vec<Expr>) -> Expr,
    ) -> Expr {
        if turns(&parts).is_sorted() {
            return made(parts.into_iter().map(|(.., e)| e).collect());
        }
        Expr::each_once(parts, made)
    }

    /// The same where `made` may read a part as often as it likes, and in any
    /// order.
    pub fn each_once<K: Ord>(
        parts: Vec<(K, Ty, Expr)>,
        made: impl FnOnce(Vec<Expr>) -> Expr,
    ) -> Expr {
        let turns = turns(&parts);
        let count = turns.len();
        let read = (parts.iter().enumerate()).map(|(k, (.., e))| {
            match turns.iter().position(|turn| *turn == k) {
                Some(turn) => Expr::Param(count - 1 - turn),
                None => e.map_params(&|p| p + count),
            }
        });
        let made = made(read.collect());
        (turns.iter().enumerate().rev()).fold(made, |item, (turn, k)| Expr::Once {
            ty: parts[*k].1.erased(),
            of: Box::new(parts[*k].2.map_params(&|p| p + turn)),
            item: Box::new(item),
        })
    }

    /// Whether nobody can tell how often this is worked out, and before or
    /// after what: it makes no aggregate and cannot fail.
    pub fn still(&self) -> bool {
        !matches!(
            self,
            Expr::Call { .. } | Expr::Arith { .. } | Expr::Neg { .. }
        ) && self.children().into_iter().all(Expr::still)
    }

    /// How often parameter `k` is read.
    fn reads_of(&self, k: usize) -> usize {
        match self {
            Expr::Param(p) => usize::from(*p == k),
            Expr::ListUpdate { of, position, item } => {
                of.reads_of(k) + position.reads_of(k) + item.reads_of(k + 1)
            }
            Expr::ListMap { of, item, .. }
            | Expr::ListAll { of, item, .. }
            | Expr::Once { of, item, .. } => of.reads_of(k) + item.reads_of(k + 1),
            Expr::ForEvery { params, item } => item.reads_of(k + params.len()),
            e => e.children().into_iter().map(|e| e.reads_of(k)).sum(),
        }
    }

    /// The expression with what is worked out once written wherever it is
    /// read: another order, and the same value.
    pub fn unfolded(&self) -> Expr {
        let mut e = match self {
            Expr::Once { of, item, .. } => {
                let read = |k: usize| match k {
                    0 => (**of).clone(),
                    k => Expr::Param(k - 1),
                };
                return item.substitute(&read, &Expr::Let).unfolded();
            }
            e => e.clone(),
        };
        for part in e.children_mut() {
            *part = part.unfolded();
        }
        e
    }

    /// The expression with every parameter `k` it reads made `f(k)`. In the
    /// `item` of `ListUpdate`, `ListMap`, `ListAll` and `Once`, parameter 0 is the item and the
    /// others are one place further on.
    pub fn map_params(&self, f: &dyn Fn(usize) -> usize) -> Expr {
        self.map_with(f, &|k| k)
    }

    /// The expression with every let slot `k` it reads made `f(k)`.
    pub fn map_lets(&self, f: &dyn Fn(usize) -> usize) -> Expr {
        self.map_with(&|k| k, f)
    }

    /// The expression with every parameter `k` it reads made `f(k)` and
    /// every let slot `k` made `l(k)`.
    fn map_with(&self, f: &dyn Fn(usize) -> usize, l: &dyn Fn(usize) -> usize) -> Expr {
        self.substitute(&|k| Expr::Param(f(k)), &|k| Expr::Let(l(k)))
    }

    /// The expression with every parameter `k` it reads made the expression
    /// `f(k)` and every let slot `k` the expression `l(k)`. In the `item`
    /// of those, parameter 0 stays the item, and `f(k)` and `l(k)`
    /// are read there with their parameters one place further on.
    pub fn substitute(&self, f: &dyn Fn(usize) -> Expr, l: &dyn Fn(usize) -> Expr) -> Expr {
        let at = |site: usize, of: Box<Expr>| Expr::At { site, of };
        self.rebuilt(f, l, &at)
    }

    /// The expression without the places in it: nothing is proved of it.
    pub fn without_places(&self) -> Expr {
        self.rebuilt(&Expr::Param, &Expr::Let, &|_, of| *of)
    }

    /// That `holds`, on parameter 0, is true of every `entity` of the list
    /// `list`.
    pub fn of_every_entity(list: Expr, entity: &str, holds: Expr) -> Expr {
        Expr::ListAll {
            element: Ty::EntityRef(entity.to_string()),
            of: Box::new(list),
            item: Box::new(holds),
        }
    }

    /// [`Self::substitute`], with every marked place made what `at` says.
    fn rebuilt(
        &self,
        f: &dyn Fn(usize) -> Expr,
        l: &dyn Fn(usize) -> Expr,
        at: &dyn Fn(usize, Box<Expr>) -> Expr,
    ) -> Expr {
        let m = |e: &Expr| Box::new(e.rebuilt(f, l, at));
        let all = |es: &[Expr]| es.iter().map(|e| e.rebuilt(f, l, at)).collect::<Vec<_>>();
        let pairs = |es: &[(usize, Expr)]| {
            es.iter()
                .map(|(k, e)| (*k, e.rebuilt(f, l, at)))
                .collect::<Vec<_>>()
        };
        let item = |e: &Expr| {
            let inner = |k: usize| {
                if k == 0 {
                    Expr::Param(0)
                } else {
                    f(k - 1).map_params(&|j| j + 1)
                }
            };
            let let_inner = |k: usize| l(k).map_params(&|j| j + 1);
            Box::new(e.rebuilt(&inner, &let_inner, at))
        };
        match self {
            Expr::Param(k) => f(*k),
            Expr::Bool(_) | Expr::Int(_) | Expr::Text(_) | Expr::Dec(_) | Expr::None { .. } => {
                self.clone()
            }
            Expr::Let(k) => l(*k),
            Expr::Some(e) => Expr::Some(m(e)),
            Expr::List {
                element,
                items,
                written,
            } => Expr::List {
                element: element.clone(),
                items: all(items),
                written: written.clone(),
            },
            Expr::Record {
                value,
                fields,
                written,
            } => Expr::Record {
                value: *value,
                fields: all(fields),
                written: written.clone(),
            },
            Expr::With {
                base,
                value,
                fields,
                written,
            } => Expr::With {
                base: m(base),
                value: *value,
                fields: pairs(fields),
                written: written.clone(),
            },
            Expr::Shape { of, shape, fields } => Expr::Shape {
                of: m(of),
                shape: *shape,
                fields: fields.clone(),
            },
            Expr::At { site, of } => at(*site, m(of)),
            Expr::Field { of, value, field } => Expr::Field {
                of: m(of),
                value: *value,
                field: *field,
            },
            Expr::Call {
                function,
                args,
                written,
            } => Expr::Call {
                function: *function,
                args: all(args),
                written: written.clone(),
            },
            Expr::Neg { dec, of, written } => Expr::Neg {
                dec: *dec,
                of: m(of),
                written: *written,
            },
            Expr::Arith {
                op,
                dec,
                left,
                right,
                written,
            } => Expr::Arith {
                op: *op,
                dec: *dec,
                left: m(left),
                right: m(right),
                written: *written,
            },
            Expr::Order {
                op,
                dec,
                left,
                right,
                written,
            } => Expr::Order {
                op: *op,
                dec: *dec,
                left: m(left),
                right: m(right),
                written: *written,
            },
            Expr::TextBefore { of, left, right } => Expr::TextBefore {
                of: of.clone(),
                left: m(left),
                right: m(right),
            },
            Expr::Equal { ty, left, right } => Expr::Equal {
                ty: ty.clone(),
                left: m(left),
                right: m(right),
            },
            Expr::Not(e) => Expr::Not(m(e)),
            Expr::Length(e) => Expr::Length(m(e)),
            Expr::Trim(e) => Expr::Trim(m(e)),
            Expr::ListCount(e) => Expr::ListCount(m(e)),
            Expr::ListAt {
                element,
                of,
                position,
                written,
            } => Expr::ListAt {
                element: element.clone(),
                of: m(of),
                position: m(position),
                written: written.clone(),
            },
            Expr::ListAppend {
                element,
                of,
                item,
                written,
            } => Expr::ListAppend {
                element: element.clone(),
                of: m(of),
                item: m(item),
                written: written.clone(),
            },
            Expr::And(a, b) => Expr::And(m(a), m(b)),
            Expr::Or(a, b) => Expr::Or(m(a), m(b)),
            Expr::Implies(a, b) => Expr::Implies(m(a), m(b)),
            Expr::Remainder(a, b, at) => Expr::Remainder(m(a), m(b), at.clone()),
            Expr::IsInt(e) => Expr::IsInt(m(e)),
            Expr::ToInt(e, at) => Expr::ToInt(m(e), at.clone()),
            Expr::Join(es) => Expr::Join(all(es)),
            Expr::IsNone(e) => Expr::IsNone(m(e)),
            Expr::IsCase { choice, case, of } => Expr::IsCase {
                choice: *choice,
                case: *case,
                of: m(of),
            },
            Expr::Distinct { entity, of } => Expr::Distinct {
                entity: entity.clone(),
                of: m(of),
            },
            Expr::Held(e) => Expr::Held(m(e)),
            Expr::Else {
                of,
                otherwise,
                keep,
            } => Expr::Else {
                of: m(of),
                otherwise: m(otherwise),
                keep: *keep,
            },
            Expr::AggregateField {
                of,
                aggregate,
                field,
            } => Expr::AggregateField {
                of: m(of),
                aggregate: aggregate.clone(),
                field: *field,
            },
            Expr::EntityField { of, entity, field } => Expr::EntityField {
                of: m(of),
                entity: entity.clone(),
                field: *field,
            },
            Expr::EntityState { of, entity, dim } => Expr::EntityState {
                of: m(of),
                entity: entity.clone(),
                dim: *dim,
            },
            Expr::EntityWith {
                of,
                entity,
                fields,
                written,
            } => Expr::EntityWith {
                of: m(of),
                entity: entity.clone(),
                fields: pairs(fields),
                written: written.clone(),
            },
            Expr::ListFind {
                of,
                element,
                field,
                key,
            } => Expr::ListFind {
                of: m(of),
                element: element.clone(),
                field: *field,
                key: m(key),
            },
            Expr::ListUpdate {
                of,
                position,
                item: i,
            } => Expr::ListUpdate {
                of: m(of),
                position: m(position),
                item: item(i),
            },
            Expr::EntityMove {
                of,
                entity,
                dim,
                target,
                fields,
                written,
            } => Expr::EntityMove {
                of: m(of),
                entity: entity.clone(),
                dim: *dim,
                target: *target,
                fields: all(fields),
                written: written.clone(),
            },
            Expr::StateField {
                of,
                entity,
                dim,
                state,
                index,
            } => Expr::StateField {
                of: m(of),
                entity: entity.clone(),
                dim: *dim,
                state: *state,
                index: *index,
            },
            Expr::Entity {
                entity,
                fields,
                start,
                written,
            } => Expr::Entity {
                entity: entity.clone(),
                fields: all(fields),
                start: all(start),
                written: written.clone(),
            },
            Expr::State {
                entity,
                dim,
                state,
                fields,
                written,
            } => Expr::State {
                entity: entity.clone(),
                dim: *dim,
                state: *state,
                fields: all(fields),
                written: written.clone(),
            },
            Expr::ListRemoveAt {
                of,
                position,
                written,
            } => Expr::ListRemoveAt {
                of: m(of),
                position: m(position),
                written: written.clone(),
            },
            Expr::ListMap {
                from,
                to,
                of,
                item: i,
            } => Expr::ListMap {
                from: from.clone(),
                to: to.clone(),
                of: m(of),
                item: item(i),
            },
            Expr::ForEvery { params, item: i } => {
                let count = params.len();
                let inner = |k: usize| match k.checked_sub(count) {
                    None => Expr::Param(k),
                    Some(k) => f(k).map_params(&|j| j + count),
                };
                let let_inner = |k: usize| l(k).map_params(&|j| j + count);
                Expr::ForEvery {
                    params: params.clone(),
                    item: Box::new(i.rebuilt(&inner, &let_inner, at)),
                }
            }
            Expr::Once { ty, of, item: i } => Expr::Once {
                ty: ty.clone(),
                of: m(of),
                item: item(i),
            },
            Expr::ListAll {
                element,
                of,
                item: i,
            } => Expr::ListAll {
                element: element.clone(),
                of: m(of),
                item: item(i),
            },
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => Expr::Choose {
                cond: m(cond),
                then: m(then),
                otherwise: m(otherwise),
            },
            Expr::Case { choice, case, of } => Expr::Case {
                choice: *choice,
                case: *case,
                of: m(of),
            },
            Expr::CaseOf { of, choice, case } => Expr::CaseOf {
                of: m(of),
                choice: *choice,
                case: *case,
            },
        }
    }
}

impl Program {
    /// The type of the failure `name` (SPEC.md §7.60.1): a value, a
    /// refinement of a built-in type, an enumeration too, or a `state`.
    pub fn failure_type(&self, name: &str) -> Ty {
        match self.refinements.iter().find(|r| r.name == name) {
            Some(refinement) => Ty::Refined {
                name: name.to_string(),
                base: Box::new(refinement.base.clone()),
            },
            None if self.choices.iter().any(|c| c.name == name) => Ty::Choice(name.to_string()),
            None => Ty::ValueRef(name.to_string()),
        }
    }

    /// Whether the body of the function at `k` calls a constructor.
    pub fn calls_constructor(&self, k: usize) -> bool {
        let mut called = Vec::new();
        crate::functions::typed_block_calls(&self.functions[k].body, &mut called);
        called.iter().any(|k| self.functions[*k].makes().is_some())
    }

    /// Whether the body of the function at `k` calls one of `functions`, itself or
    /// through others.
    pub fn uses(&self, k: usize, functions: &[usize]) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut called = Vec::new();
        crate::functions::typed_block_calls(&self.functions[k].body, &mut called);
        while let Some(function) = called.pop() {
            if functions.contains(&function) {
                return true;
            }
            if seen.insert(function) {
                let body = &self.functions[function].body;
                crate::functions::typed_block_calls(body, &mut called);
            }
        }
        false
    }

    /// Whether nothing but a proof tells that what the body of the function at `k`
    /// calls is given what it requires: that a function gives what a type asks
    /// for whatever it is given (SPEC.md §7.63.7).
    pub fn asks_for_every(&self, k: usize) -> bool {
        fn asks(program: &Program, e: &Expr, looked: &mut Vec<usize>) -> bool {
            match e {
                Expr::ForEvery { .. } => return true,
                Expr::Call { function, .. } if !looked.contains(function) => {
                    looked.push(*function);
                    let mut inside = false;
                    crate::functions::typed_each(&program.functions[*function].body, &mut |e| {
                        inside |= matches!(e, Expr::ForEvery { .. })
                            || matches!(e, Expr::Call { .. }) && asks(program, e, looked);
                    });
                    if inside {
                        return true;
                    }
                }
                _ => {}
            }
            (e.children().into_iter()).any(|e| asks(program, e, looked))
        }
        let mut called = Vec::new();
        crate::functions::typed_block_calls(&self.functions[k].body, &mut called);
        called.iter().any(|k| {
            (self.functions[*k].requires.iter()).any(|rule| asks(self, &rule.expr, &mut Vec::new()))
        })
    }

    /// What a report calls the step of a `let` that keeps the new aggregate
    /// `value` gives (SPEC.md §12.4): the function it calls, such as
    /// `Order.create`, or `let` where it calls none.
    pub fn made_by<'a>(&'a self, value: &Expr) -> &'a str {
        match value {
            Expr::At { of, .. } => self.made_by(of),
            Expr::Call { function, .. } => &self.functions[*function].name,
            _ => "let",
        }
    }

    /// What is inside the value, entity, aggregate or choice `name`.
    pub fn members_of(&self, name: &str) -> &Members {
        let found = self.members.iter().find(|m| m.name == name);
        found.expect("a declared type")
    }

    /// [`Program::members`], from what the checker knows of each type.
    fn members(&self) -> Vec<Members> {
        fn pick(given: Option<&Ty>, erased: &Ty) -> Ty {
            match given {
                Some(ty) if ty.erased() == *erased => ty.kept(),
                _ => erased.clone(),
            }
        }
        let values = self.values.iter().enumerate().map(|(k, value)| {
            let types = self.value_fields.get(k);
            let fields = (value.fields.iter().enumerate())
                .map(|(j, f)| pick(types.and_then(|t| t.get(j)), &f.ty));
            Members {
                name: value.name.clone(),
                fields: fields.collect(),
                states: Vec::new(),
            }
        });
        let shape = |name: &str, fields: &[Field], dims: &[Dimension], refined: &RefinedShape| {
            let types = |fields: &[Field], given: Option<&Vec<Option<Ty>>>| {
                (fields.iter().enumerate())
                    .map(|(k, f)| pick(given.and_then(|g| g.get(k)?.as_ref()), &f.ty))
                    .collect::<Vec<_>>()
            };
            let states = dims.iter().enumerate().map(|(d, dim)| {
                let given = |s: usize| refined.states.get(d)?.get(s);
                (dim.states.iter().enumerate())
                    .map(|(s, state)| types(&state.fields, given(s)))
                    .collect()
            });
            Members {
                name: name.to_string(),
                fields: types(fields, Some(&refined.fields)),
                states: states.collect(),
            }
        };
        let entities = (self.entities.iter().zip(&self.entity_shapes))
            .map(|(e, refined)| shape(&e.name, &e.fields, &e.dims, refined));
        let aggregates = (self.aggregates.iter().zip(&self.aggregate_shapes))
            .map(|(a, refined)| shape(&a.name, &a.fields, &a.dims, refined));
        let choices = self.choices.iter().map(|choice| Members {
            name: choice.name.clone(),
            fields: (choice.cases.iter().zip(&choice.typed))
                .map(|(erased, given)| pick(Some(given), erased))
                .collect(),
            states: Vec::new(),
        });
        values
            .chain(entities)
            .chain(aggregates)
            .chain(choices)
            .collect()
    }

    /// The rules a value of type `ty` must keep, base-most refinement
    /// first, each in the order declared: name and index among the
    /// invariants (SPEC.md §7.26.6).
    pub fn rule_chain(&self, ty: &Ty) -> Vec<(String, usize)> {
        let mut out = Vec::new();
        self.rule_chain_into(ty, &mut out);
        out
    }

    fn rule_chain_into(&self, ty: &Ty, out: &mut Vec<(String, usize)>) {
        let name = match ty {
            Ty::Refined { name, .. } => name,
            // An identity is what it holds (SPEC.md §7.14.9).
            Ty::Identity { base, .. } => return self.rule_chain_into(base, out),
            _ => return,
        };
        let index = self
            .refinements
            .iter()
            .position(|r| &r.name == name)
            .expect("a declared refinement");
        self.rule_chain_into(&self.refinements[index].base, out);
        for (k, invariant) in self.invariants.iter().enumerate() {
            if invariant.refinement && invariant.value == index {
                out.push((invariant.name.clone(), k));
            }
        }
    }
}

/// Whether a value of this type is one plain word: what a store keeps of it
/// without the quotes, what a text with expressions inside shows (SPEC.md
/// §7.30.2) and what can be typed after `entia run` (§7.26.6, §7.52.1).
pub fn is_one_word(ty: &Ty) -> bool {
    matches!(
        ty.plain(),
        Ty::Int | Ty::Decimal | Ty::String | Ty::Bool | Ty::Date | Ty::Instant
    )
}

/// What a word that is no value of the type under this one's refinements
/// breaks: the name of that type, and `Identity` when an identity is asked for
/// (SPEC.md §7.26.6, §7.28.7).
pub fn unreadable(ty: &Ty) -> String {
    match ty {
        Ty::Identity { .. } => "Identity".to_string(),
        _ => ty.plain().text(),
    }
}

/// A parameter of a command as the run form gives it: what
/// reading its argument at the boundary needs (SPEC.md §7.26.6).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct BoundaryParam {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: Ty,
    /// Its type with its refinements, whose rules the value is checked
    /// against as what a store gives is (SPEC.md §7.37.1).
    pub checked: Ty,
    /// The name of its type, as a broken invariant names it.
    pub type_name: String,
    /// What a word that is no value of its type breaks ([`unreadable`]);
    /// `None` when none can be typed: the command runs only when another
    /// command calls it (SPEC.md §7.52.1).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unreadable: Option<String>,
}

/// A command in the run form (SPEC.md §7.26, §11.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CommandRun {
    pub name: String,
    pub params: Vec<BoundaryParam>,
    /// The effects its `uses` block names.
    pub uses: Vec<String>,
    #[serde(rename = "letTypes")]
    pub let_types: Vec<Ty>,
    pub body: Vec<FnStmt>,
}

/// `remainder(a, b)` for `b > 0` (SPEC.md §7.26.7).
pub fn remainder(a: i64, b: i64) -> i64 {
    a.rem_euclid(b)
}

/// The number a text says, when `isInt` is true of it (SPEC.md §7.27.2):
/// the text without the spaces, tabs and line breaks around it is an
/// optional `-` and one or more decimal digits, and the number is within
/// the range of `Int`.
pub fn to_int(text: &str) -> Option<i64> {
    let text = text.trim_matches(is_trimmed_away);
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

/// What `trim` gives (SPEC.md §7.23.8): the text without the spaces,
/// tabs, line feeds and carriage returns at its start and its end.
pub fn trim(text: &str) -> String {
    text.trim_matches(is_trimmed_away).to_string()
}

/// Whether `trim` takes this character away at an end of a text.
pub fn is_trimmed_away(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

/// `requires name: expression` (SPEC.md §7.19.2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Requires {
    pub name: String,
    /// The refinement whose rule it is, where a value becomes another type
    /// because of what it holds (SPEC.md §7.63.7).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub of: Option<String>,
    pub expr: Expr,
    /// The place of its name; none where no one wrote it (`of`).
    #[serde(skip)]
    pub at: Option<Span>,
}

/// `name: expression` of `ensures` (SPEC.md §7.43): `Param k` with `k` the
/// number of parameters is the result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ensures {
    pub name: String,
    pub expr: Expr,
    /// Its place among the function's sites: the name.
    pub site: usize,
}

/// How a loop is written, for an error that says what its rounds should keep
/// (SPEC.md §7.46.22): where, and the name of each let slot there, empty for one that
/// has none. Says nothing of what is run.
#[derive(Debug, Clone, Default)]
pub struct Looped {
    pub at: Option<Span>,
    pub names: Vec<String>,
}

impl PartialEq for Looped {
    fn eq(&self, _: &Looped) -> bool {
        true
    }
}

impl Eq for Looped {}

/// `invariant name { expression }` of a loop (SPEC.md §7.19.7).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LoopInvariant {
    pub name: String,
    pub expr: Expr,
    /// Its place among the function's sites: the name.
    #[serde(skip)]
    pub site: usize,
}

/// A statement of a function body (SPEC.md §7.17.2, §11.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum FnStmt {
    /// Puts the value in the let slot `slot`: a `let`, a `var`, or an
    /// assignment to a `var`.
    Let {
        slot: usize,
        value: Expr,
    },
    /// Runs `body` once for every integer from `from` to `to`, both
    /// included and evaluated once, in order, with the integer in the
    /// slot `slot` (SPEC.md §7.17.2).
    For {
        slot: usize,
        from: Expr,
        to: Expr,
        /// What every round keeps true (SPEC.md §7.19.7); not run.
        #[serde(skip_serializing_if = "Vec::is_empty")]
        invariants: Vec<LoopInvariant>,
        /// The invariants of the aggregate an action changes, when an action
        /// is called in the loop: the rounds may keep them, and the proofs
        /// find out which they do (SPEC.md §7.13.5); not run.
        #[serde(skip)]
        keeps: Vec<LoopInvariant>,
        #[serde(skip)]
        written: Looped,
        body: Vec<FnStmt>,
    },
    /// Runs `then` when `cond` is true and `otherwise` (empty without an
    /// `else`) when it is false; what follows runs when the block run did
    /// not return.
    If {
        cond: Expr,
        then: Vec<FnStmt>,
        otherwise: Vec<FnStmt>,
    },
    Return(Expr),
    /// `cond` is true where a run comes here (SPEC.md §7.15.1): a rule of
    /// a `requires`, a state a move starts from, an entity looked up by its
    /// identity. It is proved, and no run tests it.
    Check {
        cond: Expr,
        #[serde(skip)]
        need: Need,
    },
    /// `Console.write(text)` in a command (SPEC.md §7.26.5).
    Write(Expr),
    /// `Console.ask(question)` whose answer, the line read as the text it
    /// is, goes in the let slot `slot` (SPEC.md §7.27.1).
    Ask {
        slot: usize,
        question: Expr,
    },
    /// `return` without a value: the command ends (SPEC.md
    /// §7.26.4).
    Stop,
    /// `fail value` (SPEC.md §7.60.2): the command ends with the value of
    /// the declared type `failure`; what it stored is not kept.
    Fail {
        failure: String,
        value: Expr,
    },
    /// `try` before a call (SPEC.md §7.60.4): `body` is the call, which
    /// puts what it gives in a slot of its own. The slot `tag` says how it
    /// ended: 0 when it ended well, and `k` when it failed with the value
    /// of `failures[k - 1]`, which is then in that one's slot, with what
    /// the call stored undone. A failure not among them goes on.
    Try {
        body: Vec<FnStmt>,
        tag: usize,
        failures: Vec<Caught>,
    },
    /// A call of the command `command` from a command (SPEC.md §7.52): its
    /// arguments are computed, its body runs, and the value it gives, if
    /// any, goes in slot `slot`. A failure in it fails the caller.
    Command {
        #[serde(skip_serializing_if = "Option::is_none")]
        slot: Option<usize>,
        command: String,
        args: Vec<Expr>,
        /// The place of the call.
        #[serde(skip)]
        at: usize,
        #[serde(skip)]
        near: Near,
    },
    /// `repeat { body }` in a command (SPEC.md §7.51): runs
    /// `body` again and again until it returns.
    Repeat {
        body: Vec<FnStmt>,
    },
    /// `defer` in front of a call of an `immediate` operation (SPEC.md
    /// §7.32.3): its arguments are computed here, and the call runs after
    /// the command ended well, in the order the deferred calls were met.
    /// The call is a `Write`.
    Defer(Box<FnStmt>),
    /// `when`: runs the block of the case the choice `of` holds, one block
    /// per case in the order of the choice's declaration (SPEC.md §7.29.5);
    /// what follows runs when that block did not return.
    Match {
        of: Expr,
        arms: Vec<Vec<FnStmt>>,
    },
    /// `let x := value` in a command, where `value` makes a new aggregate
    /// (SPEC.md §7.28.2): the let holds it from here on. A step of the run
    /// (SPEC.md §12.2).
    Make {
        slot: usize,
        value: Expr,
        #[serde(skip)]
        site: usize,
    },
    /// `x.action(args)` on the aggregate in slot `slot`: the result
    /// replaces it; a failure ends the command (SPEC.md §7.28.2).
    Act {
        slot: usize,
        aggregate: String,
        action: String,
        args: Vec<Expr>,
        /// Where each is written.
        #[serde(skip)]
        written: Places,
        #[serde(skip)]
        site: usize,
        /// The place where `x` is named.
        #[serde(skip)]
        at: usize,
        #[serde(skip)]
        near: Near,
    },
    /// An operation of a store (SPEC.md §7.28.3): `insert` and `save` take the
    /// aggregate in `slot`; `get`, `exists` and `all` put their value in
    /// `slot`; `id` is the argument of `get` and `exists`.
    Store {
        store: String,
        op: crate::standard::StoreOp,
        slot: usize,
        aggregate: String,
        id: Option<Expr>,
        /// The place of what `insert`, `save` and `delete` are given.
        #[serde(skip)]
        at: usize,
        #[serde(skip)]
        near: Near,
    },
    /// `let x := withIdentity(unidentified, identity)` (SPEC.md §7.34.7):
    /// the aggregate in slot `source`, which has no identity, with
    /// `identity` as its identity goes in slot `slot`; it is not stored.
    Identify {
        slot: usize,
        source: usize,
        aggregate: String,
        identity: Expr,
        #[serde(skip)]
        at: usize,
    },
}

/// What the names of a command hold beside the aggregate that a statement of
/// it changes, stores or gets (SPEC.md §7.28.2): what [`crate::held`] found
/// and the proofs read. Nothing of it is run.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Near {
    /// The statement, for [`Beside`].
    pub id: usize,
    /// What has to be shown to be another than what is changed here, before it
    /// is changed.
    pub apart: Vec<Apart>,
    /// The slots with aggregates that the store has just as they are there; for a
    /// call of a command, those of the store that has what it gives.
    pub current: Vec<Beside>,
    /// The slots with aggregates that the store has.
    pub stored: Vec<Beside>,
    /// Where what is changed or stored here comes from; for a call of a
    /// command, each thing it is given.
    pub from: Vec<Origin>,
}

/// A slot whose aggregates a store has, where they are others than what was
/// changed or deleted on the way.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Beside {
    pub slot: usize,
    /// Each as the statement (`Near::id`), and which of its `Near::apart`: those
    /// that nothing is reported of where they are the same.
    pub apart: Vec<(usize, usize)>,
}

/// Where an aggregate in a command comes from.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Origin {
    /// The parameters that may have given it.
    pub params: Vec<usize>,
    /// The stores that may have it, a bit for each, where it may be none that
    /// a parameter gave.
    pub stores: u8,
}

/// Two that must not be the same aggregate (SPEC.md §7.28.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Apart {
    pub of: Changed,
    /// The value with the others.
    pub other: Expr,
    /// The store that has those others, a bit for each; 0 where it is not known.
    pub sure: u8,
    /// What is reported where it is not shown; nothing where it is only good to
    /// know.
    pub said: Vec<entia_diagnostics::Diagnostic>,
    /// Whether a [`Beside`] rests on it.
    pub told: bool,
}

/// What [`Apart`] is about.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Changed {
    /// What the statement changes. For a call, all that the command changes, itself
    /// or by those it calls: of what it is given, these parameters; and of what
    /// it gets itself, what is of these stores.
    Here { params: Vec<usize>, stores: u8 },
    /// The argument with this number.
    Given(usize),
    /// The others in the same value.
    Within,
}

/// A failure a `Try` catches: its declared type, and the slot its value
/// goes in.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Caught {
    pub failure: String,
    pub slot: usize,
}

/// The blocks in the statement `$of`, in one order for both forms.
macro_rules! blocks {
    ($of:expr, $iter:ident, $slice:ident, $one:ident, $unbox:ident) => {
        match $of {
            FnStmt::If {
                then, otherwise, ..
            } => vec![then.$slice(), otherwise.$slice()],
            FnStmt::For { body, .. } | FnStmt::Repeat { body } | FnStmt::Try { body, .. } => {
                vec![body.$slice()]
            }
            FnStmt::Match { arms, .. } => arms.$iter().map(|arm| arm.$slice()).collect(),
            FnStmt::Defer(call) => vec![std::slice::$one(call.$unbox())],
            FnStmt::Let { .. }
            | FnStmt::Return(_)
            | FnStmt::Check { .. }
            | FnStmt::Write(_)
            | FnStmt::Ask { .. }
            | FnStmt::Stop
            | FnStmt::Fail { .. }
            | FnStmt::Command { .. }
            | FnStmt::Make { .. }
            | FnStmt::Act { .. }
            | FnStmt::Store { .. }
            | FnStmt::Identify { .. } => Vec::new(),
        }
    };
}

/// The expressions the statement `$of` itself has, in one order for both
/// forms: those in its blocks are not among them, but for the call of a
/// `defer`.
macro_rules! exprs {
    ($of:expr, $iter:ident, $again:ident $(, $m:tt)?) => {
        match $of {
            FnStmt::Let { value: e, .. }
            | FnStmt::Make { value: e, .. }
            | FnStmt::If { cond: e, .. }
            | FnStmt::Match { of: e, .. }
            | FnStmt::Return(e)
            | FnStmt::Check { cond: e, .. }
            | FnStmt::Write(e)
            | FnStmt::Ask { question: e, .. }
            | FnStmt::Fail { value: e, .. }
            | FnStmt::Identify { identity: e, .. } => vec![e],
            FnStmt::For {
                from,
                to,
                invariants,
                keeps,
                ..
            } => (invariants.$iter().chain(keeps).map(|i| & $($m)? i.expr))
                .chain([from, to])
                .collect(),
            FnStmt::Command { args, .. } | FnStmt::Act { args, .. } => args.$iter().collect(),
            FnStmt::Store { id, .. } => id.$iter().collect(),
            FnStmt::Defer(call) => call.$again(),
            FnStmt::Stop | FnStmt::Repeat { .. } | FnStmt::Try { .. } => Vec::new(),
        }
    };
}

impl FnStmt {
    /// The expressions a statement itself has.
    pub fn exprs(&self) -> Vec<&Expr> {
        exprs!(self, iter, exprs)
    }

    pub fn exprs_mut(&mut self) -> Vec<&mut Expr> {
        exprs!(self, iter_mut, exprs_mut, mut)
    }

    /// The blocks in a statement, each run some number of times.
    pub fn blocks(&self) -> Vec<&[FnStmt]> {
        blocks!(self, iter, as_slice, from_ref, as_ref)
    }

    pub fn blocks_mut(&mut self) -> Vec<&mut [FnStmt]> {
        blocks!(self, iter_mut, as_mut_slice, from_mut, as_mut)
    }

    /// The let slots a statement itself sets: not those that the blocks in it do.
    pub fn sets(&self) -> Vec<usize> {
        match self {
            FnStmt::Let { slot, .. }
            | FnStmt::For { slot, .. }
            | FnStmt::Ask { slot, .. }
            | FnStmt::Make { slot, .. }
            | FnStmt::Act { slot, .. }
            | FnStmt::Identify { slot, .. }
            | FnStmt::Store { slot, .. } => vec![*slot],
            FnStmt::Command { slot, .. } => slot.iter().copied().collect(),
            FnStmt::Try { tag, failures, .. } => {
                let caught = failures.iter().map(|caught| caught.slot);
                std::iter::once(*tag).chain(caught).collect()
            }
            FnStmt::If { .. }
            | FnStmt::Match { .. }
            | FnStmt::Repeat { .. }
            | FnStmt::Return(_)
            | FnStmt::Fail { .. }
            | FnStmt::Write(_)
            | FnStmt::Check { .. }
            | FnStmt::Stop
            | FnStmt::Defer(_) => Vec::new(),
        }
    }
}

/// What a function of the run form is.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Role {
    /// One of the program or the standard library, or a lambda.
    #[default]
    Plain,
    /// A constructor (SPEC.md §7.25.1) of this aggregate or entity.
    Makes(String),
    /// Whether what a constructor needs holds of these arguments
    /// (SPEC.md §7.15.1). Its body is the constructor's, where each `Check`
    /// is one need; `crate::needs::whether` is what it stands for.
    Asks {
        /// The constructor, by its place among the functions.
        of: usize,
        /// Which of its needs: all of them when `None`.
        which: Option<usize>,
    },
    /// Gives a value of one function type as one of another that it fits
    /// (SPEC.md §7.63.5).
    Reads {
        /// The function that calls what it is given for the arguments of the
        /// type it gives, by its place among the functions.
        call: usize,
    },
    /// Whether a value keeps the own rules of this refinement (SPEC.md §7.61.1).
    Tests(String),
}

/// The state that a case of a choice is, where the choice is a declared
/// `state` as a value (SPEC.md §7.1.3): `Held` of `OrderStatus.Held`. What
/// is kept as a function has the name of one in front (`above.lambda2`).
pub fn state_of_case(case: &core::Ty) -> Option<&str> {
    match case {
        core::Ty::ValueRef(name) => {
            let (owner, state) = name.split_once('.')?;
            let declared = |name: &str| {
                name.starts_with(|c: char| c.is_ascii_uppercase())
                    && (written(name).chars()).all(|c| c.is_ascii_alphanumeric())
            };
            (declared(owner) && declared(state)).then_some(state)
        }
        _ => None,
    }
}

/// What a body needs where a `Check` is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Need {
    pub what: Needed,
    /// Where it is what a constructor called there needs: the constructor,
    /// by its place among the functions, and which of its needs, in the
    /// order they are written, all that one it calls needs being one.
    pub of: Option<(usize, usize)>,
    /// The called action or the deletion it is written in, when that is
    /// not the body itself.
    pub within: Option<String>,
    /// Where it is written, one of the function's `sites`.
    pub site: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Needed {
    /// The rule of a `requires` with this name.
    Rule(String),
    /// The dimension that is set to the state `to` is in a state with a
    /// transition there, one of `from` (SPEC.md §7.12.3).
    Move {
        dimension: String,
        from: String,
        to: String,
    },
    /// The dimension that is set to a state some value is, is in one with a
    /// transition to it.
    Set { dimension: String },
    /// The state that a new aggregate or entity is given for this dimension
    /// is a `start` state (SPEC.md §7.12.4).
    Starts(String),
    /// An entity has the identity a list is asked for.
    Found,
    /// What is appended has an identity that is new.
    New,
    /// The identities in what a constructor makes are all different.
    Different,
    /// All that this constructor, called there, needs.
    Call(String),
    /// Nothing: the call `call` of the action in the file `action` begins
    /// here, of what `of` is then, with what is in the slots `args` (SPEC.md
    /// §7.13.5).
    Begins {
        of: Expr,
        call: usize,
        action: String,
        args: Vec<usize>,
    },
    /// The invariant `rule` of `of` holds after the action `after`, which
    /// another one calls and which is `declared` there (SPEC.md §7.13.5).
    Kept {
        /// What the call changed, as it is after it.
        whole: Expr,
        /// Which call it is (`Pasted::call`).
        call: usize,
        rule: String,
        of: String,
        after: String,
        declared: (String, Span),
    },
}

/// Those of `parts` that do something, as they are written.
fn turns<K: Ord>(parts: &[(K, Ty, Expr)]) -> Vec<usize> {
    let mut turns: Vec<usize> = (0..parts.len()).filter(|k| !parts[*k].2.still()).collect();
    turns.sort_by(|a, b| parts[*a].0.cmp(&parts[*b].0));
    turns
}

/// The constructors, actions and deletions of an aggregate or an entity as
/// bodies (SPEC.md §7.12.11).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Bodies {
    pub owner: String,
    /// The fields that are owned lists.
    pub lists: Vec<usize>,
    /// Its constructors, by their places among the functions; for one that
    /// has none yet, what makes it in every state it may start in.
    pub creates: Vec<usize>,
    /// Its constructors that make an `Unidentified<...>` (SPEC.md
    /// §7.34.2): the identity they do not give is `None`.
    pub drafts: Vec<usize>,
    pub actions: Vec<Function>,
    pub deletions: Vec<Function>,
    pub invariants: Vec<OwnRule>,
    /// The states its constructors make it in: for each way they do, those of
    /// every dimension, each way once.
    #[serde(skip)]
    pub starts: Vec<Vec<Vec<usize>>>,
    /// Where each constructor, action and deletion is declared, by name.
    #[serde(skip)]
    pub places: Vec<(String, Span)>,
    /// Per dimension, the file of its `state` declaration and the place of
    /// each state's name (SPEC.md §7.1).
    #[serde(skip)]
    pub states: Vec<(String, Vec<Span>)>,
}

impl Function {
    /// The constructor whose needs this function asks for, and which.
    pub fn asks(&self) -> Option<(usize, Option<usize>)> {
        match self.role {
            Role::Asks { of, which } => Some((of, which)),
            _ => None,
        }
    }
}

impl Bodies {
    /// Its constructors: those that give an identity, then those that leave
    /// it to a store.
    pub fn constructors<'p>(&self, program: &'p Program) -> impl Iterator<Item = &'p Function> {
        (self.creates.iter().chain(&self.drafts)).map(|k| &program.functions[*k])
    }

    /// The place of the constructor, action or deletion `name`.
    pub fn place(&self, name: &str) -> Span {
        self.places
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, at)| *at)
            .expect("what an aggregate or entity declares has a place")
    }
}

/// An invariant of an aggregate or an entity, on it as parameter 0
/// (SPEC.md §7.8, §7.44).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OwnRule {
    pub name: String,
    pub expr: Expr,
    /// It reads data: the state checker, which knows only states, does not
    /// follow it.
    pub data: bool,
    /// The place of its name.
    #[serde(skip)]
    pub at: Span,
    /// The file, and the places of its `At` expressions.
    #[serde(skip)]
    pub path: String,
    #[serde(skip)]
    pub sites: Vec<Span>,
    /// As `Refined::sites`.
    #[serde(skip)]
    pub refine_sites: Vec<(usize, usize)>,
}

/// The name a function of the run form was declared with: a use of a
/// generic function is `pick<Int>` there (SPEC.md §7.22.5), and one with functions
/// for its parameters `twice(demo.lambda1)` (§7.39.5).
pub fn declared_name(name: &str) -> &str {
    name.split(['<', '(']).next().unwrap_or(name)
}

/// The name by which a function without parameters is run: `total` for the one
/// of `total.function.entia`, `howTrue` for the constant of
/// `howTrue.constant.entia`. A constant of a type keeps its whole name, by which one of
/// the program differs from one of a library (SPEC.md §1.5.3.1). None for what a
/// program does not declare: a lambda, or a generic function for its types.
pub fn export_name(name: &str) -> Option<String> {
    let (called, rest) = name.split_once('.').unwrap_or((name, "function"));
    match called.starts_with(char::is_uppercase) {
        true => (!rest.contains('.')).then(|| name.to_string()),
        false => (matches!(written(rest), "function" | "constant") && !called.contains('<'))
            .then(|| written(called).to_string()),
    }
}

/// How a message names a function of the run form: `` `add` ``; one of
/// several functions of a name, whose name is that of its file, as
/// `` `describe` for `Money` ``; an operator, likewise,
/// `` `+` for `Money` and `Money` `` (SPEC.md §7.20.2, §7.24.5).
pub fn function_text(name: &str) -> String {
    let name = declared_name(name);
    let parts: Vec<&str> = name.split('.').collect();
    let (shown, types) = match parts.as_slice() {
        [word, "operator", types @ ..] => match entia_syntax::ast::operator_of_word(word) {
            Some((symbol, _)) => (symbol, types),
            None => return format!("`{name}`"),
        },
        [called, "function", types @ ..] => (*called, types),
        [called, "constant"] => (*called, &[][..]),
        _ => return format!("`{name}`"),
    };
    let types: Vec<String> = types.iter().map(|t| format!("`{t}`")).collect();
    match types.len() {
        0 => format!("`{shown}`"),
        _ => format!("`{shown}` for {}", types.join(" and ")),
    }
}

const STANDARD_FILES: &str = ".entia/libraries/standard/";

/// Whether a declaration of the run form is the program's own, not one
/// of the standard library.
pub fn not_standard(path: &str) -> bool {
    !path.replace('\\', "/").starts_with(STANDARD_FILES)
}

/// A function (SPEC.md §7.17): `let_types[k]` is the type of let slot
/// `k`; the slots are numbered in the order the lets are written.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Function {
    pub name: String,
    pub params: Vec<Field>,
    pub result: Ty,
    /// What every call must make true (SPEC.md §7.19.2): the named
    /// rules.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<Requires>,
    /// The file, and the place in it of every `At` of this function.
    #[serde(skip)]
    pub path: String,
    #[serde(skip)]
    pub sites: Vec<Span>,
    /// For a command, the names read at some of its `sites` that may hold an
    /// aggregate: what [`crate::held`] says them by.
    #[serde(skip)]
    pub read_names: HashMap<usize, String>,
    /// For the body of an action, the places among `sites` that are in the
    /// actions it calls (SPEC.md §7.13.3), inner calls first.
    #[serde(skip)]
    pub pasted: Vec<Pasted>,
    #[serde(rename = "letTypes")]
    pub let_types: Vec<Ty>,
    pub body: Vec<FnStmt>,
    /// For a command, the effects of its `uses` block that
    /// have a `commit` block, in the order of the block: their commits run
    /// when the command ends well, before its deferred calls (SPEC.md
    /// §7.32.2).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub commits: Vec<String>,
    /// For a command, the declared values it can fail with (SPEC.md
    /// §7.60.3), in the order its body first meets them.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fails: Vec<String>,
    /// Where its name is written, or the operator between the quotes; none for
    /// what no file declares under a name, as a lambda.
    #[serde(skip)]
    pub declared: Option<Span>,
    #[serde(skip)]
    pub role: Role,
    /// What only the proofs read (SPEC.md §7.23): the types with their
    /// refinements, and the places where a refinement's rules are proved.
    #[serde(skip)]
    pub refined: Refined,
}

/// The body of an action, or of an entity's deletion, where it was called.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pasted {
    /// Its places, among the `sites` of the action.
    pub sites: std::ops::Range<usize>,
    /// The let slots of its own.
    pub lets: std::ops::Range<usize>,
    /// The place of the call, among the `sites`.
    pub at: usize,
    /// The let slots of what it is given, and the place of each, among the `sites`.
    pub arguments: Vec<(usize, usize)>,
    pub path: String,
    /// The file and the place of the call.
    pub called: (String, Span),
    /// What was called on the way to it, and itself.
    pub via: Vec<String>,
    /// Which call it is, of an action (`Needed::Begins`): its place among
    /// the `sites`.
    pub call: Option<usize>,
}

impl Pasted {
    /// Whether `statement` is part of it.
    fn has(&self, statement: &FnStmt) -> bool {
        fn has(e: &Expr, pasted: &Pasted) -> bool {
            e.sites().iter().any(|site| pasted.sites.contains(site))
                || e.children().into_iter().any(|e| has(e, pasted))
        }
        // One around all of it, and nothing else, may as well be.
        let mut inner = statement.blocks().into_iter().flatten().peekable();
        let asked = match statement {
            FnStmt::Check { need, .. } => self.sites.contains(&need.site),
            _ => false,
        };
        asked
            || statement.sets().iter().any(|slot| self.lets.contains(slot))
            || statement.exprs().into_iter().any(|e| has(e, self))
            || inner.peek().is_some() && inner.all(|inner| self.has(inner))
    }
}

impl Needed {
    /// The kind and the name of the rule that a report has for it.
    pub fn rule(&self) -> Option<(&'static str, &str)> {
        Some(match self {
            Needed::Rule(name) => ("requires", name),
            Needed::Call(name) => ("needs", name),
            Needed::Move { dimension, .. }
            | Needed::Set { dimension }
            | Needed::Starts(dimension) => ("state", dimension),
            Needed::Found => ("identity", "found"),
            Needed::New => ("identity", "new"),
            Needed::Different => ("identity", "different"),
            Needed::Kept { rule, .. } => ("invariant", rule),
            Needed::Begins { .. } => return None,
        })
    }
}

impl Function {
    /// The aggregate or entity a constructor makes.
    pub fn makes(&self) -> Option<&str> {
        match &self.role {
            Role::Makes(owner) => Some(owner),
            _ => None,
        }
    }

    /// The actions through which the action got to the place
    /// `site`.
    pub fn via(&self, site: usize) -> &[String] {
        let of = self.pasted.iter().find(|p| p.sites.contains(&site));
        of.map_or(&[], |p| &p.via)
    }

    /// The outermost body around `statement` that was pasted here, by its place among
    /// [`Self::pasted`].
    pub fn pasted_around(&self, statement: &FnStmt) -> Option<usize> {
        // An inner one ends before the one around it does.
        (self.pasted.iter()).rposition(|pasted| pasted.has(statement))
    }

    /// The file the place `site` is in.
    pub fn file(&self, site: usize) -> &str {
        let of = self.pasted.iter().find(|p| p.sites.contains(&site));
        of.map_or(&self.path, |p| &p.path)
    }
}

/// The parts of a function or an invariant that only the proofs read: the
/// run form has every type without its refinements (SPEC.md §7.23.6).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Refined {
    pub params: Vec<Ty>,
    pub result: Option<Ty>,
    pub lets: Vec<Ty>,
    /// The `At` places, by site, where an expression becomes a refinement:
    /// the index of that refinement (SPEC.md §7.23.3).
    pub sites: Vec<(usize, usize)>,
    /// What the function promises of its result (SPEC.md §7.43): only the
    /// proofs read it; nothing runs.
    pub ensures: Vec<Ensures>,
    /// Per parameter, whether every entity in it is new: made by a
    /// constructor and not yet in an aggregate (SPEC.md §7.14.3). What
    /// [`crate::belongs`] makes every caller keep.
    pub new: Vec<bool>,
    /// What it was given for its parameters that take a function, in this use
    /// (SPEC.md §7.39.5), or what a lambda reads of those: each by its place among
    /// the functions, with the parameters that hold what it reads of the place
    /// it was written.
    pub given: Vec<(usize, Vec<usize>)>,
    /// A constant that was worked out (SPEC.md §7.42.6), as it is written.
    pub as_written: Option<Box<Function>>,
}

/// An invariant of a value (SPEC.md §7.19.1): `Param k` in `expr` is the
/// value's field `k`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Invariant {
    /// The value, or with `refinement` the refinement, whose invariant
    /// this is. In a refinement's invariant `Param 0` is the value itself.
    pub value: usize,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub refinement: bool,
    #[serde(skip)]
    pub refined: Refined,
    pub name: String,
    pub expr: Expr,
    /// The place of its name.
    #[serde(skip)]
    pub at: Span,
    /// The combination has it from one of its sides (SPEC.md §7.31.3).
    #[serde(skip)]
    pub from_side: bool,
    #[serde(skip)]
    pub path: String,
    #[serde(skip)]
    pub sites: Vec<Span>,
}

/// An operator of the program for types that fit a shape for which the
/// standard library writes that operator once (SPEC.md §7.24.4): `expr`,
/// over the operator's parameters, says that the two give the same, and
/// is proved. Only the proofs read it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Agreement {
    pub path: String,
    /// The operator of the program, by its name.
    pub name: String,
    pub shape: String,
    /// The names and types of the operator's parameters.
    pub names: Vec<String>,
    pub params: Vec<Ty>,
    pub expr: Expr,
    /// The place of the rule among `sites`: the quoted operator.
    pub site: usize,
    pub sites: Vec<Span>,
    /// The places among `sites` where something is to be a refinement, and which.
    pub refine_sites: Vec<(usize, usize)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct Program {
    pub values: Vec<ValueDecl>,
    /// The choices, in path order (SPEC.md §7.29.8).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub choices: Vec<core::ChoiceDecl>,
    pub entities: Vec<EntityDecl>,
    pub aggregates: Vec<Aggregate>,
    #[serde(serialize_with = "said")]
    pub functions: Vec<Function>,
    /// The commands (SPEC.md §7.26), each as a function
    /// whose parameters are the command's and whose `result` means
    /// nothing.
    #[serde(skip)]
    pub commands: Vec<Function>,
    /// What is wrong with how the commands go on with their aggregates
    /// ([`crate::held`]).
    #[serde(skip)]
    pub held: Vec<entia_diagnostics::Diagnostic>,
    /// The same commands as an external executor reads them (SPEC.md
    /// §7.26.8): with what reading their arguments needs.
    #[serde(rename = "commands", skip_serializing_if = "Vec::is_empty")]
    pub command_runs: Vec<CommandRun>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<Invariant>,
    #[serde(skip)]
    pub agreements: Vec<Agreement>,
    /// The refinements, in path order (SPEC.md §7.23): the proofs and the
    /// check of what a store gives read them.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub refinements: Vec<core::Refinement>,
    /// The field types of the values and then the shapes, as in `values`
    /// but with their refinements: only the proofs read them.
    #[serde(skip)]
    pub value_fields: Vec<Vec<Ty>>,
    /// The values and functions made for one use of a declaration with type
    /// parameters, or with functions as parameters, of which another use may
    /// know less (SPEC.md §7.64.2): not so with `String` for every type
    /// parameter that no shape limits.
    #[serde(skip)]
    pub one_use: HashSet<String>,
    /// Where a function that a name stands for a call of (SPEC.md §7.39.3) is given:
    /// its place among the functions, the file and the name there.
    #[serde(skip)]
    pub named_at: Vec<(usize, String, Span)>,
    /// The field types of the aggregates, as in `aggregates` but with their
    /// refinements: only the proofs read them.
    #[serde(skip)]
    pub aggregate_fields: Vec<Vec<Ty>>,
    /// The aggregates (as in `aggregates`) and the entities (as in
    /// `entities`) with their refinements (SPEC.md §7.37).
    #[serde(skip)]
    pub aggregate_shapes: Vec<RefinedShape>,
    #[serde(skip)]
    pub entity_shapes: Vec<RefinedShape>,
    /// What is inside the values, the entities, the aggregates and the
    /// choices, in this order ([`Members`]).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub members: Vec<Members>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bodies: Vec<Bodies>,
    /// The runs the state checker found that break a rule: one to try for a
    /// proof that fails (SPEC.md §7.8).
    #[serde(skip)]
    pub broken: Vec<Broken>,
    #[serde(skip)]
    pub(crate) alike: crate::alike::Alike,
    /// Which parts are a list of the one item they are for: only the proofs hold
    /// a value that contains itself so, and set this.
    #[serde(skip)]
    pub boxed: Boxed,
}

/// The fields of values and the cases of choices that lead back to the value
/// or the choice they are in, by its index and theirs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Boxed {
    pub fields: HashSet<(usize, usize)>,
    pub cases: HashSet<(usize, usize)>,
}

impl Boxed {
    pub fn field(&self, value: usize, field: usize) -> bool {
        self.fields.contains(&(value, field))
    }

    pub fn case(&self, choice: usize, case: usize) -> bool {
        self.cases.contains(&(choice, case))
    }

    /// The type of the one item of a part that is held as a list.
    pub fn item_type(ty: &Ty) -> &Ty {
        match ty {
            Ty::List(of) => of,
            other => unreachable!("a part that leads back, not {other:?}"),
        }
    }
}

impl Program {
    /// The type that a field of a value is written with, also where the proofs hold
    /// it as a list of one item.
    pub fn field_type(&self, value: usize, field: usize) -> Option<&Ty> {
        let ty = self.value_fields.get(value)?.get(field)?;
        Some(match self.boxed.field(value, field) {
            true => Boxed::item_type(ty),
            false => ty,
        })
    }

    /// The type of a case of a choice, as [`Program::field_type`].
    pub fn case_type(&self, choice: usize, case: usize) -> Option<&Ty> {
        let ty = self.choices.get(choice)?.typed.get(case)?;
        Some(match self.boxed.case(choice, case) {
            true => Boxed::item_type(ty),
            false => ty,
        })
    }
}

impl Program {
    /// The program as the state checker reads it, which asks what a value is
    /// and not how it is worked out: [`Expr::unfolded`] everywhere.
    pub(crate) fn unfolded(&self) -> Program {
        fn block(body: &mut [FnStmt]) {
            for s in body {
                for e in s.exprs_mut() {
                    *e = e.unfolded();
                }
                for inner in s.blocks_mut() {
                    block(inner);
                }
            }
        }
        let mut program = self.clone();
        for f in &mut program.functions {
            block(&mut f.body);
        }
        for bodies in &mut program.bodies {
            for f in bodies.actions.iter_mut().chain(&mut bodies.deletions) {
                block(&mut f.body);
            }
            for rule in &mut bodies.invariants {
                rule.expr = rule.expr.unfolded();
            }
        }
        program
    }
}

/// A run on which the state checker found a rule broken. It knows only the
/// states, so whether there are arguments with which it is one is for the
/// proofs to say.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Broken {
    /// The aggregate or entity whose rule it is.
    pub of: String,
    pub rule: String,
    /// The constructor and the actions, by their dotted names; the last
    /// breaks the rule. Without the constructor where it is not known which
    /// (or none is declared).
    pub run: Vec<String>,
}

/// What no run can do, as the proofs found, so that the state checker looks
/// for another ([`crate::model::other`]).
#[derive(Debug, Clone, Default)]
pub struct Avoid {
    /// No run begins like one of these.
    pub runs: Vec<Vec<String>>,
    /// No run has one of these steps before its last.
    pub steps: Vec<String>,
}

/// The functions as the run form gives them: those that ask for the needs
/// of a constructor with what they do.
fn said<S: serde::Serializer>(functions: &[Function], to: S) -> Result<S::Ok, S::Error> {
    to.collect_seq(functions.iter().map(|f| {
        let body = match f.asks() {
            Some(_) => crate::needs::whether(f, &|_| false),
            None => return std::borrow::Cow::Borrowed(f),
        };
        std::borrow::Cow::Owned(Function { body, ..f.clone() })
    }))
}

/// Elaborates an accepted program into its run form. Panics on a program
/// the checker rejected.
pub fn elaborate(files: &[File<'_>]) -> Program {
    let expanded = crate::combination::expand(files);
    let files = &expanded.files(files)[..];
    // The values made from values with type parameters (SPEC.md §7.49.6).
    let instances = crate::expand(files, crate::standard::load(), false);
    let files = &instances.files(files)[..];
    let declared = core::declarations(files);
    let mut values = declared.values;
    values.extend(declared.shapes);
    let typed = crate::typed_functions(files, &instances.stand_ins);
    let mut program = Program {
        values,
        choices: declared.choices,
        entities: declared.entities,
        aggregates: declared.aggregates,
        functions: typed.functions,
        commands: typed.commands,
        bodies: typed.bodies,
        ..Program::default()
    };
    let on_data: Vec<Vec<bool>> = (program.bodies.iter())
        .map(|b| {
            let on_states = |r: &OwnRule| crate::states::on_states(&program, &r.expr);
            b.invariants.iter().map(|r| !on_states(r)).collect()
        })
        .collect();
    for (bodies, data) in program.bodies.iter_mut().zip(on_data) {
        for (rule, data) in bodies.invariants.iter_mut().zip(data) {
            rule.data = data;
        }
    }
    program.invariants = typed.invariants;
    program.agreements = typed.agreements;
    program.refinements = typed.refinements;
    program.value_fields = typed.value_fields;
    program.one_use = typed.one_use;
    program.named_at = typed.named_at;
    // A function type is a choice, with a case for each function that is a
    // value of it somewhere, which holds what that function reads of where it
    // was written (SPEC.md §7.50.5). The choices follow the declared ones, the
    // values the shapes.
    for (value, types) in program.values.iter_mut().zip(&program.value_fields) {
        for (field, ty) in value.fields.iter_mut().zip(types) {
            if !function_types(ty).is_empty() {
                field.ty = ty.erased();
            }
        }
    }
    for (choice, types) in program.choices.iter_mut().zip(typed.choice_cases) {
        for (case, ty) in choice.cases.iter_mut().zip(&types) {
            if !function_types(ty).is_empty() {
                *case = ty.erased();
            }
        }
        choice.typed = types;
    }
    for (name, fields, refined) in typed.kept.values {
        program.values.push(ValueDecl { name, fields });
        program.value_fields.push(refined);
    }
    for (name, cases) in typed.kept.choices {
        (program.choices).push(core::ChoiceDecl::of_values(name, cases));
    }
    // One that no function is of yet has no case: an engine is written before
    // any definition.
    let mut named: Vec<String> = Vec::new();
    let cases = program.choices.iter().flat_map(|c| &c.typed);
    for ty in program.value_fields.iter().flatten().chain(cases) {
        named.extend(function_types(ty));
    }
    let bodies = (program.bodies.iter_mut())
        .flat_map(|b| b.actions.iter_mut().chain(b.deletions.iter_mut()));
    for function in (program.functions.iter_mut())
        .chain(&mut program.commands)
        .chain(bodies)
    {
        let refined = &mut function.refined;
        for ty in (refined.params.iter_mut())
            .chain(&mut refined.lets)
            .chain(&mut refined.result)
        {
            *ty = ty.kept();
            named.extend(function_types(ty));
        }
    }
    for ty in (program.agreements.iter_mut()).flat_map(|a| &mut a.params) {
        *ty = ty.kept();
        named.extend(function_types(ty));
    }
    for name in named {
        if !program.choices.iter().any(|c| c.name == name) {
            (program.choices).push(core::ChoiceDecl::of_values(name, Vec::new()));
        }
    }
    program.aggregate_fields = program
        .aggregates
        .iter()
        .map(|a| {
            typed
                .aggregate_fields
                .get(&a.name)
                .cloned()
                .unwrap_or_default()
        })
        .collect();
    let shape_of = |name: &str| typed.refined_shapes.get(name).cloned().unwrap_or_default();
    program.aggregate_shapes = program
        .aggregates
        .iter()
        .map(|a| shape_of(&a.name))
        .collect();
    program.entity_shapes = program.entities.iter().map(|e| shape_of(&e.name)).collect();
    program.members = program.members();
    crate::texts::once(&mut program);
    program.held = crate::held::settle(&mut program);
    program.command_runs = command_runs(files, &program);
    program
}

/// The function types in a type of the run form, each by the name of its
/// choice (SPEC.md §7.50.5).
fn function_types(ty: &Ty) -> Vec<String> {
    match ty {
        Ty::Choice(name) if name.starts_with("function(") => vec![name.clone()],
        Ty::List(inner) | Ty::Option(inner) => function_types(inner),
        _ => Vec::new(),
    }
}

/// The commands as the run form gives them (SPEC.md §7.26.8).
fn command_runs(files: &[File<'_>], program: &Program) -> Vec<CommandRun> {
    let uses: HashMap<&str, Vec<String>> = files
        .iter()
        .filter_map(|f| f.syntax.command.as_ref())
        .map(|c| {
            let names = c
                .body
                .uses
                .iter()
                .flat_map(|u| &u.names)
                .map(|n| n.text.clone())
                .collect();
            (c.name.text.as_str(), names)
        })
        .collect();
    program
        .commands
        .iter()
        .map(|command| CommandRun {
            name: command.name.clone(),
            params: command
                .params
                .iter()
                .zip(&command.refined.params)
                .map(|(param, ty)| BoundaryParam {
                    name: param.name.clone(),
                    ty: param.ty.clone(),
                    checked: ty.clone(),
                    type_name: ty.text(),
                    unreadable: is_one_word(ty).then(|| unreadable(ty)),
                })
                .collect(),
            uses: uses.get(command.name.as_str()).cloned().unwrap_or_default(),
            let_types: command.let_types.clone(),
            body: command.body.clone(),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::to_int;

    /// Lean reads the run form: it has nothing of where things are written.
    #[test]
    fn places_are_not_in_the_run_form() {
        use super::{Expr, Places};
        let one = || Box::new(Expr::Int(1));
        let places = || Places(vec![0, 1]);
        let said = |e: Expr| serde_json::to_string(&e).unwrap();
        assert_eq!(said(Expr::ToInt(one(), places())), r#"{"toInt":{"int":1}}"#);
        assert_eq!(
            said(Expr::Remainder(one(), one(), places())),
            r#"{"remainder":[{"int":1},{"int":1}]}"#
        );
    }

    /// What a slot is made reads the parameters outside of the item, also in it: with
    /// an entity in place of its identity a proof stopped (state_differential.rs).
    #[test]
    fn a_slot_in_an_item_reads_the_parameters_outside() {
        use super::Expr;
        let item = |inside: Expr| Expr::of_every_entity(Expr::Param(1), "Line", inside);
        let read = |of: Expr, by: Expr| of.substitute(&Expr::Param, &|_| by.clone());
        assert_eq!(
            read(item(item(Expr::Let(0))), Expr::Param(1)),
            item(item(Expr::Param(3)))
        );
    }

    #[test]
    fn what_a_program_declares_is_run_by_its_name() {
        let name = |name: &str| super::export_name(name);
        assert_eq!(name("total").as_deref(), Some("total"));
        assert_eq!(name("first.function\u{E000}").as_deref(), Some("first"));
        assert_eq!(
            name("Int.zero\u{E000}").as_deref(),
            Some("Int.zero\u{E000}")
        );
        assert_eq!(name("howTrue.constant").as_deref(), Some("howTrue"));
        assert_eq!(name("howTrue.constant.lambda1"), None);
        assert_eq!(name("go.lambda1"), None);
        assert_eq!(name("Int.zero.lambda1"), None);
        assert_eq!(name("all.function.function<Int>(go.lambda1)"), None);
        assert_eq!(name("compose<Int>(go.lambda1)"), None);
    }

    #[test]
    fn to_int_reads_what_the_compiled_program_reads() {
        assert_eq!(to_int("42"), Some(42));
        assert_eq!(to_int(" \t-7\r\n"), Some(-7));
        assert_eq!(to_int("007"), Some(7));
        assert_eq!(to_int("-0"), Some(0));
        assert_eq!(to_int("9223372036854775807"), Some(i64::MAX));
        assert_eq!(to_int("-9223372036854775808"), Some(i64::MIN));
        for not_a_number in [
            "",
            "  ",
            "-",
            "+5",
            "1 2",
            "1.5",
            "abc",
            "--1",
            "9223372036854775808",
            "-9223372036854775809",
            "\u{a0}1",
        ] {
            assert_eq!(to_int(not_a_number), None, "{not_a_number:?}");
        }
    }
}
