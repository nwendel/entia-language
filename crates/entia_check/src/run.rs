//! The run form of a checked program (SPEC.md §11.3): Core with the data
//! that execution needs. Every public action is given as its expansion
//! (SPEC.md §7.13.3) with parameters, field edits, supplied and carried
//! state fields and failure payloads; commands are given with their
//! literals typed. The code generator (`entia_codegen`) compiles this form.

use crate::File;
use crate::core::{self, Declared, Dimension, EntityDecl, Field, Names, TagExpr, Ty, ValueDecl};
use entia_diagnostics::{Position, Span};
use entia_syntax::ast::{
    Action as AstAction, ActionKind, Command, DeletionUse, Expr as AstExpr, FieldEdit, FieldInit,
    LineChange, Literal, LiteralKind, Move as AstMove, Stmt as AstStmt, StmtKind,
};
use serde::Serialize;
use std::collections::HashMap;

/// A value an action writes: a parameter, a parameter wrapped into an
/// `Option` field (SPEC.md §7.12.2), or, for a list field of an entity,
/// the list before the step with a parameter appended or with its first
/// element equal to the parameter removed (SPEC.md §7.14.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Val {
    Param(usize),
    /// A value the action worked out, in this let slot (SPEC.md §7.12.11).
    Let(usize),
    /// Inside `ForEach`: the value the action worked out for the loop's
    /// entity, in the table of this let slot (SPEC.md §7.12.13).
    Each(usize),
    Some(usize),
    Appended(usize),
    Removed(usize),
}

/// How a field of a target state is filled (SPEC.md §7.12.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Fill {
    Param(usize),
    /// A value the action worked out, in this let slot (SPEC.md §7.12.11).
    Let(usize),
    /// The field of the same name in the state the dimension is in.
    Carry,
    /// For an `Option<T>` field that not every source has with that type:
    /// the field of the same name in the state the dimension is in, as it
    /// is when it is an `Option<T>`, wrapped when it is a `T`, and `None`
    /// when that state has no such field.
    CarryOption,
    /// `field := field else fallback` (SPEC.md §7.12.3.2): the field of
    /// the same name in the state the dimension is in, when it holds
    /// something (what it holds, for a `T` field), and otherwise the
    /// fallback worked out in this let slot.
    CarryElse(usize),
    /// Inside `ForEach`: the value the action worked out for the loop's
    /// entity, in the table of this let slot, which holds an option per
    /// entity, something for each entity in one of the move's sources
    /// (SPEC.md §7.12.13).
    Each(usize),
    /// Inside `ForEach`: `CarryElse` with the fallback the action worked
    /// out for the loop's entity, as in `Each`.
    CarryElseEach(usize),
}

/// A member of an expanded body. Inside `ForEach`, `Move` and `Set` change
/// the loop's entity and a `Move` is a filter (SPEC.md §7.14.4). `list`
/// indexes the aggregate's owned lists; `field` its fields (in `At` and
/// `ForEach`, the entity's fields).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Stmt {
    /// Works out `value` into let slot `slot` (SPEC.md §7.12.11). Every value
    /// is worked out before any change is made (§12.3).
    Let {
        slot: usize,
        value: Expr,
    },
    Move {
        dim: usize,
        sources: Vec<usize>,
        target: usize,
        fill: Vec<Fill>,
    },
    Set {
        field: usize,
        value: Val,
    },
    /// `field.append(param)` on a list that is not owned.
    Append {
        field: usize,
        param: usize,
    },
    /// `field.remove(param)` on a list that is not owned.
    Remove {
        field: usize,
        param: usize,
    },
    /// `lines.append(param)` on an owned list.
    Add {
        list: usize,
        param: usize,
    },
    /// `lines[key].deletion()` on an owned list: the
    /// entity must satisfy `guard`, the deletion's `requires` (SPEC.md
    /// §7.25.2), read with `Line` atoms on the entity's dimensions.
    /// `rules` are those rules one by one, for the `broken` list of
    /// `NotEnabled` (SPEC.md §7.15.1); `guard` is their conjunction.
    Drop {
        list: usize,
        key: usize,
        guard: TagExpr,
        deletion: String,
        rules: Vec<NamedRule>,
    },
    /// `lines[key].change`: `change` is a `Move` or a `Set` on the entity.
    At {
        list: usize,
        key: usize,
        change: Box<Stmt>,
    },
    /// `for each` over the owned list `list`. Before any change is made
    /// (SPEC.md §7.12.13), each of `values` is worked out for every entity
    /// of the list as it is before the step, in list order; inside `body`,
    /// `Val::Each` reads the one of the entity the loop is at.
    ForEach {
        list: usize,
        body: Vec<Stmt>,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        values: Vec<EachValue>,
        /// The loop's number at any depth (Lean `loopPaths`): its list for
        /// a loop over an owned list of the aggregate, after those for a
        /// loop nested in one, by which its `Data` atoms and the values it
        /// reads name it (SPEC.md §7.12.13).
        #[serde(rename = "loop")]
        number: usize,
    },
    /// `if` (SPEC.md §7.7.1): `cond` reads the states before the step;
    /// its parts on data are `Data` atoms inside `for each` and `Value`
    /// atoms outside, worked out before the step.
    If {
        cond: TagExpr,
        then: Vec<Stmt>,
        #[serde(rename = "else")]
        otherwise: Vec<Stmt>,
    },
}

/// A value a loop works out for each of its entities (SPEC.md §7.12.13):
/// let slot `slot` holds them, one per entity. In `value`, `Param 0` is
/// the entity before the step and `Param k+1` the parameter `k` of the
/// action's data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EachValue {
    pub slot: usize,
    pub value: Expr,
    /// The value for one entity of the innermost loop as an expression of
    /// the action's data, where that entity is the parameter `param` and
    /// the entities of the loops around it the parameters in `chain`.
    #[serde(skip)]
    pub local: Expr,
    #[serde(skip)]
    pub param: usize,
    /// The loops nested in the loop around the value, at any depth
    /// (SPEC.md §7.12.13; empty for a value of the loop's own entities),
    /// which `value` gives per entity of each nested loop's list as a
    /// list: per nested loop from the outermost in, the field of
    /// the entity around it that holds its list and the parameter of the
    /// action's data that is its entity.
    #[serde(skip)]
    pub chain: Vec<(usize, usize)>,
}

/// A value a loop works out for each of its entities, at any depth: its
/// let slot, the parameter that is the entity, and the loops around it
/// below the outermost (SPEC.md §7.12.13, `ActionData::each`).
pub type LoopValue = (usize, usize, Vec<(usize, usize)>);

/// The data of a change action as the checker typed it (SPEC.md §7.12.11).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActionData {
    pub aggregate: String,
    pub action: String,
    /// What the proofs read: a function of the aggregate before the step
    /// (parameter 0) and the action's parameters, whose `requires` are the
    /// rules on data and whose body works out every value.
    pub function: Function,
    /// Each value in the order the action's body has it (`let`s, values
    /// after `:=`, conditions on data), with its let slot.
    pub values: Vec<(usize, Expr)>,
    /// The let slots that hold the fallback of `field := field else
    /// fallback` in a move (SPEC.md §7.12.3.2): such a field is carried
    /// from the state the dimension is in, or is the fallback.
    pub carried: Vec<usize>,
    /// The fields of states the values read, after the action's own
    /// parameters (SPEC.md §7.12.12).
    pub reads: Vec<StateRead>,
    /// The moves checked before any value is worked out (SPEC.md
    /// §7.12.12).
    pub checks: Vec<MoveCheck>,
    /// Of a constructor (SPEC.md §7.25.1): the let slot of each value
    /// given after `:=`, by its field's name, or `dimension.field` for a
    /// field of a start state.
    pub named: Vec<(String, usize)>,
    /// The let slots a loop works out for each of its entities, at any
    /// depth (SPEC.md §7.12.13): the let slot, the parameter of `function`
    /// that is that entity, and per loop it is nested in below the
    /// outermost, from the outermost in, the parameter that is that loop's
    /// entity and the field of the entity around it that holds its list
    /// (empty for a loop over an owned list).
    pub each: Vec<LoopValue>,
    /// Of a constructor with `if` (SPEC.md §7.57): the let slots of the
    /// conditions on the way to this return, each `true` there.
    pub path: Vec<usize>,
    /// Of a constructor with `if`: the data of its returns after the first,
    /// each in let slots of its own.
    pub others: Vec<ActionData>,
    /// Of a constructor with `if`: its whole body as one function, whose
    /// branches return; what the prover proves the rules of the values in.
    pub checked: Option<Function>,
}

/// A field of the state a dimension is in before the step, read by name in
/// an action's values (SPEC.md §7.12.12): per state of the dimension, the
/// field's index among that state's fields and whether it is an option;
/// none for a state that has no such field. With `unwrap` the value is the
/// field itself (every state the dimension can be in has it, not as an
/// option); otherwise it is an option: an option field as it is, a plain
/// one wrapped, and none for a state without it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StateRead {
    pub dim: usize,
    pub states: Vec<Option<(usize, bool)>>,
    pub unwrap: bool,
}

/// A move of the aggregate's dimension `dim` from `sources` to `target`,
/// as written at the top of an action's body: when the dimension is in
/// none of the sources the action fails `NotEnabled` before its values
/// are worked out (SPEC.md §7.12.12).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MoveCheck {
    pub dim: usize,
    pub sources: Vec<usize>,
    pub target: usize,
}

/// A `requires` rule by name, for the `broken` list of `NotEnabled`
/// (SPEC.md §7.15.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NamedRule {
    pub name: String,
    /// The private action the rule is written in, when an expansion calls
    /// one (SPEC.md §7.13.3); `None` for the action's own rules.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub action: Option<String>,
    /// The rule as a condition (SPEC.md §7.7.1): its tests of states as
    /// they are, its part on data a `Value(k)` atom, the `Bool` that
    /// `rules[k]` of its action or constructor comes to before the step.
    pub cond: TagExpr,
}

/// A public change or delete action as its expansion.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Action {
    pub name: String,
    pub params: Vec<Field>,
    pub delete: bool,
    /// The `requires` rules of the expansion, one by one, in expansion
    /// order; all must hold.
    pub guards: Vec<NamedRule>,
    /// The parts on data of the rules (SPEC.md §7.7.1, §7.12.1): each an
    /// expression of the data function's parameters, worked out before
    /// the step; `Value(k)` in a guard reads `rules[k]`.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub rules: Vec<Expr>,
    pub body: Vec<Stmt>,
    /// The action's data (SPEC.md §7.12.11): what the code generator
    /// and the proofs read of its values.
    #[serde(skip)]
    pub data: Option<Function>,
    /// The tests of states that rules and conditions mixing states and
    /// data read, on the aggregate before the step: the `Bool` parameters
    /// of the data after the action's own (SPEC.md §7.7.1).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub tests: Vec<TagExpr>,
    /// The fields of states the values read (SPEC.md §7.12.12).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub reads: Vec<StateRead>,
    /// The moves checked before the values (SPEC.md §7.12.12).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub checks: Vec<MoveCheck>,
    /// The conditions on data inside loops nested in a loop (SPEC.md
    /// §7.56): where each is written, and its `Data` atom (the loop's
    /// number, and the argument that holds the condition's values: the
    /// let slot after the action's parameters, as Lean reads it). The
    /// levels of entities name them so (`core::elaborate`).
    #[serde(skip)]
    pub nested_conditions: Vec<(Position, TagExpr)>,
}

/// The start state of one dimension and the parameter of each of its fields.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Start {
    pub state: usize,
    pub fields: Vec<usize>,
}

/// A `new` action: the value of every field and the start of every
/// dimension (SPEC.md §7.12.4).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Create {
    pub name: String,
    pub params: Vec<Field>,
    /// Per field its value: a parameter or a let slot.
    pub fields: Vec<Val>,
    /// Per dimension its start state; a field of it past the parameters
    /// is let slot `p - params` (SPEC.md §7.25.1).
    pub start: Vec<Start>,
    /// The `requires` rules, all on data (SPEC.md §7.25.1): every one is
    /// read, the broken ones are named.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub guards: Vec<NamedRule>,
    /// The parts on data of the rules, as in [`Action::rules`]: a
    /// constructor's rules are all on data.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub rules: Vec<Expr>,
    /// The values the constructor works out, let slot by let slot, after
    /// the rules hold and before the aggregate is made.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub lets: Vec<Expr>,
    /// The rules and values as a function of the parameters: what the code
    /// generator and the proofs read (SPEC.md §7.25.1).
    #[serde(skip)]
    pub data: Option<Function>,
    /// Of a constructor with `if` (SPEC.md §7.57): the let slots of the
    /// conditions on the way to this return. As the values are worked out,
    /// one of them that is `false` leaves this return for the next one.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<usize>,
    /// Of a constructor with `if`: its other returns, by their place among
    /// the creates, tried in order when the way to this one does not hold.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub next: Vec<usize>,
    /// One of the `next` returns of a constructor: not one a command calls.
    #[serde(skip)]
    pub alternative: bool,
    /// Of a constructor with `if`: its whole body as one function, what the
    /// prover proves the rules of its values in (`data` then only works
    /// the first return out).
    #[serde(skip)]
    pub checked: Option<Function>,
}

impl Create {
    /// What must hold of the let slots for the aggregate to be this
    /// return's: every condition on the way to it (SPEC.md §7.57).
    pub fn way(&self) -> Expr {
        let mut slots = self.path.iter().rev();
        match slots.next() {
            None => Expr::Bool(true),
            Some(last) => slots.fold(Expr::Let(*last), |rest, k| {
                Expr::And(Box::new(Expr::Let(*k)), Box::new(rest))
            }),
        }
    }
}

/// An invariant of an aggregate that reads data (SPEC.md §7.44). `Param k`
/// in `expr` is the aggregate's field `k`; the parameters after the
/// fields are its tests of the aggregate's states, in order.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DataInvariant {
    pub name: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub tests: Vec<TagExpr>,
    pub expr: Expr,
    #[serde(skip)]
    pub refined: Refined,
    #[serde(skip)]
    pub path: String,
    /// The places of its `At` expressions.
    #[serde(skip)]
    pub sites: Vec<Span>,
}

/// An invariant that reads data, at some values: `args` are the
/// aggregate's fields and then the invariant's tests of states, as
/// expressions of a step's parameters and let slots (SPEC.md §7.44.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RuleAt {
    /// The invariant, among the aggregate's `rules`.
    pub rule: usize,
    pub args: Vec<Expr>,
}

/// What is proved of one constructor or one change action of an aggregate
/// that has invariants on data (SPEC.md §7.44.3): for all values of
/// `params` that keep their types' rules, `requires` and `holds`, after
/// `body` every one of `goals` holds, where the `Bool` in let slot `ok`
/// is true. Only the proofs read it; the Lean reference makes it again
/// from the rest of the run form and compares.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProofStep {
    /// The constructor or the action, by its name.
    pub action: String,
    /// A constructor: it has no aggregate before the step.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub create: bool,
    pub params: Vec<Field>,
    /// What is known before the step besides `holds`: the action's rules
    /// and the aggregate's invariants on its states.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<Expr>,
    /// The invariants on data that hold before the step.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub holds: Vec<RuleAt>,
    #[serde(rename = "letTypes")]
    pub let_types: Vec<Ty>,
    pub body: Vec<FnStmt>,
    /// The let slot that says whether the step is made: false where a
    /// move's dimension is in none of its sources.
    pub ok: usize,
    /// The invariants on data after the step.
    pub goals: Vec<RuleAt>,
    /// The types of the parameters with their refinements.
    #[serde(skip)]
    pub refined: Vec<Ty>,
    /// What an example calls each parameter; empty for one it does not
    /// show.
    #[serde(skip)]
    pub shown: Vec<String>,
    /// Per parameter that is the state of a dimension, the names of that
    /// dimension's states.
    #[serde(skip)]
    pub states: Vec<(usize, Vec<String>)>,
    /// The file of the constructor or action, and the place of its name.
    #[serde(skip)]
    pub path: String,
    #[serde(skip)]
    pub site: Span,
}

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
    pub creates: Vec<Create>,
    /// The constructors that make an `Unidentified<...>` (SPEC.md §7.34.2):
    /// `fields` has every field but the identity (`key`), in order.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub drafts: Vec<Create>,
    /// The public change and delete actions, in action order.
    pub actions: Vec<Action>,
    /// The invariants (Core, SPEC.md §7.8): the aggregate's own, then per
    /// owned list those of its entity as `Each`. Only checking a value an
    /// operation gives reads them (SPEC.md §7.37).
    #[serde(skip)]
    pub invariants: Vec<core::Invariant>,
    /// The invariants that read data (SPEC.md §7.44).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub rules: Vec<DataInvariant>,
    /// What is proved of them: one step per constructor, then one per
    /// change action, in the order of `creates`, `drafts` and `actions`
    /// (SPEC.md §7.44.3).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<ProofStep>,
    /// The same steps, also when the aggregate has no invariants that read
    /// data: what the runs that break an invariant of one of its entities
    /// are made of (SPEC.md §7.47.5). Only the proofs read them.
    #[serde(skip)]
    pub run_steps: Vec<ProofStep>,
    /// The states of the aggregate's own dimensions in the states the
    /// model checker reaches (SPEC.md §7.44.3): known before every change
    /// action's step. Empty when no model checker ran.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub reachable: Vec<Vec<usize>>,
    /// What is proved of the invariants of entities that read data, per
    /// change action and per owned list at any depth whose entity has
    /// some, when the action changes an entity there (SPEC.md §7.45.3).
    #[serde(rename = "entitySteps", skip_serializing_if = "Vec::is_empty")]
    pub entity_steps: Vec<EntityStep>,
}

/// The invariants of an entity that read data (SPEC.md §7.45) and what is
/// proved of its constructors.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntityRules {
    /// The entity, by its index among the entities.
    pub entity: usize,
    pub rules: Vec<DataInvariant>,
    /// Its constructors: every field is a parameter, every dimension starts
    /// in the state named (SPEC.md §7.25.1). Nothing else of them is in the
    /// run form: a command makes its entities from literals (§7.16.3).
    pub creates: Vec<Create>,
    /// One step per constructor, in order.
    pub steps: Vec<ProofStep>,
}

/// What is proved of a change action for the entities of one owned list
/// (SPEC.md §7.45.3): `path` is the list, an owned list of the aggregate
/// and then of the entity before it, each by its index among the owned
/// lists of its owner.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntityStep {
    /// The entity, by its index among the entities.
    pub entity: usize,
    pub path: Vec<usize>,
    pub step: ProofStep,
}

/// A command's call of a constructor of an entity that has `requires`
/// (SPEC.md §7.45.4): its rules are proved for the literals given.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntityUse {
    /// `OrderLine.create`, for the message.
    pub constructor: String,
    /// The parameters, with their refinements.
    pub params: Vec<Field>,
    pub refined: Vec<Ty>,
    /// The rules, as expressions of the parameters.
    pub rules: Vec<Requires>,
    /// Per parameter the literal given, as an expression; `None` for one
    /// that is not a plain literal (an entity, a reference to an
    /// aggregate), about which the proof knows only its type.
    pub args: Vec<Option<Expr>>,
    /// The command's file and the place of the constructor's name.
    pub path: String,
    pub site: Span,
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

/// A literal, typed by the parameter it is given for (SPEC.md §7.16.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Lit {
    Bool(bool),
    Int(i64),
    /// A `String`, `Decimal`, `Date` or `Instant`, as its text.
    Text(String),
    None,
    Some(Box<Lit>),
    List(Vec<Lit>),
    /// A value: its fields in declaration order.
    Record(Vec<Lit>),
    /// An entity (SPEC.md §7.25.1): its fields in declaration order and,
    /// per dimension, the start state its constructor names with that
    /// state's fields.
    Entity {
        fields: Vec<Lit>,
        dims: Vec<LitState>,
    },
}

/// The state of one dimension of an entity literal, with its fields.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LitState {
    pub state: usize,
    pub fields: Vec<Lit>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Step {
    /// `let x = Aggregate.create(args)`: `bind` is the let's index.
    Create {
        bind: usize,
        aggregate: usize,
        create: usize,
        args: Vec<Lit>,
    },
    /// `x.action(args)`.
    Call {
        target: usize,
        aggregate: usize,
        action: usize,
        args: Vec<Lit>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RunCommand {
    pub name: String,
    /// Per let, the index of its aggregate.
    pub lets: Vec<usize>,
    pub steps: Vec<Step>,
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
    },
    /// A new value: its fields in declaration order.
    Record {
        value: usize,
        fields: Vec<Expr>,
    },
    /// A copy of the value `base` (of the value type `value`) with fields
    /// replaced.
    With {
        base: Box<Expr>,
        value: usize,
        fields: Vec<(usize, Expr)>,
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
    },
    Neg {
        dec: bool,
        of: Box<Expr>,
    },
    Arith {
        op: ArithOp,
        dec: bool,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Order {
        op: OrderOp,
        dec: bool,
        left: Box<Expr>,
        right: Box<Expr>,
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
    },
    /// The list `of` with `item` after its items (SPEC.md §7.40.3).
    ListAppend {
        element: Ty,
        of: Box<Expr>,
        item: Box<Expr>,
    },
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    /// `remainder(a, b)` (SPEC.md §7.26.7): the `r` with `0 <= r < b` such
    /// that `a - r` is a multiple of `b`. Called only with `b > 0`.
    Remainder(Box<Expr>, Box<Expr>),
    /// `isInt(text)` (SPEC.md §7.27.2): whether the text says a whole
    /// number.
    IsInt(Box<Expr>),
    /// `toInt(text)` (SPEC.md §7.27.2): the whole number the text says.
    /// Called only where `isInt(text)` is proved.
    ToInt(Box<Expr>),
    /// A text with names inside (SPEC.md §7.30.3): the parts, each a
    /// `String`, an `Int` or a `Bool`, as text one after the other.
    Join(Vec<Expr>),
    /// `name is none` (SPEC.md §7.27.3): whether the option holds nothing.
    IsNone(Box<Expr>),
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
    /// A field of an aggregate in a command with effects (SPEC.md §7.28.2),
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
    },
    /// The position, from 0, of the first entity of the list `of` whose
    /// identity is `key`; -1 when there is none (SPEC.md §7.45.9). `field`
    /// is the identity among the entity's fields. Only proof steps have
    /// it.
    ListFind {
        of: Box<Expr>,
        entity: String,
        field: usize,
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
    /// The entity `of` with its dimension `dim` in the state `target`, one
    /// without fields (SPEC.md §7.45.9). Only proof steps have it.
    EntityMove {
        of: Box<Expr>,
        entity: String,
        dim: usize,
        target: usize,
    },
    /// The list `of` without its item at `position` (from 0) (SPEC.md
    /// §7.45.9). Only proof steps have it.
    ListRemoveAt {
        of: Box<Expr>,
        position: Box<Expr>,
    },
    /// Every item of the list `of` made into `item`, which reads the item
    /// as parameter 0 and the parameters around it after it (SPEC.md
    /// §7.45.9). Only proof steps have it.
    ListMap {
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
    /// What the choice `of` holds, where a `when` told that it holds its
    /// case `case` (SPEC.md §7.29.5).
    CaseOf {
        of: Box<Expr>,
        case: usize,
    },
}

impl Expr {
    /// The expression with every parameter `k` it reads made `f(k)`. In the
    /// `item` of `ListUpdate` and `ListMap`, parameter 0 is the item and the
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
    /// of `ListUpdate` and `ListMap`, parameter 0 stays the item and `f(k)`
    /// is read there with its parameters one place further on.
    pub fn substitute(&self, f: &dyn Fn(usize) -> Expr, l: &dyn Fn(usize) -> Expr) -> Expr {
        let m = |e: &Expr| Box::new(e.substitute(f, l));
        let all = |es: &[Expr]| es.iter().map(|e| e.substitute(f, l)).collect::<Vec<_>>();
        let pairs = |es: &[(usize, Expr)]| {
            es.iter()
                .map(|(k, e)| (*k, e.substitute(f, l)))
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
            Box::new(e.substitute(&inner, l))
        };
        match self {
            Expr::Param(k) => f(*k),
            Expr::Bool(_) | Expr::Int(_) | Expr::Text(_) | Expr::Dec(_) | Expr::None { .. } => {
                self.clone()
            }
            Expr::Let(k) => l(*k),
            Expr::Some(e) => Expr::Some(m(e)),
            Expr::List { element, items } => Expr::List {
                element: element.clone(),
                items: all(items),
            },
            Expr::Record { value, fields } => Expr::Record {
                value: *value,
                fields: all(fields),
            },
            Expr::With {
                base,
                value,
                fields,
            } => Expr::With {
                base: m(base),
                value: *value,
                fields: pairs(fields),
            },
            Expr::Shape { of, shape, fields } => Expr::Shape {
                of: m(of),
                shape: *shape,
                fields: fields.clone(),
            },
            Expr::At { site, of } => Expr::At {
                site: *site,
                of: m(of),
            },
            Expr::Field { of, value, field } => Expr::Field {
                of: m(of),
                value: *value,
                field: *field,
            },
            Expr::Call { function, args } => Expr::Call {
                function: *function,
                args: all(args),
            },
            Expr::Neg { dec, of } => Expr::Neg {
                dec: *dec,
                of: m(of),
            },
            Expr::Arith {
                op,
                dec,
                left,
                right,
            } => Expr::Arith {
                op: *op,
                dec: *dec,
                left: m(left),
                right: m(right),
            },
            Expr::Order {
                op,
                dec,
                left,
                right,
            } => Expr::Order {
                op: *op,
                dec: *dec,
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
            } => Expr::ListAt {
                element: element.clone(),
                of: m(of),
                position: m(position),
            },
            Expr::ListAppend { element, of, item } => Expr::ListAppend {
                element: element.clone(),
                of: m(of),
                item: m(item),
            },
            Expr::And(a, b) => Expr::And(m(a), m(b)),
            Expr::Or(a, b) => Expr::Or(m(a), m(b)),
            Expr::Implies(a, b) => Expr::Implies(m(a), m(b)),
            Expr::Remainder(a, b) => Expr::Remainder(m(a), m(b)),
            Expr::IsInt(e) => Expr::IsInt(m(e)),
            Expr::ToInt(e) => Expr::ToInt(m(e)),
            Expr::Join(es) => Expr::Join(all(es)),
            Expr::IsNone(e) => Expr::IsNone(m(e)),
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
            Expr::EntityWith { of, entity, fields } => Expr::EntityWith {
                of: m(of),
                entity: entity.clone(),
                fields: pairs(fields),
            },
            Expr::ListFind {
                of,
                entity,
                field,
                key,
            } => Expr::ListFind {
                of: m(of),
                entity: entity.clone(),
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
            } => Expr::EntityMove {
                of: m(of),
                entity: entity.clone(),
                dim: *dim,
                target: *target,
            },
            Expr::ListRemoveAt { of, position } => Expr::ListRemoveAt {
                of: m(of),
                position: m(position),
            },
            Expr::ListMap { of, item: i } => Expr::ListMap {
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
            Expr::CaseOf { of, case } => Expr::CaseOf {
                of: m(of),
                case: *case,
            },
        }
    }
}

impl Program {
    /// The rules a value of type `ty` must keep, base-most refinement
    /// first, each in the order declared: name and index among the
    /// invariants (SPEC.md §7.26.6).
    pub fn rule_chain(&self, ty: &Ty) -> Vec<(String, usize)> {
        let mut out = Vec::new();
        self.rule_chain_into(ty, &mut out);
        out
    }

    fn rule_chain_into(&self, ty: &Ty, out: &mut Vec<(String, usize)>) {
        let Ty::Refined { name, .. } = ty else {
            return;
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

/// Whether an argument from outside can be read as a value of this type
/// (SPEC.md §7.26.4, §7.52.1).
pub fn readable(ty: &Ty) -> bool {
    matches!(ty.plain(), Ty::Int | Ty::String | Ty::Bool) || matches!(ty, Ty::Identity { .. })
}

/// The name of a type a parameter of a command with effects may have
/// (SPEC.md §7.26.4).
pub fn readable_type_name(ty: &Ty) -> String {
    match ty {
        Ty::Refined { name, .. } => name.clone(),
        Ty::Identity { entity, .. } => format!("Identity<{entity}>"),
        Ty::Int => "Int".to_string(),
        Ty::String => "String".to_string(),
        Ty::Bool => "Bool".to_string(),
        other => unreachable!("a readable type, not {other:?}"),
    }
}

/// Whether the run form carries what a command with effects does: not yet
/// when it has a statement of SPEC.md §7.28 (§7.28.8).
pub fn carried(command: &Function, commands: &[Function]) -> bool {
    fn plain(body: &[FnStmt], commands: &[Function], seen: &mut Vec<String>) -> bool {
        body.iter().all(|statement| match statement {
            FnStmt::Create { .. }
            | FnStmt::Make { .. }
            | FnStmt::Act { .. }
            | FnStmt::Store { .. }
            | FnStmt::Identify { .. } => false,
            FnStmt::If {
                then, otherwise, ..
            } => plain(then, commands, seen) && plain(otherwise, commands, seen),
            FnStmt::For { body, .. } | FnStmt::Repeat { body } => plain(body, commands, seen),
            // A called command is carried when its own body is (SPEC.md §7.52).
            FnStmt::Command { command, .. } => {
                if seen.contains(command) {
                    return true;
                }
                seen.push(command.clone());
                commands
                    .iter()
                    .find(|c| &c.name == command)
                    .is_some_and(|c| plain(&c.body, commands, seen))
            }
            _ => true,
        })
    }
    plain(&command.body, commands, &mut vec![command.name.clone()])
}

/// The base of a parameter of a command with effects (SPEC.md §7.26.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Base {
    Int,
    String,
    Bool,
}

/// A rule of a parameter's type: `Param 0` in `expr` is the value.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Rule {
    pub name: String,
    pub expr: Expr,
}

/// A parameter of a command with effects as the run form gives it: what
/// reading its argument at the boundary needs (SPEC.md §7.26.6).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct BoundaryParam {
    pub name: String,
    /// The name of its type, as a broken invariant names it.
    pub type_name: String,
    /// `None` for a parameter that is not read from outside: the command
    /// runs only when another command calls it (SPEC.md §7.52.1).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<Base>,
    /// The rules of its type, base-most refinement first.
    pub rules: Vec<Rule>,
}

/// A command with effects in the run form (SPEC.md §7.26, §11.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EffectCommand {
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
    pub expr: Expr,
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
    /// `Console.write(text)` in a command with effects (SPEC.md §7.26.5).
    Write(Expr),
    /// `Console.ask(question)` whose answer, the line read as the text it
    /// is, goes in the let slot `slot` (SPEC.md §7.27.1).
    Ask {
        slot: usize,
        question: Expr,
    },
    /// `return` without a value: the command with effects ends (SPEC.md
    /// §7.26.4).
    Stop,
    /// A call of the command `command` from a command (SPEC.md §7.52): its
    /// arguments are computed, its body runs, and the value it gives, if
    /// any, goes in slot `slot`. A failure in it fails the caller.
    Command {
        #[serde(skip_serializing_if = "Option::is_none")]
        slot: Option<usize>,
        command: String,
        args: Vec<Expr>,
    },
    /// `repeat { body }` in a command with effects (SPEC.md §7.51): runs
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
    /// `let x := Aggregate.create(args)` in a command with effects (SPEC.md
    /// §7.28.2): the new aggregate, without an id, goes in slot `slot`.
    /// `create` indexes the aggregate's constructors in the run form.
    Create {
        slot: usize,
        aggregate: String,
        create: String,
        args: Vec<Expr>,
    },
    /// `let x := Entity.create(args)` in a command with effects (SPEC.md
    /// §7.54): the new entity goes in slot `slot`, or the constructor's
    /// failure ends the command. `create` names one of the entity's
    /// constructors in `Program::entity_creates`.
    Make {
        slot: usize,
        entity: String,
        create: String,
        args: Vec<Expr>,
    },
    /// `x.action(args)` on the aggregate in slot `slot`: the result
    /// replaces it, and a stored one goes to its store; a failure ends the
    /// command (SPEC.md §7.28.2, §7.28.3).
    Act {
        slot: usize,
        aggregate: String,
        action: String,
        args: Vec<Expr>,
    },
    /// An operation of a store (SPEC.md §7.28.3): `insert` takes the
    /// aggregate in `slot`; `get`, `exists` and `all` put their value in
    /// `slot`; `id` is the argument of `get` and `exists`.
    Store {
        store: String,
        op: crate::standard::StoreOp,
        slot: usize,
        aggregate: String,
        id: Option<Expr>,
    },
    /// `let x := withIdentity(unidentified, identity)` (SPEC.md §7.34.7):
    /// the aggregate in slot `source`, which has no identity, with
    /// `identity` as its identity goes in slot `slot`; it is not stored.
    Identify {
        slot: usize,
        source: usize,
        aggregate: String,
        identity: Expr,
    },
}

/// The name a function of the run form was declared with: a use of a
/// generic function is `pick<Int>` there (SPEC.md §7.22.5).
pub fn declared_name(name: &str) -> &str {
    name.split('<').next().unwrap_or(name)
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
        _ => return format!("`{name}`"),
    };
    let types: Vec<String> = types.iter().map(|t| format!("`{t}`")).collect();
    match types.len() {
        0 => format!("`{shown}`"),
        _ => format!("`{shown}` for {}", types.join(" and ")),
    }
}

const STANDARD_FILES: &str = ".entia/libraries/standard/";

fn not_standard(path: &str) -> bool {
    !path.replace('\\', "/").starts_with(STANDARD_FILES)
}

fn standard_file<S: serde::Serializer>(path: &str, s: S) -> Result<S::Ok, S::Error> {
    let path = path.replace('\\', "/");
    s.serialize_str(&path[STANDARD_FILES.len()..])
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
    /// The file, and the place in it of every `At` of this function. Only
    /// the file of a function of the standard library is written, as
    /// `standard` (its path there, such as `collections/all.function.List.function.entia`):
    /// the Lean audit checks the bodies of `all` and `any` (SPEC.md §7.7).
    #[serde(
        rename = "standard",
        serialize_with = "standard_file",
        skip_serializing_if = "not_standard"
    )]
    pub path: String,
    #[serde(skip)]
    pub sites: Vec<Span>,
    #[serde(rename = "letTypes")]
    pub let_types: Vec<Ty>,
    pub body: Vec<FnStmt>,
    /// For a command with effects, the effects of its `uses` block that
    /// have a `commit` block, in the order of the block: their commits run
    /// when the command ends well, before its deferred calls (SPEC.md
    /// §7.32.2).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub commits: Vec<String>,
    /// What only the proofs read (SPEC.md §7.23): the types with their
    /// refinements, and the places where a refinement's rules are proved.
    #[serde(skip)]
    pub refined: Refined,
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
}

/// An invariant of a value (SPEC.md §7.19.1): `Param k` in `expr` is the
/// value's field `k`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Invariant {
    /// The value, or with `refinement` the refinement, whose invariant
    /// this is. In a refinement's invariant `Param 0` is the value itself.
    pub value: usize,
    #[serde(skip)]
    pub refinement: bool,
    #[serde(skip)]
    pub refined: Refined,
    pub name: String,
    pub expr: Expr,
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
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct Program {
    pub values: Vec<ValueDecl>,
    /// The choices, in path order (SPEC.md §7.29.8).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub choices: Vec<core::ChoiceDecl>,
    pub entities: Vec<EntityDecl>,
    pub aggregates: Vec<Aggregate>,
    pub commands: Vec<RunCommand>,
    pub functions: Vec<Function>,
    /// The commands with effects (SPEC.md §7.26), each as a function
    /// whose parameters are the command's and whose `result` means
    /// nothing.
    #[serde(skip)]
    pub effect_commands: Vec<Function>,
    /// The same commands as an external executor reads them (SPEC.md
    /// §7.26.8): with what reading their arguments needs.
    #[serde(rename = "effectCommands", skip_serializing_if = "Vec::is_empty")]
    pub effect_runs: Vec<EffectCommand>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<Invariant>,
    /// The refinements, in path order (SPEC.md §7.23): only the proofs
    /// read them.
    #[serde(skip)]
    pub agreements: Vec<Agreement>,
    #[serde(skip)]
    pub refinements: Vec<core::Refinement>,
    /// The field types of the values and then the shapes, as in `values`
    /// but with their refinements: only the proofs read them.
    #[serde(skip)]
    pub value_fields: Vec<Vec<Ty>>,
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
    /// The constructors of every entity, as in `EntityRules::creates`:
    /// only the proofs read them, to make the entities a run that breaks
    /// an invariant gives its calls (SPEC.md §7.47.1).
    #[serde(skip)]
    pub entity_creates: Vec<Vec<Create>>,
    /// The entities that have invariants that read data (SPEC.md §7.45).
    #[serde(rename = "entityRules", skip_serializing_if = "Vec::is_empty")]
    pub entity_rules: Vec<EntityRules>,
    /// The calls of constructors of entities with rules in commands: only
    /// the proofs read them (SPEC.md §7.45.4).
    #[serde(skip)]
    pub entity_uses: Vec<EntityUse>,
}

/// Elaborates an accepted program into its run form. Panics on a program
/// the checker rejected.
pub fn elaborate(files: &[File<'_>]) -> Program {
    let expanded = crate::combination::expand(files);
    let files = &expanded.files(files)[..];
    // The values made from values with type parameters (SPEC.md §7.49.6).
    let instances = crate::expand(files, crate::standard::load(), false);
    let files = &instances.files(files)[..];
    let declared: Declared<'_> = files
        .iter()
        .filter_map(|f| Some((f.path, f.syntax.decl.as_ref()?)))
        .filter_map(|(path, d)| d.name.as_ref().map(|n| (n.text.as_str(), (path, d))))
        .collect();
    let elaborated = core::elaborate_expanded(files);
    let core = elaborated.program;
    let mut values = core.values;
    values.extend(elaborated.shapes);
    let mut program = Program {
        values,
        choices: elaborated.choices,
        entities: core.entities,
        aggregates: Vec::new(),
        commands: Vec::new(),
        functions: Vec::new(),
        effect_commands: Vec::new(),
        effect_runs: Vec::new(),
        invariants: Vec::new(),
        agreements: Vec::new(),
        refinements: Vec::new(),
        value_fields: Vec::new(),
        aggregate_fields: Vec::new(),
        aggregate_shapes: Vec::new(),
        entity_shapes: Vec::new(),
        entity_creates: Vec::new(),
        entity_rules: Vec::new(),
        entity_uses: Vec::new(),
    };
    let typed = crate::typed_functions(files, &instances.stand_ins);
    // The constructors and deletions of entities (SPEC.md §7.25).
    let entity_actions = |kind: ActionKind| {
        files
            .iter()
            .filter_map(|f| f.syntax.action.as_ref())
            .filter(move |a| a.kind == kind)
            .filter(|a| program.entities.iter().any(|e| e.name == a.aggregate.text))
    };
    let deletions: HashMap<(String, String), &AstAction> = entity_actions(ActionKind::Delete)
        .map(|a| ((a.aggregate.text.clone(), a.name.text.clone()), a))
        .collect();
    // Every constructor of an entity as the run form gives it, as an
    // aggregate's (SPEC.md §7.25.1, §7.54), in path order.
    let no_actions: HashMap<&str, &AstAction> = HashMap::new();
    let made: Vec<((String, String), Create, Vec<Create>)> = entity_actions(ActionKind::New)
        .map(|a| {
            let entity = program
                .entities
                .iter()
                .find(|e| e.name == a.aggregate.text)
                .expect("filtered");
            let cx = Cx {
                declared: &declared,
                names: Names {
                    dims: &entity.dims,
                    lists: &[],
                },
                fields: &entity.fields,
                entities: &program.entities,
                by_name: &no_actions,
                deletions: &deletions,
                data: std::cell::Cell::new(None),
                values: std::cell::RefCell::new(std::collections::VecDeque::new()),
                each: std::cell::RefCell::new(std::collections::VecDeque::new()),
                under_data: std::cell::Cell::new(false),
                each_list: std::cell::Cell::new(0),
                each_path: std::cell::RefCell::new(Vec::new()),
                identity_supply: std::cell::RefCell::new(None),
                nested_conditions: std::cell::RefCell::new(Vec::new()),
            };
            let env: Env<'_> = a
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name.text.as_str(), i))
                .collect();
            let data = typed
                .action_data
                .iter()
                .find(|d| d.aggregate == a.aggregate.text && d.action == a.name.text);
            let mut others = Vec::new();
            let first = cx.creates(a, cx.params(a), &env, data, &mut others);
            (
                (a.aggregate.text.clone(), a.name.text.clone()),
                first,
                others,
            )
        })
        .collect();
    // The ones a command without effects can use, made from its literals
    // when it is checked: those that work nothing out (SPEC.md §7.16.3).
    let constructors: Constructors = entity_actions(ActionKind::New)
        .filter(|a| !crate::commands::works_out(a))
        .map(|a| {
            let entity = program
                .entities
                .iter()
                .find(|e| e.name == a.aggregate.text)
                .expect("filtered");
            let params: Vec<Field> = a
                .params
                .iter()
                .map(|p| Field {
                    name: p.name.text.clone(),
                    ty: core::ty(&declared, &p.ty),
                })
                .collect();
            let fields = entity
                .fields
                .iter()
                .map(|f| {
                    let init = a
                        .inits
                        .iter()
                        .find(|i| i.field.text == f.name)
                        .expect("a constructor sets every field");
                    core::position(params.iter().map(|p| &p.name), &init.param.text)
                })
                .collect();
            let starts = entity
                .dims
                .iter()
                .map(|d| {
                    let start = a
                        .starts
                        .iter()
                        .find(|s| s.dimension.text == d.name)
                        .expect("a constructor names every start state");
                    let state = core::position(d.states.iter().map(|s| &s.name), &start.state.text);
                    let supplied = d.states[state]
                        .fields
                        .iter()
                        .map(|f| {
                            let supply = start
                                .supplies
                                .iter()
                                .find(|i| i.field.text == f.name)
                                .expect("a start state's fields are supplied");
                            core::position(params.iter().map(|p| &p.name), &supply.param.text)
                        })
                        .collect();
                    (state, supplied)
                })
                .collect();
            (
                (a.aggregate.text.clone(), a.name.text.clone()),
                EntityConstructor {
                    params,
                    fields,
                    starts,
                },
            )
        })
        .collect();
    for aggregate in &core.aggregates {
        let actions: Vec<&AstAction> = files
            .iter()
            .filter_map(|f| f.syntax.action.as_ref())
            .filter(|a| a.aggregate.text == aggregate.name)
            .collect();
        let by_name: HashMap<&str, &AstAction> =
            actions.iter().map(|a| (a.name.text.as_str(), *a)).collect();
        let lists: Vec<usize> = aggregate
            .lists
            .iter()
            .map(|l| core::position(aggregate.fields.iter().map(|f| &f.name), &l.name))
            .collect();
        let cx = Cx {
            declared: &declared,
            names: Names {
                dims: &aggregate.dims,
                lists: &aggregate.lists,
            },
            fields: &aggregate.fields,
            entities: &program.entities,
            by_name: &by_name,
            deletions: &deletions,
            data: std::cell::Cell::new(None),
            values: std::cell::RefCell::new(std::collections::VecDeque::new()),
            each: std::cell::RefCell::new(std::collections::VecDeque::new()),
            under_data: std::cell::Cell::new(false),
            each_list: std::cell::Cell::new(0),
            each_path: std::cell::RefCell::new(Vec::new()),
            identity_supply: std::cell::RefCell::new(None),
            nested_conditions: std::cell::RefCell::new(Vec::new()),
        };
        let mut creates = Vec::new();
        let mut drafts = Vec::new();
        let mut create_others = Vec::new();
        let mut draft_others = Vec::new();
        let mut run_actions = Vec::new();
        for action in &actions {
            let params = cx.params(action);
            let env: Env<'_> = action
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name.text.as_str(), i))
                .collect();
            let constructor_data = || {
                typed
                    .action_data
                    .iter()
                    .find(|d| d.aggregate == aggregate.name && d.action == action.name.text)
            };
            match action.kind {
                ActionKind::New if action.wrapper.is_some() => {
                    let mut others = Vec::new();
                    drafts.push(cx.creates(action, params, &env, constructor_data(), &mut others));
                    if !others.is_empty() {
                        draft_others.push((drafts.len() - 1, others));
                    }
                }
                ActionKind::New => {
                    let mut others = Vec::new();
                    creates.push(cx.creates(action, params, &env, constructor_data(), &mut others));
                    if !others.is_empty() {
                        create_others.push((creates.len() - 1, others));
                    }
                }
                _ if action.private.is_some() => {}
                kind => {
                    let data = typed
                        .action_data
                        .iter()
                        .find(|d| d.aggregate == aggregate.name && d.action == action.name.text);
                    cx.data.set(data);
                    *cx.values.borrow_mut() = data
                        .map(|d| d.values.iter().cloned().collect())
                        .unwrap_or_default();
                    let mut guards = Vec::new();
                    cx.nested_conditions.borrow_mut().clear();
                    let body = cx.expand(action, &env, &params, &mut guards);
                    let nested_conditions = cx
                        .nested_conditions
                        .take()
                        .into_iter()
                        .map(|(at, list, slot)| (at, TagExpr::Data(list, params.len() + slot)))
                        .collect();
                    run_actions.push(Action {
                        name: action.name.text.clone(),
                        params,
                        delete: kind == ActionKind::Delete,
                        guards,
                        rules: data
                            .map(|d| d.function.requires.iter().map(|r| r.expr.clone()).collect())
                            .unwrap_or_default(),
                        body,
                        data: data.map(|d| d.function.clone()),
                        // The tests of the aggregate's states its values
                        // make, in the order of the dimensions and states
                        // (SPEC.md §7.7).
                        // An action without data has none.
                        tests: match data {
                            None => Vec::new(),
                            Some(_) => {
                                use crate::functions::state_tests;
                                let decl = declared[aggregate.name.as_str()].1;
                                state_tests::of_action(decl, action)
                                    .into_iter()
                                    .map(|p| state_tests::atom(decl, p))
                                    .map(|t| cx.names.expr(&t, None))
                                    .collect()
                            }
                        },
                        reads: data.map(|d| d.reads.clone()).unwrap_or_default(),
                        checks: data.map(|d| d.checks.clone()).unwrap_or_default(),
                        nested_conditions,
                    });
                }
            }
        }
        link_returns(&mut creates, create_others);
        link_returns(&mut drafts, draft_others);
        program.aggregates.push(Aggregate {
            name: aggregate.name.clone(),
            fields: aggregate.fields.clone(),
            key: declared
                .get(aggregate.name.as_str())
                .and_then(|(_, decl)| decl.fields.iter().position(|f| f.identity.is_some()))
                .expect("an aggregate declares its identity (SPEC.md §7.36)"),
            dims: aggregate.dims.clone(),
            lists,
            creates,
            drafts,
            actions: run_actions,
            invariants: aggregate.invariants.clone(),
            rules: typed
                .aggregate_rules
                .iter()
                .filter(|r| !r.entity && r.aggregate == aggregate.name)
                .map(|r| DataInvariant {
                    name: r.name.clone(),
                    tests: r.tests.iter().map(|t| cx.names.expr(t, None)).collect(),
                    expr: r.expr.clone(),
                    refined: r.refined.clone(),
                    path: r.path.clone(),
                    sites: r.sites.clone(),
                })
                .collect(),
            steps: Vec::new(),
            reachable: Vec::new(),
            entity_steps: Vec::new(),
            run_steps: Vec::new(),
        });
    }
    for file in files {
        if let Some(command) = file.syntax.command.as_ref().filter(|c| c.effects.is_none()) {
            let run = command_steps(&program, &constructors, command);
            program.commands.push(run);
        }
    }
    program.functions = typed.functions;
    program.effect_commands = typed.effect_commands;
    program.invariants = typed.invariants;
    program.agreements = typed.agreements;
    program.refinements = typed.refinements;
    program.value_fields = typed.value_fields;
    // A function type kept in a field is a choice, with a case for each
    // function kept so, whose value holds what that function reads of
    // where it was written (SPEC.md §7.50.5). The choices follow the
    // declared ones, the values the shapes.
    for (value, types) in program.values.iter_mut().zip(&program.value_fields) {
        for (field, ty) in value.fields.iter_mut().zip(types) {
            if let Ty::Choice(name) = ty
                && name.starts_with("function(")
            {
                field.ty = ty.clone();
            }
        }
    }
    for (name, fields, refined) in typed.kept.values {
        program.values.push(ValueDecl { name, fields });
        program.value_fields.push(refined);
    }
    for (name, cases) in typed.kept.choices {
        program.choices.push(core::ChoiceDecl {
            name,
            cases: cases.into_iter().map(Ty::ValueRef).collect(),
        });
    }
    // A field's function type that no function is kept as yet is a choice
    // with no case: the engine is written before any definition.
    let mut unkept: Vec<String> = Vec::new();
    for types in &program.value_fields {
        for ty in types {
            if let Ty::Choice(name) = ty
                && name.starts_with("function(")
                && !program.choices.iter().any(|c| c.name == *name)
                && !unkept.contains(name)
            {
                unkept.push(name.clone());
            }
        }
    }
    for name in unkept {
        program.choices.push(core::ChoiceDecl {
            name,
            cases: Vec::new(),
        });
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
    // What is proved of the invariants that read data (SPEC.md §7.44.3).
    for a in 0..program.aggregates.len() {
        let name = program.aggregates[a].name.clone();
        let declared = declared_actions(files, &typed.param_types, &name);
        program.aggregates[a].run_steps = crate::steps::steps(
            &program.aggregates[a],
            &program.aggregate_fields[a],
            &program.entities,
            &declared,
        );
        if !program.aggregates[a].rules.is_empty() {
            program.aggregates[a].steps = program.aggregates[a].run_steps.clone();
        }
    }
    let shape_of = |name: &str| typed.refined_shapes.get(name).cloned().unwrap_or_default();
    program.aggregate_shapes = program
        .aggregates
        .iter()
        .map(|a| shape_of(&a.name))
        .collect();
    program.entity_shapes = program.entities.iter().map(|e| shape_of(&e.name)).collect();
    entity_rules(
        &mut program,
        files,
        &typed.aggregate_rules,
        &typed.param_types,
        &made,
    );
    program.entity_uses = entity_uses(files, &typed.param_types, &typed.action_data);
    program.effect_runs = effect_runs(files, &program);
    program
}

/// Puts the other returns of constructors with `if` after every
/// constructor's first, and lists them in its `next` (SPEC.md §7.57): a
/// command calls a constructor by the place of its first return.
fn link_returns(creates: &mut Vec<Create>, others: Vec<(usize, Vec<Create>)>) {
    for (first, more) in others {
        let start = creates.len();
        creates[first].next = (start..start + more.len()).collect();
        creates.extend(more);
    }
}

/// The commands with effects as the run form gives them (SPEC.md §7.26.8).
fn effect_runs(files: &[File<'_>], program: &Program) -> Vec<EffectCommand> {
    let uses: HashMap<&str, Vec<String>> = files
        .iter()
        .filter_map(|f| f.syntax.command.as_ref())
        .filter_map(|c| {
            let effects = c.effects.as_ref()?;
            let names = effects
                .uses
                .iter()
                .flat_map(|u| &u.names)
                .map(|n| n.text.clone())
                .collect();
            Some((c.name.text.as_str(), names))
        })
        .collect();
    program
        .effect_commands
        .iter()
        .filter(|command| carried(command, &program.effect_commands))
        .map(|command| EffectCommand {
            name: command.name.clone(),
            params: command
                .params
                .iter()
                .zip(&command.refined.params)
                .map(|(param, ty)| BoundaryParam {
                    name: param.name.clone(),
                    type_name: match ty.plain() {
                        Ty::Int | Ty::String | Ty::Bool => readable_type_name(ty),
                        _ => crate::functions::ty_text(ty),
                    },
                    base: match ty.plain() {
                        Ty::Int => Some(Base::Int),
                        Ty::String => Some(Base::String),
                        Ty::Bool => Some(Base::Bool),
                        _ => None,
                    },
                    rules: program
                        .rule_chain(ty)
                        .into_iter()
                        .map(|(name, k)| Rule {
                            name,
                            expr: program.invariants[k].expr.clone(),
                        })
                        .collect(),
                })
                .collect(),
            uses: uses.get(command.name.as_str()).cloned().unwrap_or_default(),
            let_types: command.let_types.clone(),
            body: command.body.clone(),
        })
        .collect()
}

/// Parameter names to the public action's parameter indices.
type Env<'e> = HashMap<&'e str, usize>;

struct Cx<'c> {
    declared: &'c Declared<'c>,
    names: Names<'c>,
    fields: &'c [Field],
    entities: &'c [EntityDecl],
    by_name: &'c HashMap<&'c str, &'c AstAction>,
    /// The deletions of entities, by entity and name.
    deletions: &'c HashMap<(String, String), &'c AstAction>,
    /// The data of the action being expanded, and its values still to
    /// be placed, in body order (SPEC.md §7.12.11).
    data: std::cell::Cell<Option<&'c ActionData>>,
    values: std::cell::RefCell<std::collections::VecDeque<(usize, Expr)>>,
    /// The let slots of the loop being expanded, in the order its members
    /// give them (SPEC.md §7.12.13).
    each: std::cell::RefCell<std::collections::VecDeque<usize>>,
    /// Inside a branch of a condition on data inside `for each`, where a
    /// field given a parameter is a value too (SPEC.md §7.56).
    under_data: std::cell::Cell<bool>,
    /// The owned list of the `for each` being expanded (SPEC.md §7.56),
    /// or the number of a loop nested in it.
    each_list: std::cell::Cell<usize>,
    /// The owned lists from the aggregate to the loop being expanded.
    each_path: std::cell::RefCell<Vec<usize>>,
    /// The fields a move by identity being expanded takes from the values
    /// worked out where it is written, by name, with their let slots.
    identity_supply: std::cell::RefCell<Option<Vec<(String, usize)>>>,
    /// The conditions on data met in nested loops so far: where each is
    /// written, the loop's number and the let slot.
    nested_conditions: std::cell::RefCell<Vec<(Position, usize, usize)>>,
}

/// A condition written on an entity's own dimensions (a deletion's
/// `requires`), as `Line` atoms (SPEC.md §7.25.2).
fn entity_condition(dims: &[Dimension], expr: &AstExpr) -> TagExpr {
    let atom = |dimension: &str, states: &[entia_syntax::ast::Name]| {
        let d = core::position(dims.iter().map(|d| &d.name), dimension);
        TagExpr::Line(
            d,
            states
                .iter()
                .map(|s| core::position(dims[d].states.iter().map(|s| &s.name), &s.text))
                .collect(),
        )
    };
    match expr {
        AstExpr::Is { dimension, states }
        | AstExpr::LineIs {
            dimension, states, ..
        } => atom(&dimension.text, states),
        AstExpr::Literal(b) => TagExpr::Lit(*b),
        // Reported before lowering (SPEC.md §7.7).
        AstExpr::Data(_) => unreachable!("a rule on data reaches the run form"),
        AstExpr::Not(e) => TagExpr::Not(Box::new(entity_condition(dims, e))),
        AstExpr::And(a, b) => TagExpr::And(
            Box::new(entity_condition(dims, a)),
            Box::new(entity_condition(dims, b)),
        ),
        AstExpr::Or(a, b) => TagExpr::Or(
            Box::new(entity_condition(dims, a)),
            Box::new(entity_condition(dims, b)),
        ),
        AstExpr::Implies(a, b) => TagExpr::Or(
            Box::new(TagExpr::Not(Box::new(entity_condition(dims, a)))),
            Box::new(entity_condition(dims, b)),
        ),
        // A test of the entity's own lists is worked out on it (SPEC.md
        // §7.25.2).
        AstExpr::Quant { .. } => unreachable!("a test of the entity's lists is a value"),
    }
}

/// An entity's constructor, for the literals of commands: its parameters,
/// per field of the entity the parameter that sets it, and per dimension
/// the start state it names with, per field of that state, the parameter
/// that supplies it.
struct EntityConstructor {
    params: Vec<Field>,
    fields: Vec<usize>,
    starts: Vec<(usize, Vec<usize>)>,
}

type Constructors = HashMap<(String, String), EntityConstructor>;

impl Cx<'_> {
    fn params(&self, action: &AstAction) -> Vec<Field> {
        action
            .params
            .iter()
            .map(|p| Field {
                name: p.name.text.clone(),
                ty: core::ty(self.declared, &p.ty),
            })
            .collect()
    }

    /// The next value the checker typed for the action being expanded.
    /// The let slots of a move's fields given after `:=`, outside `for
    /// each` (of the aggregate, or of an entity by identity): each worked
    /// out into its slot, by the field's name (SPEC.md §7.12.11,
    /// §7.12.13).
    fn supplied(&self, m: &AstMove, out: &mut Vec<Stmt>) -> Vec<(String, usize)> {
        m.computed
            .iter()
            .map(|supply| {
                let (slot, value) = self.next_value();
                out.push(Stmt::Let { slot, value });
                (supply.field.text.clone(), slot)
            })
            .collect()
    }

    fn next_value(&self) -> (usize, Expr) {
        self.values
            .borrow_mut()
            .pop_front()
            .expect("a typed value for every value of the action")
    }

    fn field(&self, name: &str) -> usize {
        core::position(self.fields.iter().map(|f| &f.name), name)
    }

    fn entity(&self, list: usize) -> &EntityDecl {
        self.entity_named(&self.names.lists[list].entity)
    }

    fn entity_named(&self, name: &str) -> &EntityDecl {
        self.entities
            .iter()
            .find(|e| e.name == name)
            .expect("entity of an owned list")
    }

    /// The owned lists of an entity (SPEC.md §7.14.10): its `List<E>`
    /// fields of an entity `E`, in field order, with that entity. A list
    /// index inside `At` and `ForEach` on the entity counts these.
    fn entity_lists(&self, entity: &EntityDecl) -> Vec<(String, &EntityDecl)> {
        entity
            .fields
            .iter()
            .filter_map(|f| match &f.ty {
                Ty::List(inner) => match inner.as_ref() {
                    Ty::EntityRef(name) => Some((f.name.clone(), self.entity_named(name))),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// The owned lists of an entity with the dimensions of their entity, for
    /// conditions on them inside `for each` (SPEC.md §7.14.10).
    fn loop_lists(&self, entity: &EntityDecl) -> Vec<(String, Vec<core::Dimension>)> {
        self.entity_lists(entity)
            .into_iter()
            .map(|(n, e)| (n, e.dims.clone()))
            .collect()
    }

    /// The `requires` of the deletion an owned list's entity leaves
    /// through, as a condition on that entity: `Line` atoms on its
    /// dimensions (SPEC.md §7.25.2).
    /// Also gives the deletion's name and its rules one by one.
    /// The rules of the deletion a drop names, read on the entity (SPEC.md
    /// §7.25.2): a rule on states as its tests of the entity's states, a
    /// rule that reads data as its value, worked out before the step
    /// (`data` gives the atom of each in turn); and their conjunction.
    fn entity_deletion_guard(
        &self,
        entity: &EntityDecl,
        deletion: Option<&DeletionUse>,
        data: &mut dyn FnMut() -> TagExpr,
    ) -> (TagExpr, String, Vec<NamedRule>) {
        let Some(declared) = deletion.and_then(|d| {
            self.deletions
                .get(&(entity.name.clone(), d.name.text.clone()))
        }) else {
            return (TagExpr::Lit(true), String::new(), Vec::new());
        };
        let name = format!("{}.{}", entity.name, declared.name.text);
        let rules: Vec<NamedRule> = declared
            .requires
            .iter()
            .map(|r| NamedRule {
                name: r.name.text.clone(),
                action: None,
                cond: match r.read_on_entity() {
                    true => data(),
                    false => entity_condition(&entity.dims, &r.reading),
                },
            })
            .collect();
        let guard = rules
            .iter()
            .map(|r| r.cond.clone())
            .reduce(|a, b| TagExpr::And(Box::new(a), Box::new(b)))
            .unwrap_or(TagExpr::Lit(true));
        (guard, name, rules)
    }

    /// How many rules on data the deletion `name` of `entity` has (SPEC.md
    /// §7.25.2): one value each.
    fn drop_data(&self, entity: &EntityDecl, name: &str) -> usize {
        self.deletions
            .get(&(entity.name.clone(), name.to_string()))
            .map_or(0, |d| d.requires.iter().filter(|r| r.read_on_entity()).count())
    }

    /// `field = param`: wrapped when the field is an `Option` of the
    /// parameter's type.
    fn val(field: &Ty, param: usize, params: &[Field]) -> Val {
        if *field == params[param].ty {
            Val::Param(param)
        } else {
            Val::Some(param)
        }
    }

    fn create(
        &self,
        action: &AstAction,
        params: Vec<Field>,
        env: &Env<'_>,
        data: Option<&ActionData>,
    ) -> Create {
        let named = |name: &str| {
            data.and_then(|d| d.named.iter().find(|(n, _)| n == name))
                .map(|(_, slot)| *slot)
        };
        let fields = self
            .fields
            .iter()
            .filter_map(|f| {
                if let Some(slot) = named(&f.name) {
                    return Some(Val::Let(slot));
                }
                // Only an `Unidentified<...>` leaves a field out: its
                // identity (SPEC.md §7.34.2).
                let init: &FieldInit = action.inits.iter().find(|i| i.field.text == f.name)?;
                Some(Self::val(&f.ty, env[init.param.text.as_str()], &params))
            })
            .collect();
        let start = self
            .names
            .dims
            .iter()
            .map(
                |d| match action.starts.iter().find(|s| s.dimension.text == d.name) {
                    Some(s) => {
                        let state = core::position(d.states.iter().map(|s| &s.name), &s.state.text);
                        Start {
                            state,
                            fields: d.states[state]
                                .fields
                                .iter()
                                .map(|f| {
                                    if let Some(slot) = named(&format!("{}.{}", d.name, f.name)) {
                                        return params.len() + slot;
                                    }
                                    let supply = s
                                        .supplies
                                        .iter()
                                        .find(|i| i.field.text == f.name)
                                        .expect("a start state's fields are supplied");
                                    env[supply.param.text.as_str()]
                                })
                                .collect(),
                        }
                    }
                    None => Start {
                        state: 0,
                        fields: Vec::new(),
                    },
                },
            )
            .collect();
        let requires = data
            .map(|d| d.function.requires.as_slice())
            .unwrap_or_default();
        let guards = requires
            .iter()
            .enumerate()
            .map(|(k, r)| NamedRule {
                name: r.name.clone(),
                action: None,
                cond: TagExpr::Value(k),
            })
            .collect();
        let rules = requires.iter().map(|r| r.expr.clone()).collect();
        let lets = data
            .map(|d| d.values.iter().map(|(_, e)| e.clone()).collect())
            .unwrap_or_default();
        Create {
            name: action.name.text.clone(),
            params,
            fields,
            start,
            guards,
            rules,
            lets,
            data: data.map(|d| d.function.clone()),
            path: data.map(|d| d.path.clone()).unwrap_or_default(),
            next: Vec::new(),
            alternative: false,
            checked: data.and_then(|d| d.checked.clone()),
        }
    }

    /// Every return of a constructor as a create (SPEC.md §7.57): the
    /// first, and the others, which `others` gets, to be put after every
    /// constructor's first.
    fn creates(
        &self,
        action: &AstAction,
        params: Vec<Field>,
        env: &Env<'_>,
        data: Option<&ActionData>,
        others: &mut Vec<Create>,
    ) -> Create {
        let returns = action.returns();
        let first = self.create(&returns[0], params.clone(), env, data);
        for (k, one) in returns.iter().enumerate().skip(1) {
            let mut other = self.create(one, params.clone(), env, data.map(|d| &d.others[k - 1]));
            other.alternative = true;
            others.push(other);
        }
        first
    }

    /// The expansion of an action (SPEC.md §7.13.3): its guard joins
    /// `guards`, its body is returned with calls replaced by their callees.
    fn expand(
        &self,
        action: &AstAction,
        env: &Env<'_>,
        params: &[Field],
        guards: &mut Vec<NamedRule>,
    ) -> Vec<Stmt> {
        let private = action
            .private
            .as_ref()
            .map(|_| format!("{}.{}", action.aggregate.text, action.name.text));
        // In the order written; a rule that reads data is worked out with
        // the action's data (SPEC.md §7.7).
        let mut data = self
            .data
            .get()
            .map(|d| d.function.requires.as_slice())
            .unwrap_or_default()
            .iter()
            .enumerate();
        // One kind of rule (SPEC.md §7.7.1): a rule on states is its
        // tests; a rule that reads data is its value, worked out before
        // the step with its tests of states in it.
        for rule in &action.requires {
            let cond = if rule.reads_data() {
                let (k, _) = data.next().expect("a typed rule on data");
                TagExpr::Value(k)
            } else {
                self.names.expr(&rule.reading, None)
            };
            guards.push(NamedRule {
                name: rule.name.text.clone(),
                action: private.clone(),
                cond,
            });
        }
        self.body(&action.body, env, params, guards, None)
    }

    /// `computed`: the let slot of each field given after `:=`, which
    /// inside `for each` (`each`) holds a value per entity of the loop.
    fn mv(
        dims: &[Dimension],
        m: &AstMove,
        env: &Env<'_>,
        computed: &[(String, usize)],
        carried: &[usize],
        each: bool,
    ) -> Stmt {
        let core = Names::mv(dims, m);
        let fill = dims[core.dim].states[core.target]
            .fields
            .iter()
            .map(
                |f| match m.supplies.iter().find(|s| s.field.text == f.name) {
                    Some(supply) => Fill::Param(env[supply.param.text.as_str()]),
                    None if computed.iter().any(|(n, _)| *n == f.name) => {
                        let (_, slot) = computed.iter().find(|(n, _)| *n == f.name).expect("found");
                        match (carried.contains(slot), each) {
                            (true, false) => Fill::CarryElse(*slot),
                            (true, true) => Fill::CarryElseEach(*slot),
                            (false, false) => Fill::Let(*slot),
                            (false, true) => Fill::Each(*slot),
                        }
                    }
                    None => {
                        let plain = core.sources.iter().all(|s| {
                            let source = &dims[core.dim].states[*s];
                            source
                                .fields
                                .iter()
                                .any(|g| g.name == f.name && g.ty == f.ty)
                        });
                        if plain {
                            Fill::Carry
                        } else {
                            Fill::CarryOption
                        }
                    }
                },
            )
            .collect();
        Stmt::Move {
            dim: core.dim,
            sources: core.sources,
            target: core.target,
            fill,
        }
    }

    fn line_change(
        &self,
        list: usize,
        change: &LineChange,
        env: &Env<'_>,
        params: &[Field],
    ) -> Stmt {
        self.entity_change(self.entity(list), change, env, params)
    }

    /// A change of one entity, in its own terms: fields and dimensions of
    /// `entity`, list indices among its owned lists (SPEC.md §7.14.10).
    fn entity_change(
        &self,
        entity: &EntityDecl,
        change: &LineChange,
        env: &Env<'_>,
        params: &[Field],
    ) -> Stmt {
        let lists = self.entity_lists(entity);
        let owned = |name: &str| lists.iter().position(|(l, _)| l == name);
        match change {
            // Inside `for each`, each field given after `:=` is a value the
            // loop works out for every entity (SPEC.md §7.12.13); by
            // identity, at any depth, the values worked out where the
            // change is written (`identity_supply`).
            LineChange::Move(m) => {
                let each = self.identity_supply.borrow().is_none();
                let computed: Vec<(String, usize)> = match self.identity_supply.take() {
                    Some(computed) => computed,
                    None => m
                        .computed
                        .iter()
                        .map(|supply| {
                            let slot = self
                                .each
                                .borrow_mut()
                                .pop_front()
                                .expect("a value of a state's field for every entity");
                            (supply.field.text.clone(), slot)
                        })
                        .collect(),
                };
                let carried = self.data.get().map_or(&[][..], |d| d.carried.as_slice());
                Self::mv(&entity.dims, m, env, &computed, carried, each)
            }
            // Inside `for each`, the value worked out for the entity; by
            // identity, the value in the next let slot (SPEC.md §7.12.13).
            LineChange::Assign { field, .. } if self.under_data.get() => Stmt::Set {
                field: core::position(entity.fields.iter().map(|f| &f.name), &field.text),
                value: Val::Each(
                    self.each
                        .borrow_mut()
                        .pop_front()
                        .expect("a value under a condition on data"),
                ),
            },
            LineChange::Compute { field, .. } => Stmt::Set {
                field: core::position(entity.fields.iter().map(|f| &f.name), &field.text),
                value: match self.each.borrow_mut().pop_front() {
                    Some(slot) => Val::Each(slot),
                    None => Val::Let(self.next_value().0),
                },
            },
            LineChange::Nested { list, key, change } => {
                let l = owned(&list.text).expect("an owned list of the entity");
                Stmt::At {
                    list: l,
                    key: env[key.text.as_str()],
                    change: Box::new(self.entity_change(lists[l].1, change, env, params)),
                }
            }
            LineChange::Drop { list, key, name } => {
                let l = owned(&list.text).expect("an owned list of the entity");
                let deletion = DeletionUse {
                    list: list.clone(),
                    name: name.clone(),
                };
                // By identity, each rule on data in the next let slot
                // (SPEC.md §7.25.2).
                let mut data = || TagExpr::Value(self.next_value().0);
                let (guard, deletion, rules) =
                    self.entity_deletion_guard(lists[l].1, Some(&deletion), &mut data);
                Stmt::Drop {
                    list: l,
                    key: env[key.text.as_str()],
                    guard,
                    deletion,
                    rules,
                }
            }
            LineChange::List {
                field,
                operation,
                param,
            } if operation.text == "append" && owned(&field.text).is_some() => Stmt::Add {
                list: owned(&field.text).expect("checked"),
                param: env[param.text.as_str()],
            },
            LineChange::Assign { field, param } => {
                let index = core::position(entity.fields.iter().map(|f| &f.name), &field.text);
                Stmt::Set {
                    field: index,
                    value: Self::val(&entity.fields[index].ty, env[param.text.as_str()], params),
                }
            }
            LineChange::List {
                field,
                operation,
                param,
            } => {
                let param = env[param.text.as_str()];
                Stmt::Set {
                    field: core::position(entity.fields.iter().map(|f| &f.name), &field.text),
                    value: if operation.text == "append" {
                        Val::Appended(param)
                    } else {
                        Val::Removed(param)
                    },
                }
            }
        }
    }

    fn body(
        &self,
        body: &[AstStmt],
        env: &Env<'_>,
        params: &[Field],
        guards: &mut Vec<NamedRule>,
        line: Option<&EntityDecl>,
    ) -> Vec<Stmt> {
        let mut out = Vec::new();
        for stmt in body {
            match &stmt.kind {
                StmtKind::Let { .. } => {
                    let (slot, value) = self.next_value();
                    out.push(Stmt::Let { slot, value });
                }
                StmtKind::Edit(FieldEdit::Compute { field, .. }) => {
                    let (slot, value) = self.next_value();
                    out.push(Stmt::Let { slot, value });
                    out.push(Stmt::Set {
                        field: self.field(&field.text),
                        value: Val::Let(slot),
                    });
                }
                StmtKind::Move(m) => {
                    let computed = self.supplied(m, &mut out);
                    let carried = self.data.get().map_or(&[][..], |d| d.carried.as_slice());
                    out.push(Self::mv(self.names.dims, m, env, &computed, carried, false));
                }
                // Inside `for each` a condition on data is worked out for
                // every entity of the loop's list before the step, into a
                // let slot (SPEC.md §7.56); each entity takes the branch
                // its own value says.
                StmtKind::If(i) if i.data().is_some() && line.is_some() => {
                    let slot = self
                        .each
                        .borrow_mut()
                        .pop_front()
                        .expect("a condition on data worked out for every entity");
                    let list = self.each_list.get();
                    if list >= self.names.lists.len()
                        && let Some(data) = i.data()
                    {
                        self.nested_conditions
                            .borrow_mut()
                            .push((data.span.start, list, slot));
                    }
                    let outer = self.under_data.replace(true);
                    let then = self.body(&i.then, env, params, guards, line);
                    let otherwise = self.body(&i.otherwise, env, params, guards, line);
                    self.under_data.set(outer);
                    // Its tests of states stay readable beside its value,
                    // which decides (SPEC.md §7.7.1): the same value.
                    out.push(Stmt::If {
                        cond: {
                            let subs = line.map(|e| self.loop_lists(e)).unwrap_or_default();
                            let tags = |e: &entia_syntax::ast::Expr| {
                                self.names.expr_in(
                                    e,
                                    line.map(|e| core::LoopEntity {
                                        dims: &e.dims,
                                        lists: &subs,
                                    }),
                                )
                            };
                            core::either_way(
                                tags(&entia_syntax::ast::may_hold(&i.reading)),
                                tags(&entia_syntax::ast::may_fail(&i.reading)),
                                TagExpr::Data(list, slot),
                            )
                        },
                        then,
                        otherwise,
                    });
                }
                StmtKind::If(i) if i.data().is_some() => {
                    let (slot, value) = self.next_value();
                    out.push(Stmt::Let { slot, value });
                    let subs = line.map(|e| self.loop_lists(e)).unwrap_or_default();
                    let tags = |e: &entia_syntax::ast::Expr| {
                        self.names.expr_in(
                            e,
                            line.map(|e| core::LoopEntity {
                                dims: &e.dims,
                                lists: &subs,
                            }),
                        )
                    };
                    // As inside `for each`: its tests of states stay
                    // readable beside its value, which decides (SPEC.md
                    // §7.7.1).
                    let cond = core::either_way(
                        tags(&entia_syntax::ast::may_hold(&i.reading)),
                        tags(&entia_syntax::ast::may_fail(&i.reading)),
                        TagExpr::Value(slot),
                    );
                    out.push(Stmt::If {
                        cond,
                        then: self.body(&i.then, env, params, guards, line),
                        otherwise: self.body(&i.otherwise, env, params, guards, line),
                    });
                }
                StmtKind::Edit(FieldEdit::Assign { field, param }) => {
                    let index = self.field(&field.text);
                    out.push(Stmt::Set {
                        field: index,
                        value: Self::val(&self.fields[index].ty, env[param.text.as_str()], params),
                    });
                }
                StmtKind::Edit(FieldEdit::List {
                    field,
                    operation,
                    param,
                    deletion,
                }) => {
                    let param = env[param.text.as_str()];
                    let append = operation.text == "append";
                    let owned = self.names.lists.iter().position(|l| l.name == field.text);
                    let mut lets = Vec::new();
                    let stmt = match (owned, append) {
                        (Some(list), true) => Stmt::Add { list, param },
                        (Some(list), false) => {
                            // Each rule on data in the next let slot
                            // (SPEC.md §7.25.2).
                            let mut data = || {
                                let (slot, value) = self.next_value();
                                lets.push(Stmt::Let { slot, value });
                                TagExpr::Value(slot)
                            };
                            let (guard, deletion, rules) = self.entity_deletion_guard(
                                self.entity(list),
                                deletion.as_ref(),
                                &mut data,
                            );
                            Stmt::Drop {
                                list,
                                key: param,
                                guard,
                                deletion,
                                rules,
                            }
                        }
                        (None, true) => Stmt::Append {
                            field: self.field(&field.text),
                            param,
                        },
                        (None, false) => Stmt::Remove {
                            field: self.field(&field.text),
                            param,
                        },
                    };
                    out.extend(lets);
                    out.push(stmt);
                }
                StmtKind::Call(call) => {
                    let callee = self.by_name[call.name.text.as_str()];
                    let inner: Env<'_> = callee
                        .params
                        .iter()
                        .zip(&call.args)
                        .map(|(p, a)| (p.name.text.as_str(), env[a.text.as_str()]))
                        .collect();
                    out.extend(self.expand(callee, &inner, params, guards));
                }
                // A change by identity, at any depth (SPEC.md §7.12.13):
                // its values are worked out where it is written, a field
                // given an expression in the next let slot, a move's
                // fields like a move of the aggregate's.
                StmtKind::Line { list, key, change } => {
                    let mut last = change;
                    while let LineChange::Nested { change, .. } = last {
                        last = change;
                    }
                    match last {
                        LineChange::Compute { .. } => {
                            let (slot, value) = self.values.borrow()[0].clone();
                            out.push(Stmt::Let { slot, value });
                        }
                        // Each rule on data of the deletion (SPEC.md
                        // §7.25.2).
                        LineChange::Drop { name, .. } => {
                            let (keys, _) = crate::functions::drop_keys(key, change);
                            let mut entity = self.entity(self.names.list(&list.text));
                            for (_, next) in &keys {
                                if let Some(next) = next {
                                    entity = self
                                        .entity_lists(entity)
                                        .into_iter()
                                        .find(|(n, _)| *n == next.text)
                                        .expect("an owned list of the entity")
                                        .1;
                                }
                            }
                            let n = self.drop_data(entity, &name.text);
                            for k in 0..n {
                                let (slot, value) = self.values.borrow()[k].clone();
                                out.push(Stmt::Let { slot, value });
                            }
                        }
                        LineChange::Move(m) => {
                            let computed = self.supplied(m, &mut out);
                            self.identity_supply.replace(Some(computed));
                        }
                        _ => {}
                    }
                    let list = self.names.list(&list.text);
                    out.push(Stmt::At {
                        list,
                        key: env[key.text.as_str()],
                        change: Box::new(self.line_change(list, change, env, params)),
                    });
                }
                StmtKind::Each { change, .. } => {
                    let entity = line.expect("inside a `for each`");
                    out.push(self.entity_change(entity, change, env, params));
                }
                StmtKind::ForEach(each) => {
                    // Over a list of the aggregate, or of the loop's entity
                    // (SPEC.md §7.14.10).
                    let (list, entity, nested) = match line.filter(|_| each.owner.is_some()) {
                        Some(owner) => {
                            let lists = self.entity_lists(owner);
                            let l = lists
                                .iter()
                                .position(|(n, _)| *n == each.list.text)
                                .expect("an owned list of the loop's entity");
                            // The loop's number after the aggregate's owned
                            // lists, one numbering at every depth (Lean
                            // `loopPaths`).
                            let mut path = self.each_path.borrow().clone();
                            path.push(l);
                            let top: Vec<&EntityDecl> = (0..self.names.lists.len())
                                .map(|o| self.entity(o))
                                .collect();
                            let children = |e: &EntityDecl| {
                                self.entity_lists(e).into_iter().map(|(_, c)| c).collect()
                            };
                            let number = core::loop_number(&top, &children, &path);
                            (l, lists[l].1, Some((number, path)))
                        }
                        None => {
                            let l = self.names.list(&each.list.text);
                            (l, self.entity(l), None)
                        }
                    };
                    // The values of the loop and of the loops nested in it,
                    // for each of its entities (SPEC.md §7.12.13).
                    let mut slots = std::collections::VecDeque::new();
                    let mut values = Vec::new();
                    if line.is_none() {
                        let data = self.data.get();
                        for _ in crate::functions::each_values(&each.body) {
                            let (slot, local) = self.next_value();
                            let (param, chain) = data
                                .and_then(|d| d.each.iter().find(|(s, _, _)| *s == slot))
                                .map(|(_, p, chain)| (*p, chain.clone()))
                                .expect("a loop's value has its entity");
                            // Per entity, the list per entity of its own list
                            // of ... the values of the entities of the
                            // innermost loop's list: one rule at every depth
                            // `d` (0 for the loop's own values), the loops'
                            // entities being parameters 0 (the innermost) to
                            // `d` (this loop's) inside it (SPEC.md §7.12.13).
                            let value = {
                                let d = chain.len();
                                // The entity of each loop, this one first.
                                let mut decls = vec![entity];
                                for (_, field) in &chain {
                                    let around = decls[decls.len() - 1];
                                    let Ty::List(of) = &around.fields[*field].ty else {
                                        unreachable!("a nested loop is over a list")
                                    };
                                    let Ty::EntityRef(name) = of.as_ref() else {
                                        unreachable!("an owned list")
                                    };
                                    decls.push(self.entity_named(name));
                                }
                                // Loop `k` (1 the outermost nested one)
                                // is parameter `d - k` inside the maps.
                                let depth_of = |k: usize| {
                                    chain.iter().position(|(q, _)| *q == k).map(|j| d - 1 - j)
                                };
                                let field_of = |j: usize, of: Expr| Expr::EntityField {
                                    of: Box::new(of),
                                    entity: decls[j].name.clone(),
                                    field: chain[j].1,
                                };
                                let mut value = local.map_params(&|k| match depth_of(k) {
                                    Some(at) => at,
                                    None if k == param => d,
                                    None => k + d + 1,
                                });
                                for j in (0..d).rev() {
                                    value = Expr::ListMap {
                                        of: Box::new(field_of(j, Expr::Param(0))),
                                        item: Box::new(value),
                                    };
                                }
                                EachValue {
                                    slot,
                                    value,
                                    local,
                                    param,
                                    chain: chain.iter().map(|(q, f)| (*f, *q)).collect(),
                                }
                            };
                            values.push(value);
                            slots.push_back(slot);
                        }
                    }
                    let outer = match line.is_none() {
                        true => Some(self.each.replace(slots)),
                        false => None,
                    };
                    let outer_list = self
                        .each_list
                        .replace(nested.as_ref().map_or(list, |n| n.0));
                    let outer_path = self.each_path.replace(match &nested {
                        Some((_, path)) => path.clone(),
                        None => vec![list],
                    });
                    // A condition on data around the nested loop is the
                    // outer loop's; inside, its own decide (SPEC.md §7.56).
                    let outer_data = self.under_data.replace(false);
                    let inner = self.body(&each.body, env, params, guards, Some(entity));
                    self.under_data.set(outer_data);
                    if let Some(outer) = outer {
                        self.each.replace(outer);
                    }
                    self.each_list.set(outer_list);
                    self.each_path.replace(outer_path);
                    let number = nested.as_ref().map_or(list, |n| n.0);
                    out.push(Stmt::ForEach {
                        list,
                        body: inner,
                        values,
                        number,
                    });
                }
                StmtKind::If(i) => out.push(Stmt::If {
                    cond: {
                        let subs = line.map(|e| self.loop_lists(e)).unwrap_or_default();
                        self.names.expr_in(
                            &i.reading,
                            line.map(|e| core::LoopEntity {
                                dims: &e.dims,
                                lists: &subs,
                            }),
                        )
                    },
                    then: self.body(&i.then, env, params, guards, line),
                    otherwise: self.body(&i.otherwise, env, params, guards, line),
                }),
            }
        }
        out
    }
}

fn command_steps(program: &Program, constructors: &Constructors, command: &Command) -> RunCommand {
    // Per let, its index and the identity of its aggregate: a let where a
    // reference to its aggregate is expected stands for that identity
    // (SPEC.md §7.16.3). A constructor sets the identity from one of its
    // parameters (§7.25.1), so it is the literal given for it.
    let mut names: HashMap<&str, (usize, Lit)> = HashMap::new();
    let mut lets = Vec::new();
    let mut steps = Vec::new();
    for member in &command.members {
        let lit = |args: &[Literal], params: &[Field], names: &HashMap<&str, (usize, Lit)>| {
            args.iter()
                .zip(params)
                .map(|(a, p)| literal(program, constructors, a, &p.ty, names))
                .collect::<Vec<Lit>>()
        };
        match &member.binding {
            Some(binding) => {
                let aggregate = program
                    .aggregates
                    .iter()
                    .position(|a| a.name == member.target.text)
                    .expect("accepted program");
                let declared = &program.aggregates[aggregate];
                let create = core::position(
                    declared.creates.iter().map(|c| &c.name),
                    &member.action.text,
                );
                let args = lit(&member.args, &declared.creates[create].params, &names);
                let identity = match declared.creates[create].fields[declared.key] {
                    Val::Param(param) => args[param].clone(),
                    _ => unreachable!("a constructor sets each field from a parameter"),
                };
                let bind = lets.len();
                lets.push(aggregate);
                names.insert(&binding.text, (bind, identity));
                steps.push(Step::Create {
                    bind,
                    aggregate,
                    create,
                    args,
                });
            }
            None => {
                let target = names[member.target.text.as_str()].0;
                let aggregate = lets[target];
                let actions = &program.aggregates[aggregate].actions;
                let action = core::position(actions.iter().map(|a| &a.name), &member.action.text);
                steps.push(Step::Call {
                    target,
                    aggregate,
                    action,
                    args: lit(&member.args, &actions[action].params, &names),
                });
            }
        }
    }
    RunCommand {
        name: command.name.text.clone(),
        lets,
        steps,
    }
}

fn literal(
    program: &Program,
    constructors: &Constructors,
    literal_: &Literal,
    ty: &Ty,
    names: &HashMap<&str, (usize, Lit)>,
) -> Lit {
    let fields = |declared: &[Field], given: &[(entia_syntax::ast::Name, Literal)]| {
        Lit::Record(
            declared
                .iter()
                .map(|f| {
                    let (_, value) = given
                        .iter()
                        .find(|(n, _)| n.text == f.name)
                        .expect("a literal gives every field");
                    literal(program, constructors, value, &f.ty, names)
                })
                .collect(),
        )
    };
    match (ty, &literal_.kind) {
        (Ty::Option(_), LiteralKind::None) => Lit::None,
        (Ty::Option(inner), _) => Lit::Some(Box::new(literal(
            program,
            constructors,
            literal_,
            inner,
            names,
        ))),
        (Ty::Bool, LiteralKind::Bool(b)) => Lit::Bool(*b),
        (Ty::Int, LiteralKind::Integer(digits)) => Lit::Int(digits.parse().expect("checked")),
        (
            _,
            LiteralKind::Integer(text) | LiteralKind::Decimal(text) | LiteralKind::String(text),
        ) => Lit::Text(text.clone()),
        (Ty::List(inner), LiteralKind::List(items)) => Lit::List(
            items
                .iter()
                .map(|i| literal(program, constructors, i, inner, names))
                .collect(),
        ),
        (Ty::ValueRef(name), LiteralKind::Record { fields: given, .. }) => {
            let value = program.values.iter().find(|v| &v.name == name);
            fields(&value.expect("accepted program").fields, given)
        }
        (Ty::EntityRef(name), LiteralKind::Record { fields: given, .. }) => {
            // Reserved (`E0268`); in the first state of every dimension.
            let entity = program.entities.iter().find(|e| &e.name == name);
            let entity = entity.expect("accepted program");
            let Lit::Record(fields) = fields(&entity.fields, given) else {
                unreachable!("fields gives a record")
            };
            Lit::Entity {
                fields,
                dims: entity
                    .dims
                    .iter()
                    .map(|_| LitState {
                        state: 0,
                        fields: Vec::new(),
                    })
                    .collect(),
            }
        }
        // A let as a reference to its aggregate (SPEC.md §7.16.3).
        (_, LiteralKind::Name(name)) => names[name.as_str()].1.clone(),
        // `OrderLine.create(args)`: each field from the argument of the
        // parameter that sets it (SPEC.md §7.25.1).
        (Ty::EntityRef(entity), LiteralKind::Construct { name, args, .. }) => {
            let constructor = &constructors[&(entity.clone(), name.text.clone())];
            let declared = program.entities.iter().find(|e| &e.name == entity);
            let declared = declared.expect("accepted program");
            // The argument of `param` for a field of type `ty`, wrapped when
            // the field is an `Option` of the parameter's type.
            let value = |param: usize, ty: &Ty| {
                let given = &constructor.params[param];
                let value = literal(program, constructors, &args[param], &given.ty, names);
                if *ty != given.ty && matches!(ty, Ty::Option(_)) {
                    Lit::Some(Box::new(value))
                } else {
                    value
                }
            };
            Lit::Entity {
                fields: declared
                    .fields
                    .iter()
                    .zip(&constructor.fields)
                    .map(|(field, &param)| value(param, &field.ty))
                    .collect(),
                dims: declared
                    .dims
                    .iter()
                    .zip(&constructor.starts)
                    .map(|(d, (state, params))| LitState {
                        state: *state,
                        fields: d.states[*state]
                            .fields
                            .iter()
                            .zip(params)
                            .map(|(f, &param)| value(param, &f.ty))
                            .collect(),
                    })
                    .collect(),
            }
        }
        _ => panic!("a literal of the wrong type in an accepted program"),
    }
}

/// Where a constructor or an action of `owner` is declared, by its name.
fn declared_actions<'a>(
    files: &'a [File<'a>],
    param_types: &HashMap<(String, String), Vec<Ty>>,
    owner: &str,
) -> HashMap<&'a str, crate::steps::Declared> {
    files
        .iter()
        .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
        .filter(|(_, action)| action.aggregate.text == owner)
        .map(|(path, action)| {
            let params = param_types
                .get(&(owner.to_string(), action.name.text.clone()))
                .cloned()
                .unwrap_or_default();
            (
                action.name.text.as_str(),
                crate::steps::Declared {
                    path: path.to_string(),
                    site: action.name.span,
                    params,
                },
            )
        })
        .collect()
}

/// The invariants of entities that read data and what is proved of them
/// (SPEC.md §7.45.3): a step per constructor of such an entity, and per
/// change action of an aggregate and owned list of it at any depth.
fn entity_rules(
    program: &mut Program,
    files: &[File<'_>],
    typed_rules: &[crate::functions::rules::TypedRule],
    param_types: &HashMap<(String, String), Vec<Ty>>,
    made: &[((String, String), Create, Vec<Create>)],
) {
    let mut all = Vec::new();
    let mut program_creates = Vec::new();
    for (e, entity) in program.entities.iter().enumerate() {
        let rules: Vec<DataInvariant> = typed_rules
            .iter()
            .filter(|r| r.entity && r.aggregate == entity.name)
            .map(|r| DataInvariant {
                name: r.name.clone(),
                tests: r
                    .tests
                    .iter()
                    .map(|t| {
                        core::Names {
                            dims: &entity.dims,
                            lists: &[],
                        }
                        .expr(t, None)
                    })
                    .collect(),
                expr: r.expr.clone(),
                refined: r.refined.clone(),
                path: r.path.clone(),
                sites: r.sites.clone(),
            })
            .collect();
        let mut creates: Vec<Create> = Vec::new();
        let mut others = Vec::new();
        for ((owner, _), first, more) in made {
            if *owner == entity.name {
                creates.push(first.clone());
                if !more.is_empty() {
                    others.push((creates.len() - 1, more.clone()));
                }
            }
        }
        link_returns(&mut creates, others);
        program_creates.push(creates.clone());
        if rules.is_empty() {
            continue;
        }
        let declared = declared_actions(files, param_types, &entity.name);
        let steps = creates
            .iter()
            .map(|c| crate::steps::entity_create_step(&rules, c, &declared[c.name.as_str()]))
            .collect();
        all.push(EntityRules {
            entity: e,
            rules,
            creates,
            steps,
        });
    }
    program.entity_creates = program_creates;
    if all.is_empty() {
        return;
    }
    let shapes: Vec<crate::steps::EntityShape<'_>> = program
        .entities
        .iter()
        .enumerate()
        .map(|(e, decl)| {
            let refined = program.entity_shapes.get(e);
            crate::steps::EntityShape {
                decl,
                field_types: decl
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(k, f)| match refined.and_then(|r| r.fields.get(k)) {
                        Some(Some(ty)) if ty.erased() == f.ty => ty.clone(),
                        _ => f.ty.clone(),
                    })
                    .collect(),
                lists: decl
                    .fields
                    .iter()
                    .enumerate()
                    .filter_map(|(k, f)| match &f.ty {
                        Ty::List(inner) => match inner.as_ref() {
                            Ty::EntityRef(name) => Some((
                                k,
                                program
                                    .entities
                                    .iter()
                                    .position(|x| &x.name == name)
                                    .expect("a declared entity"),
                            )),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect(),
            }
        })
        .collect();
    let rules_of = |e: usize| -> &[DataInvariant] {
        all.iter()
            .find(|r| r.entity == e)
            .map(|r| &r.rules[..])
            .unwrap_or(&[])
    };
    let mut steps = Vec::new();
    for (a, aggregate) in program.aggregates.iter().enumerate() {
        let top = crate::steps::top_lists(aggregate, &shapes);
        let paths = crate::steps::entity_paths(&top, &shapes, &|e| !rules_of(e).is_empty());
        if paths.is_empty() {
            steps.push(Vec::new());
            continue;
        }
        let declared = declared_actions(files, param_types, &aggregate.name);
        steps.push(crate::steps::entity_steps(
            aggregate,
            &program.aggregate_fields[a],
            &shapes,
            &rules_of,
            &paths,
            &declared,
        ));
    }
    for (aggregate, steps) in program.aggregates.iter_mut().zip(steps) {
        aggregate.entity_steps = steps;
    }
    program.entity_rules = all;
}

/// The calls in commands of constructors of entities that have `requires`
/// (SPEC.md §7.45.4), with the literals given.
fn entity_uses(
    files: &[File<'_>],
    param_types: &HashMap<(String, String), Vec<Ty>>,
    action_data: &[ActionData],
) -> Vec<EntityUse> {
    fn walk(
        literal: &Literal,
        path: &str,
        param_types: &HashMap<(String, String), Vec<Ty>>,
        action_data: &[ActionData],
        out: &mut Vec<EntityUse>,
    ) {
        match &literal.kind {
            LiteralKind::List(items) => {
                for item in items {
                    walk(item, path, param_types, action_data, out);
                }
            }
            LiteralKind::Record { fields, .. } => {
                for (_, value) in fields {
                    walk(value, path, param_types, action_data, out);
                }
            }
            LiteralKind::Construct { ty, name, args } => {
                for arg in args {
                    walk(arg, path, param_types, action_data, out);
                }
                let Some(data) = action_data
                    .iter()
                    .find(|d| d.aggregate == ty.text && d.action == name.text)
                else {
                    return;
                };
                if data.function.requires.is_empty() {
                    return;
                }
                let refined = param_types
                    .get(&(ty.text.clone(), name.text.clone()))
                    .cloned()
                    .unwrap_or_default();
                let params: Vec<Field> = data.function.params.clone();
                out.push(EntityUse {
                    constructor: format!("{}.{}", ty.text, name.text),
                    args: params
                        .iter()
                        .zip(args)
                        .map(|(p, a)| literal_expr(a, &p.ty))
                        .collect(),
                    params,
                    refined,
                    rules: data.function.requires.clone(),
                    path: path.to_string(),
                    site: name.span,
                });
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for file in files {
        let Some(command) = file.syntax.command.as_ref().filter(|c| c.effects.is_none()) else {
            continue;
        };
        for member in &command.members {
            for arg in &member.args {
                walk(arg, file.path, param_types, action_data, &mut out);
            }
        }
    }
    out
}

/// A plain literal of a command as an expression of type `ty`; `None` for
/// any other.
fn literal_expr(literal: &Literal, ty: &Ty) -> Option<Expr> {
    Some(match (ty, &literal.kind) {
        (Ty::Option(inner), LiteralKind::None) => Expr::None {
            of: (**inner).clone(),
        },
        (Ty::Option(inner), _) => Expr::Some(Box::new(literal_expr(literal, inner)?)),
        (Ty::Bool, LiteralKind::Bool(b)) => Expr::Bool(*b),
        (Ty::Int, LiteralKind::Integer(digits)) => Expr::Int(digits.parse().ok()?),
        (Ty::Decimal, LiteralKind::Integer(text) | LiteralKind::Decimal(text)) => {
            Expr::Dec(text.clone())
        }
        (Ty::String | Ty::Date | Ty::Instant, LiteralKind::String(text)) => {
            Expr::Text(text.clone())
        }
        (Ty::List(element), LiteralKind::List(items)) => Expr::List {
            element: (**element).clone(),
            items: items
                .iter()
                .map(|i| literal_expr(i, element))
                .collect::<Option<Vec<_>>>()?,
        },
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::to_int;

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
