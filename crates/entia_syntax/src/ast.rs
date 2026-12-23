//! Lowering from the lossless syntax tree to a small owned AST for the
//! checker. `Error` nodes (members with a syntax error) are dropped here, and
//! the places where something was dropped are recorded so the checker can
//! collapse cascades (SPEC.md §10.1).

use crate::syntax_kind::{SyntaxKind, SyntaxNode, SyntaxToken};
use entia_diagnostics::{Position, Span};
use rowan::TextSize;

/// Byte offset to line/column (columns count Unicode scalar values).
pub struct LineIndex<'a> {
    text: &'a str,
    line_starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str) -> Self {
        let mut line_starts = vec![0];
        line_starts.extend(text.match_indices('\n').map(|(i, _)| i + 1));
        LineIndex { text, line_starts }
    }

    pub fn position(&self, offset: TextSize) -> Position {
        let offset = usize::from(offset);
        let line = self.line_starts.partition_point(|&s| s <= offset) - 1;
        let column = self.text[self.line_starts[line]..offset].chars().count();
        Position {
            line: line as u32 + 1,
            column: column as u32 + 1,
        }
    }

    pub fn span(&self, range: rowan::TextRange) -> Span {
        Span {
            start: self.position(range.start()),
            end: self.position(range.end()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclKind {
    Value,
    /// A list of fields that values fit (SPEC.md §7.18).
    Shape,
    Aggregate,
    /// An owned, keyed part of an aggregate (SPEC.md §7.14.1).
    Entity,
    /// The states of a dimension (SPEC.md §7.1): `state OrderLifecycle {
    /// start Draft { } ... }`. Its one dimension has the declaration's
    /// name.
    State,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeRef {
    pub name: Name,
    /// `Some` when `<...>` was written, even if empty.
    pub args: Option<Vec<TypeRef>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub name: Name,
    pub ty: TypeRef,
    /// The span of the `identity` marker, when present (SPEC.md §7.14.1).
    pub identity: Option<Span>,
    /// The span of the `generated` marker in front of `identity`, when
    /// present (SPEC.md §7.34.1).
    pub generated: Option<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateCase {
    pub name: Name,
    pub fields: Vec<Field>,
    /// The `start` marker in front (SPEC.md §7.1).
    pub start: Option<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dimension {
    pub name: Name,
    pub states: Vec<StateCase>,
    /// A state of this dimension had a syntax error and was dropped.
    pub has_broken_states: bool,
    /// For a field typed by a `state` declaration (SPEC.md §7.1): the
    /// file of that declaration, where the states' spans are.
    pub from: Option<String>,
    /// The `transitions` block of a state declaration (SPEC.md §7.1.1);
    /// `None` when it has none.
    pub transitions: Option<Vec<Transition>>,
}

/// `Draft or Placed to Cancelled` in a `transitions` block (SPEC.md
/// §7.1.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transition {
    pub sources: Vec<Name>,
    pub target: Name,
}

/// `all`, `any` or `no` (SPEC.md §7.14.5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Quantifier {
    All,
    Any,
    No,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Is {
        dimension: Name,
        states: Vec<Name>,
    },
    /// `all | any | no list.dimension is States`.
    Quant {
        quantifier: Quantifier,
        /// `line` in `all line.parcels.state is Sent` (SPEC.md §7.14.10).
        owner: Option<Name>,
        list: Name,
        dimension: Name,
        states: Vec<Name>,
    },
    /// `line.dimension is States`: the loop's line, in `for each`.
    LineIs {
        line: Name,
        dimension: Name,
        states: Vec<Name>,
    },
    Literal(bool),
    /// A part the state checker cannot read: data, or a form of state test
    /// it does not know yet (SPEC.md §7.7). A whole rule that is `Data`
    /// is a rule on data.
    Data(ValueExpr),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
}

impl Expr {
    /// Every plain `dimension is States` atom, in source order.
    pub fn atoms(&self) -> Vec<(&Name, &[Name])> {
        let mut out = Vec::new();
        self.collect_atoms(&mut out);
        out
    }

    /// Whether some part is one the state checker cannot read.
    pub fn has_data(&self) -> bool {
        self.leaves().iter().any(|e| matches!(e, Expr::Data(_)))
    }

    /// The first part the state checker cannot read, if any.
    pub fn first_data(&self) -> Option<&ValueExpr> {
        self.leaves().into_iter().find_map(|e| match e {
            Expr::Data(v) => Some(v),
            _ => None,
        })
    }

    /// Every atom (`is`, quantifier, loop line, literal), in source order.
    pub fn leaves(&self) -> Vec<&Expr> {
        match self {
            Expr::Not(e) => e.leaves(),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => {
                let mut out = a.leaves();
                out.extend(b.leaves());
                out
            }
            atom => vec![atom],
        }
    }

    fn collect_atoms<'a>(&'a self, out: &mut Vec<(&'a Name, &'a [Name])>) {
        match self {
            Expr::Is { dimension, states } => out.push((dimension, states)),
            Expr::Literal(_) | Expr::Quant { .. } | Expr::LineIs { .. } | Expr::Data(_) => {}
            Expr::Not(e) => e.collect_atoms(out),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => {
                a.collect_atoms(out);
                b.collect_atoms(out);
            }
        }
    }
}

/// A rule `name: condition`: an invariant of a value, an aggregate or an
/// entity, or a `requires` rule (SPEC.md §7.7). `expr` is the condition
/// as written, one `Bool` expression; `reading` is what the state checker
/// reads of it ([`rule_expr`]), worked out once.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invariant {
    pub name: Name,
    pub expr: ValueExpr,
    pub reading: Expr,
}

impl Invariant {
    pub fn new(name: Name, expr: ValueExpr) -> Invariant {
        let reading = rule_expr(&expr);
        Invariant {
            name,
            expr,
            reading,
        }
    }

    /// Whether the rule reads data: then it is not read by the state
    /// checker alone (SPEC.md §7.7).
    pub fn reads_data(&self) -> bool {
        self.reading.has_data()
    }

    /// Whether the rule of an entity's deletion is worked out on the
    /// entity a drop names (SPEC.md §7.25.2): it reads data, or tests the
    /// entity's own lists, which the tags of the entity do not decide.
    pub fn read_on_entity(&self) -> bool {
        self.reading.has_data()
            || self
                .reading
                .leaves()
                .iter()
                .any(|l| matches!(l, Expr::Quant { .. }))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl {
    pub kind: DeclKind,
    /// The word `intrinsic` before the declaration (SPEC.md §7.21).
    pub intrinsic: Option<Span>,
    /// `None` when the name had a syntax error (the declaration is then not
    /// declared, SPEC.md §3.4).
    pub name: Option<Name>,
    pub fields: Vec<Field>,
    pub dimensions: Vec<Dimension>,
    /// The invariants, as written: of a value over its fields (SPEC.md
    /// §7.19.1) or over `value` in a refinement (§7.23); of an aggregate
    /// or an entity over its states and data (§7.7, §7.44, §7.45).
    pub invariants: Vec<Invariant>,
    /// `refines Base` after the name of a value (SPEC.md §7.23).
    pub refines: Option<TypeRef>,
    /// `is A or B or ...` after the name of a value: the cases of a
    /// choice (SPEC.md §7.29.2); empty for any other declaration.
    pub cases: Vec<TypeRef>,
    /// `is A and B` or `refines A and B` after the name of a value: the
    /// sides of a combination (SPEC.md §7.31); empty for any other
    /// declaration.
    pub sides: Vec<TypeRef>,
    /// The sides follow `refines`, so the body may hold rules (SPEC.md
    /// §7.31.1).
    pub sides_refine: bool,
    /// The checker has given the combination the fields of its sides
    /// (SPEC.md §7.31.2); a declaration as written has none.
    pub expanded: bool,
    /// The value with type parameters this declaration was made from, for
    /// the types its name says (`Counted<String>`, SPEC.md §7.49.6); a
    /// declaration as written has none.
    pub instance_of: Option<String>,
    /// The types it was made for, as written in its name.
    pub instance_args: Vec<TypeRef>,
    /// The `{` of the body of a choice, when it has one (an error,
    /// SPEC.md §7.29.2); `None` for any other declaration.
    pub body: Option<Span>,
    /// The operators and functions a shape asks for (SPEC.md §7.24.1).
    pub signatures: Vec<ShapeSignature>,
    /// The constants a shape asks for (SPEC.md §7.42.5).
    pub constants: Vec<ShapeConstant>,
    /// `<Item: Type>` after the name of a shape: what stands for the type
    /// that fits it (SPEC.md §7.24.1).
    pub type_parameters: Vec<TypeParameter>,
    /// Some member had a syntax error and was dropped.
    pub has_broken_members: bool,
    /// The cases of an enumeration (SPEC.md §7.53): the declaration is
    /// then the refinement it means, with the rule `isCase`; `None` for
    /// any other declaration.
    pub enumeration: Option<Enumeration>,
}

/// What an `enumeration` declares besides its refinement (SPEC.md §7.53).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Enumeration {
    /// The word `enumeration`.
    pub word: Span,
    /// The cases, in the order written.
    pub cases: Vec<EnumerationCase>,
}

/// `never := "never"` (SPEC.md §7.53.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumerationCase {
    pub name: Name,
    pub value: ValueExpr,
}

/// The name of the one rule of an enumeration (SPEC.md §7.53.2).
pub const IS_CASE: &str = "isCase";

/// Whether a case's value is a literal an enumeration takes (SPEC.md
/// §7.53.1): a text, a number, or `-` before a number.
pub fn enumeration_literal(value: &ValueExpr) -> bool {
    match &value.ungrouped().kind {
        ValueExprKind::String(_) | ValueExprKind::Integer(_) => true,
        ValueExprKind::Unary {
            op: UnaryOp::Neg,
            of,
            ..
        } => matches!(of.kind, ValueExprKind::Integer(_)),
        _ => false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActionKind {
    Change,
    New,
    Delete,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: Name,
    pub ty: TypeRef,
}

/// `field: param`: a supplied state field, or a field set by a `new` action.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldInit {
    pub field: Name,
    pub param: Name,
}

/// `field := expression` where the value is more than a name (SPEC.md
/// §7.12.2, §7.12.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComputedInit {
    pub field: Name,
    pub value: ValueExpr,
}

/// `d: A | B to C { field: param }` (SPEC.md §7.12.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Move {
    pub dimension: Name,
    pub sources: Vec<Name>,
    pub target: Name,
    pub supplies: Vec<FieldInit>,
    /// Supplied fields given by an expression.
    pub computed: Vec<ComputedInit>,
    /// A supplied field had a syntax error and was dropped.
    pub has_broken_supplies: bool,
}

/// A field edit of a change action (SPEC.md §7.12.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldEdit {
    /// `field = param`
    Assign { field: Name, param: Name },
    /// `field := expression` (SPEC.md §7.12.2).
    Compute { field: Name, value: ValueExpr },
    /// `field.operation(param)`, or `lines[key].drop()`: then `operation`
    /// is `remove`, `param` the key and `deletion` the rest (SPEC.md
    /// §7.25.2).
    List {
        field: Name,
        operation: Name,
        param: Name,
        deletion: Option<DeletionUse>,
    },
}

/// `lines[key].drop()`: the list in front of `[`, and the deletion of the
/// entity (SPEC.md §7.25.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeletionUse {
    pub list: Name,
    pub name: Name,
}

impl If {
    pub fn new(cond: ValueExpr, then: Vec<Stmt>, otherwise: Vec<Stmt>) -> If {
        If {
            reading: rule_expr(&cond),
            cond,
            then,
            otherwise,
        }
    }

    /// The condition, when it reads data (SPEC.md §7.7): then the state
    /// checker takes either branch.
    pub fn data(&self) -> Option<&ValueExpr> {
        self.reading.has_data().then_some(&self.cond)
    }
}

impl FieldEdit {
    pub fn field(&self) -> &Name {
        match self {
            FieldEdit::Assign { field, .. }
            | FieldEdit::Compute { field, .. }
            | FieldEdit::List { field, .. } => field,
        }
    }
}

/// `name(arg, ...)`: a call of a private action (SPEC.md §7.13.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    pub name: Name,
    pub args: Vec<Name>,
    /// The whole call, from the name to `)`.
    pub span: Span,
}

/// What `lines[key].` or `line.` changes: a move of a line dimension or a
/// field of the line (SPEC.md §7.14.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LineChange {
    Move(Move),
    Assign {
        field: Name,
        param: Name,
    },
    /// `field := expression` (SPEC.md §7.12.11): inside `for each` the
    /// expression may read the loop's entity (§7.12.13).
    Compute {
        field: Name,
        value: ValueExpr,
    },
    /// `field.operation(param)` on a list field of the entity.
    List {
        field: Name,
        operation: Name,
        param: Name,
    },
    /// `parcels[key].change`: one entity of a list of this entity (SPEC.md
    /// §7.14.10).
    Nested {
        list: Name,
        key: Name,
        change: Box<LineChange>,
    },
    /// `parcels[key].drop()`: the entity leaves the list of this entity
    /// through the deletion `name` (SPEC.md §7.14.10).
    Drop {
        list: Name,
        key: Name,
        name: Name,
    },
}

/// `for each line in lines [where c] { ... }` (SPEC.md §7.14.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForEach {
    pub line: Name,
    /// `line` in `for each parcel in line.parcels` (SPEC.md §7.14.10).
    pub owner: Option<Name>,
    pub list: Name,
    /// The members; `where c` is an `if c` around them (SPEC.md §7.14.4).
    pub body: Vec<Stmt>,
}

/// `if c { ... } else { ... }`; `else if` is an `otherwise` that holds one
/// `if` (SPEC.md §7.14.6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct If {
    /// The condition as written (SPEC.md §7.7).
    pub cond: ValueExpr,
    /// What the state checker reads of it ([`rule_expr`]).
    pub reading: Expr,
    pub then: Vec<Stmt>,
    pub otherwise: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StmtKind {
    /// `let name := expression` (SPEC.md §7.12.11).
    Let {
        name: Name,
        ty: Option<TypeRef>,
        value: ValueExpr,
    },
    Move(Move),
    Edit(FieldEdit),
    Call(Call),
    /// `lines[key].change`
    Line {
        list: Name,
        key: Name,
        change: LineChange,
    },
    /// `line.change`, the loop's line
    Each {
        line: Name,
        change: LineChange,
    },
    ForEach(ForEach),
    If(If),
}

/// A member of a change action's body (SPEC.md §3 `change_member`). Bodies
/// keep source order, which is the expansion order of SPEC.md §7.13.3.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stmt {
    pub kind: StmtKind,
    /// From the member's first token to its last.
    pub span: Span,
}

/// `d: State { field: param }` in a `new` action (SPEC.md §7.12.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StartState {
    pub dimension: Name,
    pub state: Name,
    pub supplies: Vec<FieldInit>,
    /// Supplied fields given by an expression (not supported yet).
    pub computed: Vec<ComputedInit>,
    pub has_broken_supplies: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Action {
    pub aggregate: Name,
    pub name: Name,
    /// The span of `Aggregate.name`.
    pub dotted: Span,
    /// The `private` marker of a helper action (SPEC.md §7.13).
    pub private: Option<Span>,
    pub params: Vec<Param>,
    pub kind: ActionKind,
    /// The position right after the `)` of the parameter list.
    pub params_end: Position,
    /// The body of a change action.
    pub body: Vec<Stmt>,
    /// Fields set by a constructor's `return`.
    pub inits: Vec<FieldInit>,
    /// The type after a constructor's `return` (SPEC.md §7.25.1); for
    /// `return Unidentified<Order> { ... }` the type in the brackets.
    pub returned: Option<Name>,
    /// The name in front of the brackets of `return Unidentified<Order>`
    /// (SPEC.md §7.34.2).
    pub wrapper: Option<Name>,
    /// The `requires` rules, as written (SPEC.md §7.12.1, §7.25.1,
    /// §7.25.2). [`Action::guard`] is what the state checker reads of
    /// them.
    pub requires: Vec<Invariant>,
    /// A constructor's fields given by an expression (not supported yet).
    pub computed_inits: Vec<ComputedInit>,
    pub starts: Vec<StartState>,
    /// A body member (at any depth) had a syntax error and was dropped.
    pub has_broken_members: bool,
    /// A constructor with `if` (SPEC.md §7.57): its body as written, with
    /// its `let`s by their place in `body` and its returns by number. The
    /// first return is the one in `inits`, `computed_inits`, `starts`,
    /// `returned` and `wrapper`; return `k` after it is `others[k - 1]`.
    /// `None` for a constructor without `if`.
    pub branches: Option<Vec<CtorStmt>>,
    /// The returns of a constructor with `if` after its first (SPEC.md
    /// §7.57).
    pub others: Vec<Return>,
}

/// A statement of a constructor with `if` (SPEC.md §7.57).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CtorStmt {
    /// The `let` at this place of the constructor's `body`.
    Let(usize),
    If {
        cond: ValueExpr,
        /// The `if` word.
        span: Span,
        then: Vec<CtorStmt>,
        otherwise: Vec<CtorStmt>,
    },
    /// The return of this number: 0 is the constructor's own members.
    Return { index: usize, span: Span },
}

/// What one `return Type { ... }` of a constructor gives (SPEC.md §7.25.1,
/// §7.57).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Return {
    pub returned: Option<Name>,
    pub wrapper: Option<Name>,
    pub inits: Vec<FieldInit>,
    pub computed_inits: Vec<ComputedInit>,
    pub starts: Vec<StartState>,
}

impl Action {
    /// The rules that read states only, which the state checker checks
    /// exactly (SPEC.md §7.7).
    pub fn state_rules(&self) -> impl Iterator<Item = &Invariant> {
        self.requires.iter().filter(|r| !r.reads_data())
    }

    /// The rules that read data (SPEC.md §7.7): worked out when the step
    /// runs. Every rule of a constructor reads data: there are no states
    /// before it (§7.25.1).
    pub fn data_rules(&self) -> impl Iterator<Item = &Invariant> {
        self.requires
            .iter()
            .filter(|r| r.reads_data() || self.kind == ActionKind::New)
    }

    /// What the state checker reads of the rules (SPEC.md §7.7): a rule on
    /// states as it is, a rule that mixes states and data as what may hold
    /// of it, `None` without such rules.
    pub fn guard(&self) -> Option<Expr> {
        if self.kind == ActionKind::New {
            return None;
        }
        self.requires
            .iter()
            .map(|r| match r.reads_data() {
                true => may_hold(&r.reading),
                false => r.reading.clone(),
            })
            .reduce(|a, b| Expr::And(Box::new(a), Box::new(b)))
    }

    /// The rules that mix states and data, with each part on data `true`:
    /// what is checked of their tests of states (SPEC.md §7.7.1).
    pub fn mixed(&self) -> Vec<Expr> {
        self.requires
            .iter()
            .filter(|r| {
                self.kind != ActionKind::New
                    && r.reads_data()
                    && !matches!(r.reading, Expr::Data(_))
            })
            .map(|r| without_data(&r.reading))
            .collect()
    }

    /// Every return of a constructor, in order (SPEC.md §7.57): the
    /// constructor as it would be with only that return. One for a
    /// constructor without `if`, and for any other action itself.
    pub fn returns(&self) -> Vec<std::borrow::Cow<'_, Action>> {
        let mut out = vec![std::borrow::Cow::Borrowed(self)];
        for other in &self.others {
            let mut one = self.clone();
            one.returned = other.returned.clone();
            one.wrapper = other.wrapper.clone();
            one.inits = other.inits.clone();
            one.computed_inits = other.computed_inits.clone();
            one.starts = other.starts.clone();
            one.others = Vec::new();
            out.push(std::borrow::Cow::Owned(one));
        }
        out
    }

    pub fn dotted_name(&self) -> String {
        format!("{}.{}", self.aggregate.text, self.name.text)
    }

    /// The calls of the body, in body order (calls are top-level members).
    pub fn calls(&self) -> Vec<&Call> {
        self.body
            .iter()
            .filter_map(|s| match &s.kind {
                StmtKind::Call(c) => Some(c),
                _ => None,
            })
            .collect()
    }

    /// Whether a move anywhere in the body (of the aggregate or of a line) lost
    /// a supplied field to a syntax error.
    pub fn has_broken_supplies(&self) -> bool {
        fn any(body: &[Stmt]) -> bool {
            body.iter().any(|s| match &s.kind {
                StmtKind::Move(m)
                | StmtKind::Line {
                    change: LineChange::Move(m),
                    ..
                }
                | StmtKind::Each {
                    change: LineChange::Move(m),
                    ..
                } => m.has_broken_supplies,
                StmtKind::If(i) => any(&i.then) || any(&i.otherwise),
                StmtKind::ForEach(each) => any(&each.body),
                _ => false,
            })
        }
        any(&self.body)
    }

    /// Every move of an aggregate dimension, at any depth, in body order.
    pub fn moves(&self) -> Vec<&Move> {
        fn collect<'a>(body: &'a [Stmt], out: &mut Vec<&'a Move>) {
            for s in body {
                match &s.kind {
                    StmtKind::Move(m) => out.push(m),
                    StmtKind::If(i) => {
                        collect(&i.then, out);
                        collect(&i.otherwise, out);
                    }
                    _ => {}
                }
            }
        }
        let mut out = Vec::new();
        collect(&self.body, &mut out);
        out
    }
}

/// A literal argument of a command member (SPEC.md §7.16.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiteralKind {
    /// The digits, without `_` separators.
    Integer(String),
    /// As written, without `_` separators.
    Decimal(String),
    /// The text between the quotes, escapes resolved.
    String(String),
    Bool(bool),
    None,
    /// A let name: a reference to the aggregate it names.
    Name(String),
    List(Vec<Literal>),
    Record {
        name: Name,
        fields: Vec<(Name, Literal)>,
    },
    /// `OrderLine.create(args)`: a call of an entity's constructor
    /// (SPEC.md §7.25.1).
    Construct {
        ty: Name,
        name: Name,
        args: Vec<Literal>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Literal {
    pub kind: LiteralKind,
    pub span: Span,
}

/// `let x = Aggregate.name(args)` or `x.name(args)` (SPEC.md §7.16.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandMember {
    /// The let name of a creating member.
    pub binding: Option<Name>,
    /// The aggregate of a creating member, or the receiver of a call.
    pub target: Name,
    pub action: Name,
    pub args: Vec<Literal>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Command {
    pub name: Name,
    pub members: Vec<CommandMember>,
    /// A member had a syntax error and was dropped.
    pub has_broken_members: bool,
    /// The parameters, `uses` block and statements of a command with
    /// effects (SPEC.md §7.26); `None` for a command of §7.16.
    pub effects: Option<EffectBody>,
}

/// What a command with effects has (SPEC.md §7.26.3, §7.26.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectBody {
    pub params: Vec<Param>,
    /// The type of the value the command gives (SPEC.md §7.52.1).
    pub result: Option<TypeRef>,
    /// The `name: expression` lines of `ensures` (SPEC.md §7.52.2).
    pub ensures: Vec<(Name, ValueExpr)>,
    /// `None` when the body does not begin with `uses`.
    pub uses: Option<Uses>,
    /// The statements after the `uses` block.
    pub body: Vec<Statement>,
    /// The `{` that opens the command's body.
    pub open: Span,
}

/// `uses { Console }` (SPEC.md §7.26.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Uses {
    pub names: Vec<Name>,
    /// What removing each name removes: its line in the block.
    pub removals: Vec<Span>,
    /// The `}` of the block.
    pub close: Span,
}

/// `intrinsic effect Console { supports { console } }` (SPEC.md §7.26.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectDecl {
    pub intrinsic: Option<Span>,
    /// The word `effect`.
    pub word: Span,
    pub name: Name,
    /// The deployable kinds of its `supports` block (SPEC.md §13.4).
    pub supports: Vec<Name>,
    /// The word `commit` of its `commit { }` block (SPEC.md §7.32.2).
    pub commit: Option<Span>,
    pub has_broken_members: bool,
}

/// What an operation does, the word in front of `operation` (SPEC.md
/// §7.32.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OperationKind {
    /// Changes nothing.
    Read,
    /// Happens right away and stays, also when the command fails later.
    Immediate,
    /// Changes the command's pending changes; they land when it ends well.
    Atomic,
}

impl OperationKind {
    pub fn word(self) -> &'static str {
        match self {
            OperationKind::Read => "read",
            OperationKind::Immediate => "immediate",
            OperationKind::Atomic => "atomic",
        }
    }

    pub fn from_word(word: &str) -> Option<OperationKind> {
        match word {
            "read" => Some(OperationKind::Read),
            "immediate" => Some(OperationKind::Immediate),
            "atomic" => Some(OperationKind::Atomic),
            _ => None,
        }
    }
}

/// `intrinsic operation Console.ask<Answer: Type>(question: String):
/// Answer { }` (SPEC.md §7.26.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperationDecl {
    pub intrinsic: Span,
    /// `read`, `immediate` or `atomic` (SPEC.md §7.32.1); `None` when the
    /// word is missing.
    pub kind: Option<(OperationKind, Span)>,
    pub effect: Name,
    pub name: Name,
    pub type_parameters: Vec<TypeParameter>,
    pub params: Vec<Param>,
    /// `None` for an operation that gives no value.
    pub result: Option<TypeRef>,
}

/// An operator with one operand (SPEC.md §7.17.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

/// The word an operator has in the name of its file (SPEC.md §7.20.2),
/// with two operands, or with one for `not`; `None` when the text is not
/// an operator that a program can declare. `-` with one operand is
/// `negate`, and the standard library's `=` and `/=` are `equal` and
/// `notEqual` ([`operator_name`]).
pub fn operator_word(symbol: &str) -> Option<&'static str> {
    Some(match symbol {
        "+" => "plus",
        "-" => "minus",
        "*" => "times",
        "<" => "lessThan",
        "<=" => "atMost",
        ">" => "greaterThan",
        ">=" => "atLeast",
        "not" => "not",
        "and" => "and",
        "or" => "or",
        "implies" => "implies",
        _ => return None,
    })
}

/// The operator a word of a file name stands for, and how many
/// operands it has there: the reverse of [`operator_name`].
pub fn operator_of_word(word: &str) -> Option<(&'static str, usize)> {
    match word {
        "negate" => return Some(("-", 1)),
        "equal" => return Some(("=", 2)),
        "notEqual" => return Some(("/=", 2)),
        _ => {}
    }
    [
        "+", "-", "*", "<", "<=", ">", ">=", "not", "and", "or", "implies",
    ]
    .into_iter()
    .find(|s| operator_word(s) == Some(word))
    .map(|s| (s, if s == "not" { 1 } else { 2 }))
}

/// The concepts as a file name has them (SPEC.md §1.3).
pub const CONCEPTS: [&str; 14] = [
    "value",
    "state",
    "shape",
    "aggregate",
    "entity",
    "action",
    "constructor",
    "deletion",
    "command",
    "function",
    "operator",
    "type",
    "effect",
    "operation",
];

/// The concept of an action-like declaration (SPEC.md §1.3, §7.25):
/// `action`, `constructor` or `deletion`.
pub fn action_concept(kind: ActionKind) -> &'static str {
    match kind {
        ActionKind::Change => "action",
        ActionKind::New => "constructor",
        ActionKind::Delete => "deletion",
    }
}

/// The word of a concept in a file name (SPEC.md §1.3).
/// The word that starts a declaration: `enumeration` for an enumeration
/// (SPEC.md §7.53.1), else the word of its kind.
pub fn decl_concept_word(decl: &Decl) -> &'static str {
    match decl.enumeration {
        Some(_) => "enumeration",
        None => concept_word(decl.kind),
    }
}

pub fn concept_word(kind: DeclKind) -> &'static str {
    match kind {
        DeclKind::Value => "value",
        DeclKind::Shape => "shape",
        DeclKind::Aggregate => "aggregate",
        DeclKind::Entity => "entity",
        DeclKind::State => "state",
    }
}

fn push_types(out: &mut String, types: &[&str]) {
    for ty in types {
        out.push('.');
        out.push_str(ty);
    }
}

/// The name of an operator, which is that of its file without `.entia`:
/// the word of the operator, `operator`, and the types of its
/// parameters, `plus.operator.Money.Money`, `negate.operator.Money`
/// (SPEC.md §1.3, §7.20.2).
pub fn operator_name(symbol: &str, types: &[&str]) -> String {
    let word = match (symbol, types.len()) {
        ("-", 1) => "negate",
        ("=", _) => "equal",
        ("/=", _) => "notEqual",
        _ => operator_word(symbol).unwrap_or("operator"),
    };
    let mut out = format!("{word}.operator");
    push_types(&mut out, types);
    out
}

/// The name of a function's file without `.entia`: the name,
/// `function`, and the types of its parameters,
/// `describe.function.Money` (SPEC.md §1.3).
pub fn function_file_name(name: &str, params: &[Param]) -> String {
    let types: Vec<&str> = params.iter().map(|p| p.ty.name.text.as_str()).collect();
    let mut out = format!("{name}.function");
    push_types(&mut out, &types);
    out
}

/// The name a call uses for a function: `describe` for
/// `describe.function.Money` (SPEC.md §7.24.5).
pub fn called_name(name: &str) -> &str {
    // A constant, `Int.zero`, is called by its whole name (SPEC.md §7.42.6).
    if name.starts_with(|c: char| c.is_ascii_uppercase()) {
        return name;
    }
    name.split('.').next().unwrap_or(name)
}

/// The name of an operator's file without `.entia` (SPEC.md §7.20.2).
pub fn operator_file_name(symbol: &str, params: &[Param]) -> String {
    let types: Vec<&str> = params.iter().map(|p| p.ty.name.text.as_str()).collect();
    operator_name(symbol, &types)
}

/// The name, without `.entia`, of the file a declaration must be in
/// (SPEC.md §1.3): `Money.value`, `Order.confirm.action`,
/// `shipOrder.command`, `describe.function.Money`,
/// `plus.operator.Money.Money`, `List.type`. `None` when the file holds
/// no declaration whose name parsed.
pub fn required_file_name(file: &SourceFile) -> Option<String> {
    if let Some(decl) = &file.decl {
        let name = decl.name.as_ref()?;
        return Some(format!("{}.{}", name.text, decl_concept_word(decl)));
    }
    if let Some(action) = &file.action {
        return Some(format!(
            "{}.{}",
            action.dotted_name(),
            action_concept(action.kind)
        ));
    }
    if let Some(command) = &file.command {
        return Some(format!("{}.command", command.name.text));
    }
    if let Some(constant) = &file.constant {
        return Some(format!("{}.constant", constant.full_name()));
    }
    if let Some(function) = &file.function {
        return Some(match &function.operator {
            Some(operator) => operator_file_name(&operator.text, &function.params),
            None => function_file_name(called_name(&function.name.text), &function.params),
        });
    }
    if let Some(of) = &file.intrinsic_type {
        return Some(format!("{}.type", of.name.text));
    }
    if let Some(effect) = &file.effect {
        return Some(format!("{}.effect", effect.name.text));
    }
    if let Some(operation) = &file.operation {
        return Some(format!(
            "{}.{}.operation",
            operation.effect.text, operation.name.text
        ));
    }
    None
}

/// The names of the functions that several files declare, from the
/// names of the files without `.entia` (`describe.function.Money`,
/// `describe.function.Weight`): each such function is known by its
/// file's name (SPEC.md §7.24.5).
pub fn shared_function_names<'s>(stems: impl IntoIterator<Item = &'s str>) -> Vec<String> {
    // The first file name of each function name; the same file name in
    // two folders is one function declared twice, not two of one name.
    let mut seen: Vec<(&str, &str)> = Vec::new();
    let mut shared: Vec<String> = Vec::new();
    for stem in stems {
        let mut parts = stem.split('.');
        let (Some(name), Some("function")) = (parts.next(), parts.next()) else {
            continue;
        };
        match seen.iter().find(|(n, _)| *n == name) {
            Some((_, first)) if *first != stem => {
                if !shared.iter().any(|s| s == name) {
                    shared.push(name.to_string());
                }
            }
            Some(_) => {}
            None => seen.push((name, stem)),
        }
    }
    shared
}

/// An operator with two operands (SPEC.md §7.17.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Add,
    Sub,
    Mul,
}

impl BinaryOp {
    pub fn text(self) -> &'static str {
        match self {
            BinaryOp::Implies => "implies",
            BinaryOp::Or => "or",
            BinaryOp::And => "and",
            BinaryOp::Equal => "=",
            BinaryOp::NotEqual => "/=",
            BinaryOp::Less => "<",
            BinaryOp::LessEqual => "<=",
            BinaryOp::Greater => ">",
            BinaryOp::GreaterEqual => ">=",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
        }
    }
}

/// An expression of a function (SPEC.md §7.17.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueExprKind {
    /// The digits, without `_` separators.
    Integer(String),
    /// As written, without `_` separators.
    Decimal(String),
    /// The text between the quotes, escapes resolved.
    String(String),
    /// A string with names inside (SPEC.md §7.30): the texts between the
    /// names (`String`) and the names (`Name`), in order.
    Template(Vec<ValueExpr>),
    Bool(bool),
    None,
    /// A parameter or a let.
    Name(String),
    Call {
        name: Name,
        args: Vec<ValueExpr>,
        /// The closing `)`.
        close: Span,
    },
    Record {
        name: Name,
        /// `Identity<OrderLine> { value := code }` (SPEC.md §7.14.9): the
        /// type arguments, if any.
        args: Option<Vec<TypeRef>>,
        fields: Vec<(Name, ValueExpr)>,
    },
    With {
        base: Box<ValueExpr>,
        fields: Vec<(Name, ValueExpr)>,
    },
    Field {
        of: Box<ValueExpr>,
        field: Name,
    },
    /// `a.field(args)`: a call of the function the value `a` keeps in its
    /// field (SPEC.md §7.50.3).
    FieldCall {
        of: Box<ValueExpr>,
        field: Name,
        args: Vec<ValueExpr>,
        /// The closing `)`.
        close: Span,
    },
    List(Vec<ValueExpr>),
    Unary {
        op: UnaryOp,
        op_span: Span,
        of: Box<ValueExpr>,
    },
    Binary {
        op: BinaryOp,
        op_span: Span,
        left: Box<ValueExpr>,
        right: Box<ValueExpr>,
    },
    Group(Box<ValueExpr>),
    /// `lambda a, b => body` (SPEC.md §7.39.2): the names, each with its
    /// type when written, the `=>`, and the expression.
    Lambda {
        params: Vec<(Name, Option<TypeRef>)>,
        arrow: Span,
        body: Box<ValueExpr>,
    },
    /// `name is none` (SPEC.md §7.27.3): what is tested.
    IsNone(Box<ValueExpr>),
    /// `lifecycle is Draft or Placed` (SPEC.md §7.7): what is tested, and
    /// the states.
    IsStates {
        of: Box<ValueExpr>,
        states: Vec<Name>,
    },
    /// `option else fallback` (SPEC.md §7.27.8).
    Else {
        of: Box<ValueExpr>,
        otherwise: Box<ValueExpr>,
    },
    /// `Int.zero`: a constant of a type (SPEC.md §7.42.3).
    Constant {
        owner: Name,
        name: Name,
    },
    /// `Effect.name(args)`: a call of an operation (SPEC.md §7.26.4).
    Operation {
        effect: Name,
        name: Name,
        args: Vec<ValueExpr>,
        /// The closing `)`.
        close: Span,
    },
    /// `x.name(args)`: a call of an action of the aggregate in the let `x`
    /// (SPEC.md §7.28.2).
    ActionCall {
        target: Name,
        name: Name,
        args: Vec<ValueExpr>,
        /// The closing `)`.
        close: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueExpr {
    pub kind: ValueExprKind,
    pub span: Span,
}

impl ValueExpr {
    /// The expression without the parentheses around it.
    pub fn ungrouped(&self) -> &ValueExpr {
        match &self.kind {
            ValueExprKind::Group(inner) => inner.ungrouped(),
            _ => self,
        }
    }
}

/// A statement of a function body (SPEC.md §7.17.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Statement {
    /// `let name := value`, or `let name: Type := value` (X17).
    Let {
        name: Name,
        ty: Option<TypeRef>,
        value: ValueExpr,
    },
    /// `var name := value`: a name that can be assigned again.
    Var {
        name: Name,
        ty: Option<TypeRef>,
        value: ValueExpr,
    },
    /// `name := value`.
    Assign {
        name: Name,
        value: ValueExpr,
    },
    /// `let a, b := x, y` and, with `var`, `var a, b := x, y`: every value
    /// is computed before the names are in scope.
    LetMany {
        names: Vec<Name>,
        values: Vec<ValueExpr>,
        var: bool,
    },
    /// `a, b := x, y`: every value is computed before a name gets one.
    AssignMany {
        names: Vec<Name>,
        values: Vec<ValueExpr>,
    },
    /// `for each name in from to to { body }`.
    For {
        name: Name,
        from: ValueExpr,
        to: ValueExpr,
        /// What every round keeps true (SPEC.md §7.19.7).
        invariants: Vec<(Name, ValueExpr)>,
        body: Vec<Statement>,
    },
    /// `for each name in list { body }`: every item of a list, in order
    /// (SPEC.md §7.17.2).
    ForList {
        name: Name,
        list: ValueExpr,
        /// What every round keeps true (SPEC.md §7.19.7).
        invariants: Vec<(Name, ValueExpr)>,
        body: Vec<Statement>,
    },
    /// `repeat { body }` in a command with effects (SPEC.md §7.51): `span`
    /// is the word `repeat`. Its rounds end only with a `return`.
    Repeat {
        span: Span,
        body: Vec<Statement>,
    },
    /// `else if` is an `otherwise` that holds one `If`.
    If {
        cond: ValueExpr,
        then: Vec<Statement>,
        otherwise: Option<Vec<Statement>>,
    },
    Return(ValueExpr),
    /// A call of an operation as a statement of its own (SPEC.md §7.26.4).
    Do(ValueExpr),
    /// `defer Effect.name(args)` (SPEC.md §7.32.3): `span` is the word
    /// `defer`.
    Defer {
        span: Span,
        call: ValueExpr,
    },
    /// `return` without an expression, which ends a command (SPEC.md
    /// §7.26.4).
    Stop(Span),
    /// `when subject { is Case { body } ... }` (SPEC.md §7.29.5). `span`
    /// is the word `when`.
    When {
        span: Span,
        subject: ValueExpr,
        arms: Vec<WhenArm>,
    },
}

/// One `is Case { body }` of a `when` (SPEC.md §7.29.5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WhenArm {
    /// The case of a choice; for `is AuditOption.never` the type before
    /// the dot.
    pub case: TypeRef,
    /// `never` of `is AuditOption.never`: a case of an enumeration (SPEC.md
    /// §7.53.5).
    pub member: Option<Name>,
    pub body: Vec<Statement>,
}

impl Statement {
    /// Every expression of these statements and the blocks in them.
    pub fn exprs<'a>(block: &'a [Statement], out: &mut Vec<&'a ValueExpr>) {
        for statement in block {
            match statement {
                Statement::Let { value, .. }
                | Statement::Var { value, .. }
                | Statement::Assign { value, .. }
                | Statement::Return(value)
                | Statement::Do(value)
                | Statement::Defer { call: value, .. } => out.push(value),
                Statement::Stop(_) => {}
                Statement::AssignMany { values, .. } | Statement::LetMany { values, .. } => {
                    out.extend(values)
                }
                Statement::For {
                    from,
                    to,
                    invariants,
                    body,
                    ..
                } => {
                    out.push(from);
                    out.push(to);
                    out.extend(invariants.iter().map(|(_, e)| e));
                    Statement::exprs(body, out);
                }
                Statement::ForList {
                    list,
                    invariants,
                    body,
                    ..
                } => {
                    out.push(list);
                    out.extend(invariants.iter().map(|(_, e)| e));
                    Statement::exprs(body, out);
                }
                Statement::Repeat { body, .. } => Statement::exprs(body, out),
                Statement::When { subject, arms, .. } => {
                    out.push(subject);
                    for arm in arms {
                        Statement::exprs(&arm.body, out);
                    }
                }
                Statement::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    out.push(cond);
                    Statement::exprs(then, out);
                    if let Some(otherwise) = otherwise {
                        Statement::exprs(otherwise, out);
                    }
                }
            }
        }
    }

    /// The statement returns on every path (SPEC.md §7.17.2).
    fn returns(&self) -> bool {
        match self {
            // Only a `return` ends the rounds of a `repeat` (SPEC.md §7.51).
            Statement::Return(_) | Statement::Stop(_) | Statement::Repeat { .. } => true,
            Statement::If {
                then,
                otherwise: Some(otherwise),
                ..
            } => Statement::block_returns(then) && Statement::block_returns(otherwise),
            Statement::When { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|a| Statement::block_returns(&a.body))
            }
            _ => false,
        }
    }

    pub fn block_returns(block: &[Statement]) -> bool {
        block.last().is_some_and(Statement::returns)
    }

    /// Nothing follows a statement that returns, in this block and the
    /// blocks in it.
    pub fn well_formed(block: &[Statement]) -> bool {
        let nested = block.iter().all(|s| match s {
            Statement::If {
                then, otherwise, ..
            } => {
                Statement::well_formed(then)
                    && otherwise.as_deref().is_none_or(Statement::well_formed)
            }
            Statement::For { body, .. } | Statement::Repeat { body, .. } => {
                Statement::well_formed(body)
            }
            Statement::When { arms, .. } => arms.iter().all(|a| Statement::well_formed(&a.body)),
            _ => true,
        });
        nested
            && !block[..block.len().saturating_sub(1)]
                .iter()
                .any(Statement::returns)
    }
}

/// `constant Int.zero := 0` or `constant Int.zero: Int := 0` (SPEC.md
/// §7.42.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantDecl {
    /// The type the constant belongs to: `Int` of `Int.zero`.
    pub owner: Name,
    /// `zero` of `Int.zero`.
    pub name: Name,
    /// The type written after the name; `None` when the value says it.
    pub ty: Option<TypeRef>,
    pub value: ValueExpr,
    /// A case of an enumeration (SPEC.md §7.53.3), declared in the
    /// enumeration's file.
    pub case: bool,
}

impl ConstantDecl {
    /// `Int.zero`: how the constant is written where it is used.
    pub fn full_name(&self) -> String {
        format!("{}.{}", self.owner.text, self.name.text)
    }
}

/// `constant Item.zero: Item` in a shape (SPEC.md §7.42.5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShapeConstant {
    /// The shape's type parameter, `Item`.
    pub owner: Name,
    pub name: Name,
    pub ty: TypeRef,
}

/// `operator "<"(a: Item, b: Item): Bool` or `function name(of: Item):
/// Type` in a shape (SPEC.md §7.24.1). `Item`, the shape's type
/// parameter, stands for the type that fits the shape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShapeSignature {
    /// `true` for an operator.
    pub operator: bool,
    /// The operator between the quotes, or the name of the function.
    pub name: Name,
    pub params: Vec<Param>,
    pub result: TypeRef,
}

/// `Item: Type`: a type parameter and its limit (SPEC.md §7.22.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeParameter {
    pub name: Name,
    pub limit: Name,
    /// What the body knows of the type: a shape named after the type parameter,
    /// without fields.
    pub unknown: Decl,
}

/// `function name(params): Type { requires, statements }` (SPEC.md §7.17).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    /// For an operator (SPEC.md §7.20) the name its file has, such as
    /// `plus.operator.Money.Money`, at the quoted operator.
    pub name: Name,
    /// The operator between the quotes of `operator "+"(...)`, at the
    /// quoted operator; `None` for a function.
    pub operator: Option<Name>,
    /// The word `intrinsic` before the declaration (SPEC.md §7.21).
    pub intrinsic: Option<Span>,
    /// The type parameters between `<` and `>` (SPEC.md §7.22).
    pub type_parameters: Vec<TypeParameter>,
    pub params: Vec<Param>,
    pub result: TypeRef,
    /// A constant without its type written (SPEC.md §7.42.1): `result` is
    /// only a stand-in, and the value says the type.
    pub result_inferred: bool,
    /// The `requires name: expression` lines (SPEC.md §7.19.2).
    pub requires: Vec<(Name, ValueExpr)>,
    /// The `name: expression` lines of `ensures` (SPEC.md §7.43.1).
    pub ensures: Vec<(Name, ValueExpr)>,
    /// Lets and `if`s, ending with a `return`.
    pub body: Vec<Statement>,
    /// A member had a syntax error and was dropped, or the body is not
    /// statements that end with a `return` (SPEC.md §7.17.2).
    pub has_broken_members: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceFile {
    pub decl: Option<Decl>,
    /// An action whose header parsed (SPEC.md §3.3).
    pub action: Option<Action>,
    /// A command (SPEC.md §7.16).
    pub command: Option<Command>,
    /// A function whose header parsed (SPEC.md §7.17).
    pub function: Option<Function>,
    /// The file holds a function whose header did not parse.
    pub broken_function: bool,
    /// The name of a reserved-kind declaration (SPEC.md §9), if any.
    pub unsupported_name: Option<String>,
    /// `intrinsic type List<Item: Type> { }` (SPEC.md §7.21.1).
    pub intrinsic_type: Option<IntrinsicType>,
    /// `intrinsic effect Console { ... }` (SPEC.md §7.26.1).
    pub effect: Option<EffectDecl>,
    /// `intrinsic operation Console.write(text: String) { }`.
    pub operation: Option<OperationDecl>,
    /// `constant Int.zero := 0` (SPEC.md §7.42).
    pub constant: Option<ConstantDecl>,
    /// The file holds a constant that did not parse.
    pub broken_constant: bool,
    /// The cases of an enumeration (SPEC.md §7.53.3), each as a file of
    /// its own that holds the case's constant; the file itself holds the
    /// enumeration's refinement in `decl`.
    pub cases: Vec<SourceFile>,
    /// The names its `import` lines import, one entry per name, in source
    /// order (SPEC.md §1.5).
    pub imports: Vec<ImportEntry>,
}

/// One import: `operator "+"(Int, Int)` of `import standard {
/// operator "+"(Int, Int) }` (SPEC.md §1.5.1). It names one declaration, as its file name does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportEntry {
    /// The folder's names: `sales`, `pricing` of `sales.pricing`.
    pub folder: Vec<Name>,
    /// The concept: `value`, `shape`, `entity`, `aggregate`, `type`,
    /// `function` or `operator`.
    pub concept: Name,
    /// The name, an operator without its quotes.
    pub name: Name,
    /// The types of the parameters of a function or an operator, by
    /// their names alone; `None` for the other concepts.
    pub params: Option<Vec<Name>>,
    /// The whole entry, from its concept to its end.
    pub span: Span,
    /// What removing this import removes: the entry's line in its block.
    pub removal: Span,
}

impl ImportEntry {
    /// `sales.pricing`.
    pub fn folder_text(&self) -> String {
        self.folder
            .iter()
            .map(|n| n.text.as_str())
            .collect::<Vec<_>>()
            .join(".")
    }

    /// The entry as it is written: `operator "+"(Int, Int)`.
    pub fn entry_text(&self) -> String {
        let params = self
            .params
            .as_ref()
            .map(|p| p.iter().map(|n| n.text.as_str()).collect::<Vec<_>>());
        entry_text(&self.concept.text, &self.name.text, params.as_deref())
    }
}

/// An entry of an `import` line as it is written: `value Int`,
/// `function length(String)`, `operator "+"(Int, Int)`.
pub fn entry_text(concept: &str, name: &str, params: Option<&[&str]>) -> String {
    let name = if concept == "operator" {
        format!("\"{name}\"")
    } else {
        name.to_string()
    };
    match params {
        Some(params) => format!("{concept} {name}({})", params.join(", ")),
        None => format!("{concept} {name}"),
    }
}

/// A type that takes types, which the compiler provides.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntrinsicType {
    /// The word `intrinsic`.
    pub intrinsic: Span,
    pub name: Name,
    pub type_parameters: Vec<TypeParameter>,
}

pub fn lower(root: &SyntaxNode, text: &str) -> SourceFile {
    lower_named(root, text, "", &[])
}

/// `lower` of a file named `stem.entia`: a function whose name is in
/// `shared` is one of several functions of that name, and is known by
/// its file's name, `describe.function.Money` (SPEC.md §7.24.5).
pub fn lower_named(root: &SyntaxNode, text: &str, stem: &str, shared: &[String]) -> SourceFile {
    let index = LineIndex::new(text);
    let lower = Lower {
        stem,
        shared,
        index: &index,
        broken: std::cell::Cell::new(false),
    };
    let mut file = SourceFile::default();
    for node in root.children() {
        match node.kind() {
            SyntaxKind::ValueDecl if file.decl.is_none() => {
                file.decl = Some(lower.decl(&node, DeclKind::Value))
            }
            SyntaxKind::ShapeDecl if file.decl.is_none() => {
                file.decl = Some(lower.decl(&node, DeclKind::Shape))
            }
            SyntaxKind::AggregateDecl if file.decl.is_none() => {
                file.decl = Some(lower.decl(&node, DeclKind::Aggregate))
            }
            SyntaxKind::EntityDecl if file.decl.is_none() => {
                file.decl = Some(lower.decl(&node, DeclKind::Entity))
            }
            SyntaxKind::StateDecl if file.decl.is_none() => {
                let mut decl = lower.decl(&node, DeclKind::State);
                if let Some(name) = decl.name.clone() {
                    let mut dimension = lower.states(&node, name);
                    decl.has_broken_members |= dimension.has_broken_states;
                    dimension.has_broken_states |= decl.has_broken_members;
                    decl.dimensions = vec![dimension];
                }
                file.decl = Some(decl)
            }
            SyntaxKind::ActionDecl | SyntaxKind::ConstructorDecl | SyntaxKind::DeletionDecl
                if file.decl.is_none() && file.action.is_none() =>
            {
                file.action = lower.action(&node)
            }
            SyntaxKind::CommandDecl
                if file.decl.is_none() && file.action.is_none() && file.command.is_none() =>
            {
                file.command = lower.command(&node)
            }
            SyntaxKind::FunctionDecl
                if file.decl.is_none()
                    && file.action.is_none()
                    && file.command.is_none()
                    && file.function.is_none() =>
            {
                file.function = lower.function(&node);
                file.broken_function = file.function.is_none();
            }
            SyntaxKind::TypeDecl => {
                file.intrinsic_type = lower.intrinsic(&node).and_then(|intrinsic| {
                    Some(IntrinsicType {
                        intrinsic,
                        name: lower.name(&node, SyntaxKind::UpperName)?,
                        type_parameters: lower.type_parameters(&node)?,
                    })
                });
            }
            SyntaxKind::EffectDecl => file.effect = lower.effect(&node),
            SyntaxKind::OperationDecl => file.operation = lower.operation(&node),
            // A constant is checked and run as a function without
            // parameters named `Int.zero` (SPEC.md §7.42.6).
            // An enumeration is its refinement, and a constant per case
            // (SPEC.md §7.53.2).
            SyntaxKind::EnumerationDecl if file.decl.is_none() => {
                let (decl, constants) = lower.enumeration(&node);
                file.decl = Some(decl);
                file.cases = constants
                    .into_iter()
                    .map(|c| SourceFile {
                        function: Some(constant_function(&c)),
                        constant: Some(c),
                        ..SourceFile::default()
                    })
                    .collect();
            }
            SyntaxKind::ConstantDecl => {
                file.constant = lower.constant(&node);
                file.broken_constant = file.constant.is_none();
                file.function = file.constant.as_ref().map(constant_function);
            }
            SyntaxKind::ImportDecl => file.imports.extend(lower.imports(&node)),
            SyntaxKind::UnsupportedDecl => {
                file.unsupported_name = tokens(&node)
                    .find(|t| matches!(t.kind(), SyntaxKind::UpperName | SyntaxKind::LowerName))
                    .map(|t| t.text().to_string());
            }
            _ => {}
        }
    }
    file
}

/// A constant is checked and run as a function without parameters named
/// `Int.zero` (SPEC.md §7.42.6).
fn constant_function(c: &ConstantDecl) -> Function {
    Function {
        name: Name {
            text: c.full_name(),
            span: Span {
                start: c.owner.span.start,
                end: c.name.span.end,
            },
        },
        operator: None,
        intrinsic: None,
        type_parameters: Vec::new(),
        params: Vec::new(),
        // Without a type written, a stand-in named after the
        // constant; the checker reads the value's type.
        result: c.ty.clone().unwrap_or_else(|| TypeRef {
            name: Name {
                text: String::new(),
                span: c.name.span,
            },
            args: None,
        }),
        result_inferred: c.ty.is_none(),
        requires: Vec::new(),
        ensures: Vec::new(),
        body: vec![Statement::Return(c.value.clone())],
        has_broken_members: false,
    }
}

/// The text of a string literal token (SPEC.md §2.5), escapes resolved.
fn unescape(token: &str) -> String {
    unescape_inner(&token[1..token.len().saturating_sub(1).max(1)])
}

/// A piece of what is between the quotes, escapes resolved.
fn unescape_inner(inner: &str) -> String {
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('u') => {
                let hex: String = chars.by_ref().skip(1).take_while(|c| *c != '}').collect();
                out.extend(u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32));
            }
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

/// The names inside a string literal token (SPEC.md §7.30.1): for each
/// `{name}`, where its `{` starts and where its `}` ends, in bytes from the
/// start of the token. `\{` is the character.
pub fn names_in_text(token: &str) -> Vec<(usize, usize)> {
    let bytes = token.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            // An escape: `\u{XXXX}` up to its `}`, else one character.
            b'\\' if bytes.get(i + 1) == Some(&b'u') => {
                i = token[i..].find('}').map_or(bytes.len(), |end| i + end + 1);
            }
            b'\\' => i += 2,
            b'{' => {
                let end = token[i..].find('}').map_or(bytes.len(), |end| i + end + 1);
                out.push((i, end));
                i = end;
            }
            _ => i += 1,
        }
    }
    out
}

fn tokens(node: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|element| element.into_token())
}

struct Lower<'a> {
    stem: &'a str,
    shared: &'a [String],
    index: &'a LineIndex<'a>,
    /// A body member of the action being lowered was dropped.
    broken: std::cell::Cell<bool>,
}

impl Lower<'_> {
    /// The entries of an `import` line (SPEC.md §1.5.1); none when the line
    /// has a syntax error.
    fn imports(&self, node: &SyntaxNode) -> Vec<ImportEntry> {
        if node.descendants().any(|n| n.kind() == SyntaxKind::Error)
            || node
                .descendants_with_tokens()
                .filter_map(|e| e.into_token())
                .any(|t| t.kind() == SyntaxKind::ErrorToken)
        {
            return Vec::new();
        }
        let significant = |n: &SyntaxNode| -> Vec<SyntaxToken> {
            n.children_with_tokens()
                .filter_map(|e| e.into_token())
                .filter(|t| !t.kind().is_trivia())
                .collect()
        };
        let name_of = |t: &SyntaxToken| Name {
            text: if t.kind() == SyntaxKind::String {
                unescape(t.text())
            } else {
                t.text().to_string()
            },
            span: self.index.span(t.text_range()),
        };
        // An entry's line in its block.
        let line = |span: Span| Span {
            start: entia_diagnostics::Position {
                line: span.start.line,
                column: 1,
            },
            end: entia_diagnostics::Position {
                line: span.end.line + 1,
                column: 1,
            },
        };
        let folder: Vec<Name> = significant(node)
            .iter()
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .map(name_of)
            .collect();
        let entries: Vec<SyntaxNode> = node
            .children()
            .filter(|n| n.kind() == SyntaxKind::ImportEntry)
            .collect();
        let token_span = |t: &SyntaxToken| self.index.span(t.text_range());
        entries
            .iter()
            .filter_map(|entry| {
                let tokens = significant(entry);
                let (concept, rest) = tokens.split_first()?;
                let (name, rest) = rest.split_first()?;
                // `constant Int.zero`: the name is `Int.zero` (SPEC.md §7.42.4).
                let (name, rest) = match (concept.text(), rest) {
                    ("constant", [dot, last, rest @ ..]) if dot.kind() == SyntaxKind::Dot => (
                        Name {
                            text: format!("{}.{}", name.text(), last.text()),
                            span: Span {
                                start: token_span(name).start,
                                end: token_span(last).end,
                            },
                        },
                        rest,
                    ),
                    _ => (name_of(name), rest),
                };
                let params =
                    (rest.first().map(|t| t.kind()) == Some(SyntaxKind::LeftParen)).then(|| {
                        rest.iter()
                            .filter(|t| {
                                t.kind() == SyntaxKind::UpperName
                                    || (t.kind() == SyntaxKind::Keyword && t.text() == "function")
                            })
                            .map(name_of)
                            .collect()
                    });
                let span = Span {
                    start: token_span(concept).start,
                    end: token_span(tokens.last()?).end,
                };
                Some(ImportEntry {
                    folder: folder.clone(),
                    concept: name_of(concept),
                    name,
                    params,
                    span,
                    removal: line(span),
                })
            })
            .collect()
    }

    fn name(&self, node: &SyntaxNode, kind: SyntaxKind) -> Option<Name> {
        tokens(node)
            .find(|t| t.kind() == kind)
            .map(|t| self.token_name(&t))
    }

    /// The name of a field a node gives or reads: its lowerName (`value`
    /// too, the field of a combination's side without fields, SPEC.md
    /// §7.31.2).
    fn field_name(&self, node: &SyntaxNode) -> Option<Name> {
        tokens(node)
            .find(|t| t.kind() == SyntaxKind::LowerName)
            .map(|t| self.token_name(&t))
    }

    /// The `n`th lowerName token of a node, counted from 0.
    /// The invariants block of a `for each` loop (SPEC.md §7.19.7).
    fn loop_invariants(&self, node: &SyntaxNode) -> Option<Vec<(Name, ValueExpr)>> {
        node.children()
            .flat_map(|n| {
                if n.kind() == SyntaxKind::Invariants {
                    n.children().collect::<Vec<_>>()
                } else {
                    vec![n]
                }
            })
            .filter(|n| n.kind() == SyntaxKind::Invariant)
            .map(|n| {
                let condition = n.children().find(|n| n.kind() == SyntaxKind::Condition)?;
                Some((
                    self.name(&n, SyntaxKind::LowerName)?,
                    self.value_expr(&condition.children().next()?)?,
                ))
            })
            .collect()
    }

    fn nth_name(&self, node: &SyntaxNode, n: usize) -> Option<Name> {
        tokens(node)
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .nth(n)
            .map(|t| self.token_name(&t))
    }

    fn token_name(&self, token: &SyntaxToken) -> Name {
        Name {
            text: token.text().to_string(),
            span: self.index.span(token.text_range()),
        }
    }

    /// The word `intrinsic` when the declaration starts with it.
    fn intrinsic(&self, node: &SyntaxNode) -> Option<Span> {
        tokens(node)
            .find(|t| !t.kind().is_trivia())
            .filter(|t| t.kind() == SyntaxKind::LowerName && t.text() == "intrinsic")
            .map(|t| self.index.span(t.text_range()))
    }

    fn decl(&self, node: &SyntaxNode, kind: DeclKind) -> Decl {
        let mut decl = Decl {
            kind,
            intrinsic: self.intrinsic(node),
            name: self.name(node, SyntaxKind::UpperName),
            fields: Vec::new(),
            dimensions: Vec::new(),
            invariants: Vec::new(),
            refines: None,
            cases: Vec::new(),
            sides: Vec::new(),
            sides_refine: false,
            expanded: false,
            instance_of: None,
            instance_args: Vec::new(),
            body: tokens(node)
                .find(|t| t.kind() == SyntaxKind::LeftBrace)
                .map(|t| self.index.span(t.text_range())),
            signatures: Vec::new(),
            constants: Vec::new(),
            type_parameters: Vec::new(),
            has_broken_members: false,
            enumeration: None,
        };
        match self.type_parameters(node) {
            Some(type_parameters) => decl.type_parameters = type_parameters,
            // A type parameter without its limit (`E0100`): the value
            // keeps its names, with no limit, so that its fields are not
            // reported as unknown types (SPEC.md §7.49.1).
            None => {
                decl.has_broken_members = true;
                decl.type_parameters = self.type_parameters_without_limits(node);
            }
        }
        // `refines Base`, or `refines A and B` (SPEC.md §7.23, §7.31).
        let bases: Vec<SyntaxNode> = node
            .children()
            .filter(|n| n.kind() == SyntaxKind::Type)
            .collect();
        match bases.as_slice() {
            [] => {}
            [base] => decl.refines = self.type_ref(base),
            several => {
                decl.sides_refine = true;
                for side in several {
                    match self.type_ref(side) {
                        Some(side) => decl.sides.push(side),
                        None => decl.has_broken_members = true,
                    }
                }
            }
        }
        if let Some(cases) = node
            .children()
            .find(|n| n.kind() == SyntaxKind::ChoiceCases)
        {
            let combination =
                tokens(&cases).any(|t| t.kind() == SyntaxKind::Keyword && t.text() == "and");
            for case in cases.children().filter(|n| n.kind() == SyntaxKind::Type) {
                match self.type_ref(&case) {
                    Some(case) if combination => decl.sides.push(case),
                    Some(case) => decl.cases.push(case),
                    None => decl.has_broken_members = true,
                }
            }
        } else {
            // Only a choice's body means something on its own (§7.29.2).
            decl.body = None;
        }
        // The rules of an `invariants` block are members like the others.
        let members = node.children().flat_map(|child| {
            if child.kind() == SyntaxKind::Invariants {
                child.children().collect::<Vec<_>>()
            } else {
                vec![child]
            }
        });
        for child in members {
            match child.kind() {
                SyntaxKind::Field => decl.fields.extend(self.field(&child)),
                SyntaxKind::StateDim => decl.dimensions.extend(self.dimension(&child)),
                SyntaxKind::Invariant => match self.invariant(&child) {
                    Some(rule) => decl.invariants.push(rule),
                    None => decl.has_broken_members = true,
                },
                SyntaxKind::ShapeSignature => match self.shape_signature(&child) {
                    Some(signature) => decl.signatures.push(signature),
                    None => decl.has_broken_members = true,
                },
                SyntaxKind::ShapeConstant => match self.shape_constant(&child) {
                    Some(constant) => decl.constants.push(constant),
                    None => decl.has_broken_members = true,
                },
                SyntaxKind::Error => decl.has_broken_members = true,
                _ => {}
            }
        }
        decl
    }

    /// `enumeration Name refines Base { cases }` (SPEC.md §7.53.2): the
    /// refinement it means, whose rule `isCase` says the value is one of
    /// the cases' literals, and one constant per case.
    fn enumeration(&self, node: &SyntaxNode) -> (Decl, Vec<ConstantDecl>) {
        let word = tokens(node)
            .find(|t| t.kind() == SyntaxKind::LowerName && t.text() == "enumeration")
            .map(|t| self.index.span(t.text_range()))
            .unwrap_or_else(|| self.index.span(node.text_range()));
        let mut decl = Decl {
            enumeration: Some(Enumeration {
                word,
                cases: Vec::new(),
            }),
            ..self.decl_without_members(node)
        };
        let filled = self.decl(node, DeclKind::Value);
        decl.has_broken_members |= filled.has_broken_members;
        decl.refines = filled.refines;
        decl.sides = filled.sides;
        decl.sides_refine = filled.sides_refine;
        decl.body = None;
        for case in node
            .children()
            .filter(|n| n.kind() == SyntaxKind::EnumerationCase)
        {
            let name = self.name(&case, SyntaxKind::LowerName);
            let value = case.children().next().and_then(|n| self.value_expr(&n));
            match (name, value, &mut decl.enumeration) {
                (Some(name), Some(value), Some(enumeration)) => {
                    enumeration.cases.push(EnumerationCase { name, value })
                }
                _ => decl.has_broken_members = true,
            }
        }
        if node.children().any(|n| n.kind() == SyntaxKind::Error) {
            decl.has_broken_members = true;
        }
        let cases = decl
            .enumeration
            .as_ref()
            .map(|e| e.cases.clone())
            .unwrap_or_default();
        // `value = "never" or value = "daily"`, of the cases whose value
        // is a literal; the checker reports the others.
        let mut rule: Option<ValueExpr> = None;
        for case in cases.iter().filter(|c| enumeration_literal(&c.value)) {
            let span = case.value.span;
            let equal = ValueExpr {
                kind: ValueExprKind::Binary {
                    op: BinaryOp::Equal,
                    op_span: span,
                    left: Box::new(ValueExpr {
                        kind: ValueExprKind::Name("value".to_string()),
                        span,
                    }),
                    right: Box::new(case.value.clone()),
                },
                span,
            };
            rule = Some(match rule {
                None => equal,
                Some(before) => ValueExpr {
                    span: before.span,
                    kind: ValueExprKind::Binary {
                        op: BinaryOp::Or,
                        op_span: span,
                        left: Box::new(before),
                        right: Box::new(equal),
                    },
                },
            });
        }
        let Some(name) = decl.name.clone() else {
            return (decl, Vec::new());
        };
        // Without its base (`E0100`) it means nothing more.
        if decl.refines.is_none() {
            decl.has_broken_members = true;
            return (decl, Vec::new());
        }
        if let Some(expr) = rule {
            decl.invariants.push(Invariant::new(
                Name {
                    text: IS_CASE.to_string(),
                    span: name.span,
                },
                expr,
            ));
        }
        let constants = cases
            .into_iter()
            .map(|case| ConstantDecl {
                owner: Name {
                    text: name.text.clone(),
                    span: case.name.span,
                },
                ty: Some(TypeRef {
                    name: Name {
                        text: name.text.clone(),
                        span: case.name.span,
                    },
                    args: None,
                }),
                name: case.name,
                value: case.value,
                case: true,
            })
            .collect();
        (decl, constants)
    }

    /// A declaration of a value with its name and nothing else.
    fn decl_without_members(&self, node: &SyntaxNode) -> Decl {
        Decl {
            kind: DeclKind::Value,
            intrinsic: None,
            name: self.name(node, SyntaxKind::UpperName),
            fields: Vec::new(),
            dimensions: Vec::new(),
            invariants: Vec::new(),
            refines: None,
            cases: Vec::new(),
            sides: Vec::new(),
            sides_refine: false,
            expanded: false,
            instance_of: None,
            instance_args: Vec::new(),
            body: None,
            signatures: Vec::new(),
            constants: Vec::new(),
            type_parameters: Vec::new(),
            has_broken_members: false,
            enumeration: None,
        }
    }

    fn command(&self, node: &SyntaxNode) -> Option<Command> {
        let name = self.name(node, SyntaxKind::LowerName)?;
        let mut command = Command {
            name,
            members: Vec::new(),
            has_broken_members: false,
            effects: None,
        };
        // A command with effects has a parameter list (SPEC.md §7.26).
        if node.children().any(|n| n.kind() == SyntaxKind::ParamList) {
            let params = self.params(node);
            let uses = node
                .children()
                .find(|n| n.kind() == SyntaxKind::Uses)
                .map(|n| self.uses(&n));
            let body = self.statements(node);
            let open = tokens(node)
                .find(|t| t.kind() == SyntaxKind::LeftBrace)
                .map(|t| self.index.span(t.text_range()))?;
            let result = match node.children().find(|n| n.kind() == SyntaxKind::Type) {
                Some(n) => Some(self.type_ref(&n)?),
                None => None,
            };
            let mut ensures = Vec::new();
            let mut broken_rule = false;
            for block in node.children().filter(|n| n.kind() == SyntaxKind::Ensures) {
                for rule in block.children() {
                    let name = self.name(&rule, SyntaxKind::LowerName);
                    let value = rule.children().next().and_then(|n| self.value_expr(&n));
                    match (rule.kind(), name, value) {
                        (SyntaxKind::RequiresRule, Some(name), Some(value)) => {
                            ensures.push((name, value))
                        }
                        _ => broken_rule = true,
                    }
                }
            }
            command.has_broken_members = broken_rule
                || params.is_none()
                || body.is_none()
                || body.as_deref().is_some_and(|b| !Statement::well_formed(b))
                || uses.as_ref().is_some_and(|u| u.names.is_empty())
                || node.children().any(|n| n.kind() == SyntaxKind::Error);
            command.effects = Some(EffectBody {
                params: params.unwrap_or_default(),
                result,
                ensures,
                uses,
                body: body.unwrap_or_default(),
                open,
            });
            return Some(command);
        }
        for child in node.children() {
            match child.kind() {
                SyntaxKind::LetMember | SyntaxKind::CallMember => {
                    match self.command_member(&child) {
                        Some(member) => command.members.push(member),
                        None => command.has_broken_members = true,
                    }
                }
                SyntaxKind::Error => command.has_broken_members = true,
                _ => {}
            }
        }
        Some(command)
    }

    /// `uses { ... }`: its names, each with its line.
    fn uses(&self, node: &SyntaxNode) -> Uses {
        let names: Vec<Name> = node
            .children()
            .filter(|n| n.kind() == SyntaxKind::UsesEntry)
            .filter_map(|n| self.name(&n, SyntaxKind::UpperName))
            .collect();
        let removals = names
            .iter()
            .map(|n| Span {
                start: entia_diagnostics::Position {
                    line: n.span.start.line,
                    column: 1,
                },
                end: entia_diagnostics::Position {
                    line: n.span.end.line + 1,
                    column: 1,
                },
            })
            .collect();
        let close = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::RightBrace)
            .last()
            .map(|t| self.index.span(t.text_range()))
            .unwrap_or_else(|| self.node_span(node));
        Uses {
            names,
            removals,
            close,
        }
    }

    fn effect(&self, node: &SyntaxNode) -> Option<EffectDecl> {
        let word = tokens(node)
            .find(|t| t.kind() == SyntaxKind::LowerName && t.text() == "effect")
            .map(|t| self.index.span(t.text_range()))?;
        let mut supports = Vec::new();
        let mut commit = None;
        let mut has_broken_members = false;
        for child in node.children() {
            match child.kind() {
                SyntaxKind::Supports => {
                    for kind in child.children() {
                        match (kind.kind(), self.name(&kind, SyntaxKind::LowerName)) {
                            (SyntaxKind::SupportsKind, Some(name)) => supports.push(name),
                            _ => has_broken_members = true,
                        }
                    }
                }
                SyntaxKind::Commit => {
                    let first = tokens(&child)
                        .next()
                        .map(|t| self.index.span(t.text_range()));
                    match (commit, first) {
                        (None, Some(span)) => commit = Some(span),
                        _ => has_broken_members = true,
                    }
                }
                SyntaxKind::Error => has_broken_members = true,
                _ => {}
            }
        }
        Some(EffectDecl {
            intrinsic: self.intrinsic(node),
            word,
            name: self.name(node, SyntaxKind::UpperName)?,
            supports,
            commit,
            has_broken_members,
        })
    }

    fn operation(&self, node: &SyntaxNode) -> Option<OperationDecl> {
        let result = match node.children().find(|n| n.kind() == SyntaxKind::Type) {
            Some(n) => Some(self.type_ref(&n)?),
            None => None,
        };
        // `intrinsic`, the kind word when there is one, `operation`.
        let words: Vec<SyntaxToken> = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .take(3)
            .collect();
        let kind = words
            .get(1)
            .and_then(|t| Some((OperationKind::from_word(t.text())?, self.token_name(t).span)));
        Some(OperationDecl {
            intrinsic: self.intrinsic(node)?,
            kind,
            effect: self.name(node, SyntaxKind::UpperName)?,
            // After the words before the effect's name.
            name: self.nth_name(node, if kind.is_some() { 3 } else { 2 })?,
            type_parameters: self.type_parameters(node)?,
            params: self.params(node)?,
            result,
        })
    }

    fn function(&self, node: &SyntaxNode) -> Option<Function> {
        // A header with a syntax error is wrapped whole in an `Error` node
        // (the parameter list is then not a child of the declaration).
        let intrinsic = self.intrinsic(node);
        let operator = tokens(node)
            .filter(|t| !t.kind().is_trivia())
            .nth(usize::from(intrinsic.is_some()))
            .filter(|t| t.kind() == SyntaxKind::LowerName && t.text() == "operator")
            .and_then(|_| tokens(node).find(|t| t.kind() == SyntaxKind::String))
            .map(|t| Name {
                text: unescape(t.text()),
                span: self.index.span(t.text_range()),
            });
        let name = match &operator {
            Some(operator) => operator.clone(),
            None => self.nth_name(node, usize::from(intrinsic.is_some()))?,
        };
        let params = self.params(node)?;
        let result = self.type_ref(&node.children().find(|n| n.kind() == SyntaxKind::Type)?)?;
        let name = match &operator {
            Some(operator) => Name {
                text: operator_file_name(&operator.text, &params),
                span: operator.span,
            },
            None if self.shared.contains(&name.text)
                && self.stem == function_file_name(&name.text, &params) =>
            {
                Name {
                    text: self.stem.to_string(),
                    span: name.span,
                }
            }
            None => name,
        };
        let type_parameters = self.type_parameters(node)?;
        let function = Function {
            name,
            operator,
            intrinsic,
            type_parameters,
            params,
            result,
            result_inferred: false,
            requires: Vec::new(),
            ensures: Vec::new(),
            body: Vec::new(),
            has_broken_members: false,
        };
        self.function_members(node, function)
    }

    fn shape_constant(&self, node: &SyntaxNode) -> Option<ShapeConstant> {
        Some(ShapeConstant {
            owner: self.name(node, SyntaxKind::UpperName)?,
            // After the word `constant`.
            name: self.nth_name(node, 1)?,
            ty: self.type_ref(&node.children().find(|n| n.kind() == SyntaxKind::Type)?)?,
        })
    }

    /// `constant Int.zero := 0` (SPEC.md §7.42.1); `None` when it is
    /// broken.
    fn constant(&self, node: &SyntaxNode) -> Option<ConstantDecl> {
        if node.children().any(|n| n.kind() == SyntaxKind::Error) {
            return None;
        }
        let names: Vec<SyntaxToken> = tokens(node)
            .filter(|t| matches!(t.kind(), SyntaxKind::UpperName | SyntaxKind::LowerName))
            .collect();
        // `constant` (inside the marker), the owner, the name.
        let owner = names.iter().find(|t| t.kind() == SyntaxKind::UpperName)?;
        let name = names
            .iter()
            .find(|t| t.kind() == SyntaxKind::LowerName && t.text() != "constant")?;
        let ty = match node.children().find(|n| n.kind() == SyntaxKind::Type) {
            Some(ty) => Some(self.type_ref(&ty)?),
            None => None,
        };
        let value = node
            .children()
            .filter(|n| !matches!(n.kind(), SyntaxKind::Type | SyntaxKind::Marker))
            .find_map(|n| self.value_expr(&n))?;
        Some(ConstantDecl {
            owner: self.token_name(owner),
            name: self.token_name(name),
            ty,
            value,
            case: false,
        })
    }

    fn shape_signature(&self, node: &SyntaxNode) -> Option<ShapeSignature> {
        let symbol = tokens(node).find(|t| t.kind() == SyntaxKind::String);
        let name = match &symbol {
            Some(symbol) => Name {
                text: unescape(symbol.text()),
                span: self.index.span(symbol.text_range()),
            },
            None => self.name(node, SyntaxKind::LowerName)?,
        };
        let params = self.params(node)?;
        let result = self.type_ref(&node.children().find(|n| n.kind() == SyntaxKind::Type)?)?;
        Some(ShapeSignature {
            operator: symbol.is_some(),
            name,
            params,
            result,
        })
    }

    fn params(&self, node: &SyntaxNode) -> Option<Vec<Param>> {
        node.children()
            .find(|n| n.kind() == SyntaxKind::ParamList)?
            .children()
            .filter(|n| n.kind() == SyntaxKind::Param)
            .map(|n| {
                Some(Param {
                    name: self.name(&n, SyntaxKind::LowerName)?,
                    ty: self.type_ref(&n.children().find(|c| c.kind() == SyntaxKind::Type)?)?,
                })
            })
            .collect()
    }

    /// What a function or value knows of a type parameter while it is
    /// checked for every type: a shape named after it, without fields.
    fn type_parameters_unknown(&self, name: &Name) -> Decl {
        Decl {
            kind: DeclKind::Shape,
            intrinsic: None,
            name: Some(name.clone()),
            fields: Vec::new(),
            dimensions: Vec::new(),
            invariants: Vec::new(),
            refines: None,
            cases: Vec::new(),
            sides: Vec::new(),
            sides_refine: false,
            expanded: false,
            instance_of: None,
            instance_args: Vec::new(),
            body: None,
            signatures: Vec::new(),
            constants: Vec::new(),
            type_parameters: Vec::new(),
            has_broken_members: false,
            enumeration: None,
        }
    }

    /// The names of the type parameters, each with an empty limit.
    fn type_parameters_without_limits(&self, node: &SyntaxNode) -> Vec<TypeParameter> {
        let Some(list) = node
            .children()
            .find(|n| n.kind() == SyntaxKind::TypeParameters)
        else {
            return Vec::new();
        };
        list.children()
            .filter(|n| n.kind() == SyntaxKind::TypeParameter)
            .filter_map(|n| {
                let name = tokens(&n)
                    .find(|t| t.kind() == SyntaxKind::UpperName)
                    .map(|t| self.token_name(&t))?;
                let mut unknown = self.type_parameters_unknown(&name);
                unknown.name = Some(name.clone());
                Some(TypeParameter {
                    unknown,
                    limit: Name {
                        text: String::new(),
                        span: name.span,
                    },
                    name,
                })
            })
            .collect()
    }

    fn type_parameters(&self, node: &SyntaxNode) -> Option<Vec<TypeParameter>> {
        node.children()
            .find(|n| n.kind() == SyntaxKind::TypeParameters)
            .map(|list| {
                list.children()
                    .filter(|n| n.kind() == SyntaxKind::TypeParameter)
                    .map(|n| {
                        let mut names = tokens(&n)
                            .filter(|t| t.kind() == SyntaxKind::UpperName)
                            .map(|t| self.token_name(&t));
                        let name = names.next()?;
                        let limit = names.next()?;
                        Some(TypeParameter {
                            unknown: self.type_parameters_unknown(&name),
                            name,
                            limit,
                        })
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .unwrap_or_else(|| Some(Vec::new()))
    }

    fn function_members(&self, node: &SyntaxNode, mut function: Function) -> Option<Function> {
        for child in node.children() {
            match child.kind() {
                SyntaxKind::Requires | SyntaxKind::Ensures => {
                    for rule in child.children() {
                        let name = self.name(&rule, SyntaxKind::LowerName);
                        let value = rule.children().next().and_then(|n| self.value_expr(&n));
                        match (rule.kind(), name, value) {
                            (SyntaxKind::RequiresRule, Some(name), Some(value))
                                if function.body.is_empty() =>
                            {
                                match child.kind() {
                                    SyntaxKind::Requires => function.requires.push((name, value)),
                                    _ => function.ensures.push((name, value)),
                                }
                            }
                            _ => function.has_broken_members = true,
                        }
                    }
                }
                SyntaxKind::Error => function.has_broken_members = true,
                _ => {}
            }
        }
        match self.statements(node) {
            // The compiler provides the body of an intrinsic (SPEC.md §7.21.2).
            Some(body) if function.intrinsic.is_some() && body.is_empty() => {}
            Some(body) if Statement::well_formed(&body) && Statement::block_returns(&body) => {
                function.body = body
            }
            _ => function.has_broken_members = true,
        }
        Some(function)
    }

    /// The statements among the children of a function, an `if` or an
    /// `else`; `None` when one is broken.
    fn statements(&self, node: &SyntaxNode) -> Option<Vec<Statement>> {
        let mut out = Vec::new();
        for child in node.children() {
            match child.kind() {
                SyntaxKind::FunctionLet | SyntaxKind::FunctionVar => {
                    let var = child.kind() == SyntaxKind::FunctionVar;
                    let mut names: Vec<Name> = tokens(&child)
                        .filter(|t| t.kind() == SyntaxKind::LowerName)
                        // After the word `var`, which is not reserved.
                        .skip(usize::from(var))
                        .map(|t| self.token_name(&t))
                        .collect();
                    let ty = match child.children().find(|n| n.kind() == SyntaxKind::Type) {
                        Some(n) => Some(self.type_ref(&n)?),
                        None => None,
                    };
                    let mut values = child
                        .children()
                        .filter(|n| n.kind() != SyntaxKind::Type)
                        .map(|n| self.value_expr(&n))
                        .collect::<Option<Vec<_>>>()?;
                    if names.len() != values.len() || (ty.is_some() && names.len() != 1) {
                        return None;
                    }
                    out.push(match (names.len(), var) {
                        (1, true) => Statement::Var {
                            name: names.pop()?,
                            ty,
                            value: values.pop()?,
                        },
                        (1, false) => Statement::Let {
                            name: names.pop()?,
                            ty,
                            value: values.pop()?,
                        },
                        _ => Statement::LetMany { names, values, var },
                    })
                }
                SyntaxKind::FunctionAssign => {
                    let mut names: Vec<Name> = tokens(&child)
                        .filter(|t| t.kind() == SyntaxKind::LowerName)
                        .map(|t| self.token_name(&t))
                        .collect();
                    let mut values = child
                        .children()
                        .map(|n| self.value_expr(&n))
                        .collect::<Option<Vec<_>>>()?;
                    if names.len() != values.len() {
                        return None;
                    }
                    out.push(match names.len() {
                        1 => Statement::Assign {
                            name: names.pop()?,
                            value: values.pop()?,
                        },
                        _ => Statement::AssignMany { names, values },
                    })
                }
                SyntaxKind::FunctionFor
                    if child
                        .children()
                        .filter(|n| n.kind() == SyntaxKind::ForBound)
                        .count()
                        == 1 =>
                {
                    // `for each x in list { ... }` (SPEC.md §7.17.2).
                    let bound = child
                        .children()
                        .find(|n| n.kind() == SyntaxKind::ForBound)?;
                    out.push(Statement::ForList {
                        name: self.nth_name(&child, 2)?,
                        list: self.value_expr(&bound.children().next()?)?,
                        invariants: self.loop_invariants(&child)?,
                        body: self.statements(&child)?,
                    });
                }
                SyntaxKind::FunctionFor => {
                    let mut bounds = child
                        .children()
                        .filter(|n| n.kind() == SyntaxKind::ForBound);
                    out.push(Statement::For {
                        // After the words `for each`.
                        name: self.nth_name(&child, 2)?,
                        from: self.value_expr(&bounds.next()?.children().next()?)?,
                        to: self.value_expr(&bounds.next()?.children().next()?)?,
                        invariants: self.loop_invariants(&child)?,
                        body: self.statements(&child)?,
                    })
                }
                SyntaxKind::FunctionResult => match child.children().next() {
                    Some(value) => out.push(Statement::Return(self.value_expr(&value)?)),
                    // `return` alone, in a command with effects (SPEC.md §7.26.4).
                    None => out.push(Statement::Stop(self.node_span(&child))),
                },
                SyntaxKind::FunctionDo => {
                    out.push(Statement::Do(self.value_expr(&child.children().next()?)?));
                }
                SyntaxKind::FunctionDefer => {
                    let span = tokens(&child)
                        .find(|t| t.kind() == SyntaxKind::LowerName && t.text() == "defer")
                        .map(|t| self.index.span(t.text_range()))?;
                    out.push(Statement::Defer {
                        span,
                        call: self.value_expr(&child.children().next()?)?,
                    });
                }
                SyntaxKind::IfMember => out.push(self.function_if(&child)?),
                SyntaxKind::FunctionRepeat => {
                    let span = tokens(&child)
                        .find(|t| t.kind() == SyntaxKind::LowerName && t.text() == "repeat")
                        .map(|t| self.index.span(t.text_range()))?;
                    out.push(Statement::Repeat {
                        span,
                        body: self.statements(&child)?,
                    });
                }
                SyntaxKind::WhenStmt => {
                    let subject = child.children().find(|n| n.kind() == SyntaxKind::IfCond)?;
                    let arms = child
                        .children()
                        .filter(|n| n.kind() == SyntaxKind::WhenArm)
                        .map(|arm| {
                            if let Some(constant) = arm
                                .children()
                                .find(|n| n.kind() == SyntaxKind::ConstantExpr)
                            {
                                let owner = tokens(&constant)
                                    .find(|t| t.kind() == SyntaxKind::UpperName)?;
                                let member = tokens(&constant)
                                    .find(|t| t.kind() == SyntaxKind::LowerName)?;
                                return Some(WhenArm {
                                    case: TypeRef {
                                        name: self.token_name(&owner),
                                        args: None,
                                    },
                                    member: Some(self.token_name(&member)),
                                    body: self.statements(&arm)?,
                                });
                            }
                            if let Some(word) = arm
                                .children_with_tokens()
                                .filter_map(|e| e.into_token())
                                .find(|t| t.kind() == SyntaxKind::LowerName)
                            {
                                return Some(WhenArm {
                                    case: TypeRef {
                                        name: self.token_name(&word),
                                        args: None,
                                    },
                                    member: None,
                                    body: self.statements(&arm)?,
                                });
                            }
                            let case = arm.children().find(|n| n.kind() == SyntaxKind::Type)?;
                            Some(WhenArm {
                                case: self.type_ref(&case)?,
                                member: None,
                                body: self.statements(&arm)?,
                            })
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let span = tokens(&child)
                        .find(|t| t.kind() == SyntaxKind::Keyword && t.text() == "when")
                        .map(|t| self.index.span(t.text_range()))?;
                    out.push(Statement::When {
                        span,
                        subject: self.value_expr(&subject.children().next()?)?,
                        arms,
                    });
                }
                SyntaxKind::Error => return None,
                _ => {}
            }
        }
        Some(out)
    }

    fn function_if(&self, node: &SyntaxNode) -> Option<Statement> {
        let cond = node.children().find(|n| n.kind() == SyntaxKind::IfCond)?;
        let cond = self.value_expr(&cond.children().next()?)?;
        let then = self.statements(node)?;
        let otherwise = match node.children().find(|n| n.kind() == SyntaxKind::ElseClause) {
            None => None,
            Some(clause) => Some(
                // `else if ...` has no braces of its own.
                match clause
                    .children_with_tokens()
                    .any(|e| e.kind() == SyntaxKind::LeftBrace)
                {
                    true => self.statements(&clause)?,
                    false => vec![
                        self.function_if(
                            &clause
                                .children()
                                .find(|n| n.kind() == SyntaxKind::IfMember)?,
                        )?,
                    ],
                },
            ),
        };
        Some(Statement::If {
            cond,
            then,
            otherwise,
        })
    }

    fn field_values(&self, node: &SyntaxNode) -> Option<Vec<(Name, ValueExpr)>> {
        node.children()
            .filter(|n| n.kind() == SyntaxKind::FieldValue)
            .map(|n| {
                Some((
                    self.field_name(&n)?,
                    self.value_expr(&n.children().next()?)?,
                ))
            })
            .collect()
    }

    /// A string literal: its text, or with names inside its texts and
    /// names in order (SPEC.md §7.30).
    fn text_literal(&self, token: &SyntaxToken) -> ValueExprKind {
        let text = token.text();
        let names = names_in_text(text);
        if names.is_empty() {
            return ValueExprKind::String(unescape(text));
        }
        let at = |from: usize, to: usize| {
            let start = token.text_range().start();
            let offset = |n: usize| start + rowan::TextSize::from(n as u32);
            self.index
                .span(rowan::TextRange::new(offset(from), offset(to)))
        };
        let close = text.len().saturating_sub(1).max(1);
        let mut parts = Vec::new();
        let mut from = 1;
        for (open, end) in names {
            if open > from {
                parts.push(ValueExpr {
                    kind: ValueExprKind::String(unescape_inner(&text[from..open])),
                    span: at(from, open),
                });
            }
            let name_end = end.saturating_sub(1).max(open + 1);
            parts.push(ValueExpr {
                kind: ValueExprKind::Name(text[open + 1..name_end].to_string()),
                span: at(open + 1, name_end),
            });
            from = end;
        }
        if close > from {
            parts.push(ValueExpr {
                kind: ValueExprKind::String(unescape_inner(&text[from..close])),
                span: at(from, close),
            });
        }
        ValueExprKind::Template(parts)
    }

    fn value_expr(&self, node: &SyntaxNode) -> Option<ValueExpr> {
        let span = self.node_span(node);
        let token = || tokens(node).find(|t| !t.kind().is_trivia());
        let exprs = || {
            node.children()
                .filter(|n| n.kind() != SyntaxKind::FieldValue)
                .map(|n| self.value_expr(&n))
                .collect::<Option<Vec<_>>>()
        };
        let kind = match node.kind() {
            SyntaxKind::ValueLiteral => {
                let token = token()?;
                match token.kind() {
                    SyntaxKind::Integer => ValueExprKind::Integer(token.text().replace('_', "")),
                    SyntaxKind::Decimal => ValueExprKind::Decimal(token.text().replace('_', "")),
                    SyntaxKind::String => self.text_literal(&token),
                    _ => ValueExprKind::Bool(token.text() == "true"),
                }
            }
            SyntaxKind::NameExpr => {
                let token = token()?;
                if token.text() == "none" {
                    ValueExprKind::None
                } else {
                    ValueExprKind::Name(token.text().to_string())
                }
            }
            SyntaxKind::CallExpr => ValueExprKind::Call {
                name: self.name(node, SyntaxKind::LowerName)?,
                args: exprs()?,
                close: tokens(node)
                    .filter(|t| t.kind() == SyntaxKind::RightParen)
                    .last()
                    .map(|t| self.index.span(t.text_range()))?,
            },
            // `value |> name(args)` is the call `name(value, args)` (SPEC.md
            // §7.38).
            SyntaxKind::PipeExpr => {
                let mut parts = exprs()?.into_iter();
                let first = parts.next()?;
                let call = parts.next()?;
                let ValueExprKind::Call {
                    name,
                    mut args,
                    close,
                } = call.kind
                else {
                    return None;
                };
                args.insert(0, first);
                ValueExprKind::Call { name, args, close }
            }
            SyntaxKind::ConstantExpr => ValueExprKind::Constant {
                owner: self.name(node, SyntaxKind::UpperName)?,
                name: self.name(node, SyntaxKind::LowerName)?,
            },
            SyntaxKind::OperationCallExpr => ValueExprKind::Operation {
                effect: self.name(node, SyntaxKind::UpperName)?,
                name: self.name(node, SyntaxKind::LowerName)?,
                args: exprs()?,
                close: tokens(node)
                    .filter(|t| t.kind() == SyntaxKind::RightParen)
                    .last()
                    .map(|t| self.index.span(t.text_range()))?,
            },
            SyntaxKind::ActionCallExpr => {
                let mut names = tokens(node).filter(|t| t.kind() == SyntaxKind::LowerName);
                let mut name = || {
                    let token = names.next()?;
                    Some(Name {
                        text: token.text().to_string(),
                        span: self.index.span(token.text_range()),
                    })
                };
                ValueExprKind::ActionCall {
                    target: name()?,
                    name: name()?,
                    args: exprs()?,
                    close: tokens(node)
                        .filter(|t| t.kind() == SyntaxKind::RightParen)
                        .last()
                        .map(|t| self.index.span(t.text_range()))?,
                }
            }
            SyntaxKind::RecordExpr => ValueExprKind::Record {
                name: self.name(node, SyntaxKind::UpperName)?,
                args: node
                    .children()
                    .find(|n| n.kind() == SyntaxKind::TypeArgs)
                    .map(|args| {
                        args.children()
                            .filter(|n| n.kind() == SyntaxKind::Type)
                            .filter_map(|n| self.type_ref(&n))
                            .collect()
                    }),
                fields: self.field_values(node)?,
            },
            SyntaxKind::WithExpr => ValueExprKind::With {
                base: Box::new(exprs()?.into_iter().next()?),
                fields: self.field_values(node)?,
            },
            SyntaxKind::FieldExpr => ValueExprKind::Field {
                of: Box::new(exprs()?.into_iter().next()?),
                field: self.field_name(node)?,
            },
            SyntaxKind::FieldCallExpr => {
                let mut parts = exprs()?.into_iter();
                ValueExprKind::FieldCall {
                    of: Box::new(parts.next()?),
                    field: self.field_name(node)?,
                    args: parts.collect(),
                    close: tokens(node)
                        .filter(|t| t.kind() == SyntaxKind::RightParen)
                        .last()
                        .map(|t| self.index.span(t.text_range()))?,
                }
            }
            SyntaxKind::ListExpr => ValueExprKind::List(exprs()?),
            SyntaxKind::GroupExpr => ValueExprKind::Group(Box::new(exprs()?.into_iter().next()?)),
            SyntaxKind::LambdaExpr => ValueExprKind::Lambda {
                params: node
                    .children()
                    .filter(|n| n.kind() == SyntaxKind::LambdaParam)
                    .map(|n| {
                        let ty = match n.children().find(|c| c.kind() == SyntaxKind::Type) {
                            Some(ty) => Some(self.type_ref(&ty)?),
                            None => None,
                        };
                        Some((self.name(&n, SyntaxKind::LowerName)?, ty))
                    })
                    .collect::<Option<Vec<_>>>()?,
                arrow: tokens(node)
                    .find(|t| t.kind() == SyntaxKind::FatArrow)
                    .map(|t| self.index.span(t.text_range()))?,
                body: Box::new(
                    node.children()
                        .filter(|n| n.kind() != SyntaxKind::LambdaParam)
                        .map(|n| self.value_expr(&n))
                        .next()??,
                ),
            },
            SyntaxKind::IsNoneExpr => ValueExprKind::IsNone(Box::new(exprs()?.into_iter().next()?)),
            SyntaxKind::IsStatesExpr => ValueExprKind::IsStates {
                of: Box::new(
                    self.value_expr(&node.children().find(|n| n.kind() != SyntaxKind::StateSet)?)?,
                ),
                states: self
                    .state_set(&node.children().find(|n| n.kind() == SyntaxKind::StateSet)?),
            },
            SyntaxKind::ElseExpr => {
                let mut parts = exprs()?.into_iter();
                let of = Box::new(parts.next()?);
                let otherwise = Box::new(parts.next()?);
                ValueExprKind::Else { of, otherwise }
            }
            SyntaxKind::UnaryExpr => {
                let token = token()?;
                ValueExprKind::Unary {
                    op: if token.kind() == SyntaxKind::Minus {
                        UnaryOp::Neg
                    } else {
                        UnaryOp::Not
                    },
                    op_span: self.index.span(token.text_range()),
                    of: Box::new(exprs()?.into_iter().next()?),
                }
            }
            SyntaxKind::BinaryExpr => {
                let token = token()?;
                let op = match (token.kind(), token.text()) {
                    (SyntaxKind::Keyword, "implies") => BinaryOp::Implies,
                    (SyntaxKind::Keyword, "or") => BinaryOp::Or,
                    (SyntaxKind::Keyword, "and") => BinaryOp::And,
                    (SyntaxKind::Equals, _) => BinaryOp::Equal,
                    (SyntaxKind::NotEquals, _) => BinaryOp::NotEqual,
                    (SyntaxKind::LeftAngle, _) => BinaryOp::Less,
                    (SyntaxKind::LessEquals, _) => BinaryOp::LessEqual,
                    (SyntaxKind::RightAngle, _) => BinaryOp::Greater,
                    (SyntaxKind::GreaterEquals, _) => BinaryOp::GreaterEqual,
                    (SyntaxKind::Plus, _) => BinaryOp::Add,
                    (SyntaxKind::Minus, _) => BinaryOp::Sub,
                    (SyntaxKind::Star, _) => BinaryOp::Mul,
                    _ => return None,
                };
                let mut operands = exprs()?.into_iter();
                ValueExprKind::Binary {
                    op,
                    op_span: self.index.span(token.text_range()),
                    left: Box::new(operands.next()?),
                    right: Box::new(operands.next()?),
                }
            }
            _ => return None,
        };
        Some(ValueExpr { kind, span })
    }

    fn command_member(&self, node: &SyntaxNode) -> Option<CommandMember> {
        if node.descendants().any(|n| n.kind() == SyntaxKind::Error) {
            return None;
        }
        let lower = self.lower_names(node);
        let args = node
            .children()
            .find(|n| n.kind() == SyntaxKind::ArgList)?
            .children()
            .map(|n| self.literal(&n))
            .collect::<Option<Vec<_>>>()?;
        let span = self.node_span(node);
        match (node.kind(), lower.as_slice()) {
            (SyntaxKind::LetMember, [binding, action]) => Some(CommandMember {
                binding: Some(binding.clone()),
                target: self.name(node, SyntaxKind::UpperName)?,
                action: action.clone(),
                args,
                span,
            }),
            (SyntaxKind::CallMember, [target, action]) => Some(CommandMember {
                binding: None,
                target: target.clone(),
                action: action.clone(),
                args,
                span,
            }),
            _ => None,
        }
    }

    fn literal(&self, node: &SyntaxNode) -> Option<Literal> {
        let span = self.node_span(node);
        let kind = match node.kind() {
            SyntaxKind::Literal => {
                let token = tokens(node).find(|t| !t.kind().is_trivia())?;
                match token.kind() {
                    SyntaxKind::Integer => LiteralKind::Integer(token.text().replace('_', "")),
                    SyntaxKind::Decimal => LiteralKind::Decimal(token.text().replace('_', "")),
                    SyntaxKind::String => LiteralKind::String(unescape(token.text())),
                    SyntaxKind::Keyword => LiteralKind::Bool(token.text() == "true"),
                    _ if token.text() == "none" => LiteralKind::None,
                    _ => LiteralKind::Name(token.text().to_string()),
                }
            }
            SyntaxKind::ListLiteral => LiteralKind::List(
                node.children()
                    .map(|n| self.literal(&n))
                    .collect::<Option<Vec<_>>>()?,
            ),
            SyntaxKind::ConstructLiteral => LiteralKind::Construct {
                ty: self.name(node, SyntaxKind::UpperName)?,
                name: self.name(node, SyntaxKind::LowerName)?,
                args: node
                    .children()
                    .find(|n| n.kind() == SyntaxKind::ArgList)?
                    .children()
                    .map(|n| self.literal(&n))
                    .collect::<Option<Vec<_>>>()?,
            },
            SyntaxKind::RecordLiteral => LiteralKind::Record {
                name: self.name(node, SyntaxKind::UpperName)?,
                fields: node
                    .children()
                    .filter(|n| n.kind() == SyntaxKind::RecordField)
                    .map(|n| {
                        Some((
                            self.name(&n, SyntaxKind::LowerName)?,
                            self.literal(&n.children().next()?)?,
                        ))
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
            _ => return None,
        };
        Some(Literal { kind, span })
    }

    fn action(&self, node: &SyntaxNode) -> Option<Action> {
        if node.children().any(|n| n.kind() == SyntaxKind::Error)
            && !node.children().any(|n| n.kind() == SyntaxKind::ParamList)
        {
            return None;
        }
        let aggregate = self.name(node, SyntaxKind::UpperName)?;
        let name = self.name(node, SyntaxKind::LowerName)?;
        let params = node
            .children()
            .find(|n| n.kind() == SyntaxKind::ParamList)?
            .children()
            .filter(|n| n.kind() == SyntaxKind::Param)
            .map(|n| {
                Some(Param {
                    name: self.name(&n, SyntaxKind::LowerName)?,
                    ty: self.type_ref(&n.children().find(|c| c.kind() == SyntaxKind::Type)?)?,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let kind = match node.kind() {
            SyntaxKind::ConstructorDecl => ActionKind::New,
            SyntaxKind::DeletionDecl => ActionKind::Delete,
            _ => ActionKind::Change,
        };
        // The `requires` rules, as written (SPEC.md §7.7).
        let mut requires = Vec::new();
        for block in node.children().filter(|n| n.kind() == SyntaxKind::Requires) {
            for rule in block.children() {
                match rule.kind() {
                    SyntaxKind::RequiresRule => match self.invariant(&rule) {
                        Some(rule) => requires.push(rule),
                        None => self.broken.set(true),
                    },
                    SyntaxKind::Error => self.broken.set(true),
                    _ => {}
                }
            }
        }
        let private = node
            .children()
            .find(|n| n.kind() == SyntaxKind::PrivateMarker)
            .map(|n| self.index.span(n.text_range()));
        let params_end = node
            .children()
            .find(|n| n.kind() == SyntaxKind::ParamList)
            .map(|n| self.index.position(n.text_range().end()))?;
        let broken_rules = self.broken.get();
        self.broken.set(false);
        let mut action = Action {
            returned: None,
            wrapper: None,
            requires,
            computed_inits: Vec::new(),
            dotted: Span {
                start: aggregate.span.start,
                end: name.span.end,
            },
            aggregate,
            name,
            private,
            params,
            kind,
            params_end,
            body: Vec::new(),
            inits: Vec::new(),
            starts: Vec::new(),
            has_broken_members: false,
            branches: None,
            others: Vec::new(),
        };
        if kind == ActionKind::Change {
            action.body = self.stmts(node);
            read_conditions(&mut action.body, &[], None, &Lets::new());
            // A name that is not a parameter is a let or a field: the value
            // is an expression (SPEC.md §7.12.11).
            let params: Vec<String> = action.params.iter().map(|p| p.name.text.clone()).collect();
            name_values(&mut action.body, &params);
        }
        // A constructor's `let`s, `if`s and returns (SPEC.md §7.25.1,
        // §7.57).
        let mut returns: Vec<SyntaxNode> = Vec::new();
        if kind == ActionKind::New {
            let mut lets = Vec::new();
            let tree = self.ctor_block(node, &mut lets, &mut returns);
            action.body = lets;
            if tree.iter().any(|s| matches!(s, CtorStmt::If { .. })) {
                action.branches = Some(tree);
            } else {
                returns.truncate(1);
            }
        }
        if broken_rules {
            self.broken.set(true);
        }
        // A constructor's fields and start states are in its returns.
        // With `if`, an option parameter is an expression: a test on the
        // way to a return can tell that it holds something (SPEC.md
        // §7.57.1, §7.27.4).
        let params: Vec<String> = action
            .params
            .iter()
            .filter(|p| action.branches.is_none() || p.ty.name.text != "Option")
            .map(|p| p.name.text.clone())
            .collect();
        let mut made = returns.iter().map(|r| self.ctor_return(r, &params));
        if let Some(first) = made.next() {
            action.returned = first.returned;
            action.wrapper = first.wrapper;
            action.inits = first.inits;
            action.computed_inits = first.computed_inits;
            action.starts = first.starts;
        }
        action.others = made.collect();
        action.has_broken_members = self.broken.get();
        Some(action)
    }

    /// The statements of a block of a constructor (SPEC.md §7.25.1,
    /// §7.57): its `let`s go to `lets` and its `return` nodes to
    /// `returns`, in source order.
    fn ctor_block(
        &self,
        node: &SyntaxNode,
        lets: &mut Vec<Stmt>,
        returns: &mut Vec<SyntaxNode>,
    ) -> Vec<CtorStmt> {
        let mut out = Vec::new();
        for child in node.children() {
            match child.kind() {
                SyntaxKind::FunctionLet => match self.ctor_let(&child) {
                    Some(stmt) => {
                        out.push(CtorStmt::Let(lets.len()));
                        lets.push(stmt);
                    }
                    None => self.broken.set(true),
                },
                SyntaxKind::Error | SyntaxKind::UnsupportedClause => self.broken.set(true),
                SyntaxKind::IfMember => match self.ctor_if(&child, lets, returns) {
                    Some(stmt) => out.push(stmt),
                    None => self.broken.set(true),
                },
                SyntaxKind::ConstructorReturn => {
                    out.push(CtorStmt::Return {
                        index: returns.len(),
                        span: self.node_span(&child),
                    });
                    returns.push(child);
                }
                _ => {}
            }
        }
        out
    }

    fn ctor_if(
        &self,
        node: &SyntaxNode,
        lets: &mut Vec<Stmt>,
        returns: &mut Vec<SyntaxNode>,
    ) -> Option<CtorStmt> {
        let cond = node.children().find(|n| n.kind() == SyntaxKind::IfCond)?;
        let cond = self.value_expr(&cond.children().next()?)?;
        let span = tokens(node)
            .find(|t| t.kind() == SyntaxKind::LowerName && t.text() == "if")
            .map(|t| self.index.span(t.text_range()))?;
        let then = self.ctor_block(node, lets, returns);
        let otherwise = match node.children().find(|n| n.kind() == SyntaxKind::ElseClause) {
            None => Vec::new(),
            // `else if ...` has no braces of its own.
            Some(clause) => match clause
                .children_with_tokens()
                .any(|e| e.kind() == SyntaxKind::LeftBrace)
            {
                true => self.ctor_block(&clause, lets, returns),
                false => vec![
                    self.ctor_if(
                        &clause
                            .children()
                            .find(|n| n.kind() == SyntaxKind::IfMember)?,
                        lets,
                        returns,
                    )?,
                ],
            },
        };
        Some(CtorStmt::If {
            cond,
            span,
            then,
            otherwise,
        })
    }

    /// A `let` of a constructor, as `stmts` reads it.
    fn ctor_let(&self, child: &SyntaxNode) -> Option<Stmt> {
        let names: Vec<Name> = tokens(child)
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .map(|t| self.token_name(&t))
            .collect();
        let ty = match child.children().find(|n| n.kind() == SyntaxKind::Type) {
            Some(n) => Some(self.type_ref(&n)?),
            None => None,
        };
        let values: Vec<SyntaxNode> = child
            .children()
            .filter(|n| n.kind() != SyntaxKind::Type)
            .collect();
        match (names.as_slice(), values.as_slice()) {
            ([name], [value]) => Some(Stmt {
                kind: StmtKind::Let {
                    name: name.clone(),
                    ty,
                    value: self.value_expr(value)?,
                },
                span: self.node_span_without_comma(child),
            }),
            _ => None,
        }
    }

    /// One `return Type { ... }` of a constructor (SPEC.md §7.25.1): its
    /// type, fields and start states. A name that is not a parameter is a
    /// let or another value: the value is an expression.
    fn ctor_return(&self, node: &SyntaxNode, params: &[String]) -> Return {
        // `return Order {` or `return Unidentified<Order> {`: the upper
        // names written directly in the `return`.
        let wrapped = tokens(node).any(|t| t.kind() == SyntaxKind::LeftAngle);
        let upper: Vec<Name> = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::UpperName)
            .take(if wrapped { 2 } else { 1 })
            .map(|t| self.token_name(&t))
            .collect();
        let (wrapper, returned) = match upper.as_slice() {
            [wrapper, returned] => (Some(wrapper.clone()), Some(returned.clone())),
            [returned] => (None, Some(returned.clone())),
            _ => (None, None),
        };
        let mut out = Return {
            returned,
            wrapper,
            inits: Vec::new(),
            computed_inits: Vec::new(),
            starts: Vec::new(),
        };
        for child in node.children() {
            match child.kind() {
                SyntaxKind::FieldInit => out.inits.extend(self.field_init(&child)),
                SyntaxKind::ComputedInit => match self.computed_init(&child) {
                    Some(init) => out.computed_inits.push(init),
                    None => self.broken.set(true),
                },
                SyntaxKind::StartState => {
                    let (supplies, computed, broken) = self.supplies(&child);
                    out.starts.extend((|| {
                        Some(StartState {
                            dimension: self.name(&child, SyntaxKind::LowerName)?,
                            state: self.name(&child, SyntaxKind::UpperName)?,
                            supplies,
                            computed,
                            has_broken_supplies: broken,
                        })
                    })());
                }
                SyntaxKind::Error | SyntaxKind::UnsupportedClause => self.broken.set(true),
                _ => {}
            }
        }
        let named = |init: &FieldInit| !params.contains(&init.param.text);
        let expr = |init: FieldInit| ComputedInit {
            value: ValueExpr {
                kind: match init.param.text.as_str() {
                    "none" => ValueExprKind::None,
                    name => ValueExprKind::Name(name.to_string()),
                },
                span: init.param.span,
            },
            field: init.field,
        };
        let (named_inits, inits): (Vec<FieldInit>, Vec<FieldInit>) =
            std::mem::take(&mut out.inits).into_iter().partition(named);
        out.inits = inits;
        out.computed_inits.extend(named_inits.into_iter().map(expr));
        for start in &mut out.starts {
            let (named_supplies, supplies): (Vec<FieldInit>, Vec<FieldInit>) =
                std::mem::take(&mut start.supplies)
                    .into_iter()
                    .partition(named);
            start.supplies = supplies;
            start.computed.extend(named_supplies.into_iter().map(expr));
        }
        out
    }

    /// From the first significant token of a node to its last.
    fn node_span(&self, node: &SyntaxNode) -> Span {
        let mut significant = node
            .descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| !t.kind().is_trivia());
        let first = significant.next();
        let last = significant.last().or_else(|| first.clone());
        match (first, last) {
            (Some(first), Some(last)) => Span {
                start: self.index.span(first.text_range()).start,
                end: self.index.span(last.text_range()).end,
            },
            _ => self.index.span(node.text_range()),
        }
    }

    fn mv(&self, node: &SyntaxNode) -> Option<Move> {
        let names: Vec<SyntaxToken> = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::UpperName)
            .collect();
        let (supplies, computed, broken) = self.supplies(node);
        Some(Move {
            dimension: self.name(node, SyntaxKind::LowerName)?,
            sources: self.state_set(&node.children().find(|n| n.kind() == SyntaxKind::StateSet)?),
            target: self.token_name(names.last()?),
            supplies,
            computed,
            has_broken_supplies: broken,
        })
    }

    /// The change after `lines[key].` or `line.`.
    fn line_change(&self, node: &SyntaxNode) -> Option<LineChange> {
        let child = node.children().find(|n| {
            matches!(
                n.kind(),
                SyntaxKind::Move
                    | SyntaxKind::Assign
                    | SyntaxKind::ComputedAssign
                    | SyntaxKind::ListEdit
                    | SyntaxKind::NestedLine
                    | SyntaxKind::NestedDrop
            )
        })?;
        match child.kind() {
            SyntaxKind::NestedLine => {
                let names = self.lower_names(&child);
                Some(LineChange::Nested {
                    list: names.first()?.clone(),
                    key: names.get(1)?.clone(),
                    change: Box::new(self.line_change(&child)?),
                })
            }
            SyntaxKind::NestedDrop => match self.lower_names(&child).as_slice() {
                [list, key, name] => Some(LineChange::Drop {
                    list: list.clone(),
                    key: key.clone(),
                    name: name.clone(),
                }),
                _ => None,
            },
            SyntaxKind::Move => Some(LineChange::Move(self.mv(&child)?)),
            SyntaxKind::ComputedAssign => Some(LineChange::Compute {
                field: self.lower_names(&child).first()?.clone(),
                value: self.value_expr(&child.children().next()?)?,
            }),
            SyntaxKind::ListEdit => match self.lower_names(&child).as_slice() {
                [field, operation, param] => Some(LineChange::List {
                    field: field.clone(),
                    operation: operation.clone(),
                    param: param.clone(),
                }),
                _ => None,
            },
            _ => match self.lower_names(&child).as_slice() {
                [field, param] => Some(LineChange::Assign {
                    field: field.clone(),
                    param: param.clone(),
                }),
                _ => None,
            },
        }
    }

    /// The body members that are children of `node`, in order. A member
    /// that cannot be lowered marks the action as broken.
    fn stmts(&self, node: &SyntaxNode) -> Vec<Stmt> {
        let mut out = Vec::new();
        for child in node.children() {
            let kind = match child.kind() {
                SyntaxKind::Move => self.mv(&child).map(StmtKind::Move),
                SyntaxKind::Call => {
                    let names: Vec<Name> = self.lower_names(&child);
                    names.split_first().map(|(name, args)| {
                        StmtKind::Call(Call {
                            name: name.clone(),
                            args: args.to_vec(),
                            span: self.node_span_without_comma(&child),
                        })
                    })
                }
                SyntaxKind::FunctionLet => (|| {
                    let names: Vec<Name> = tokens(&child)
                        .filter(|t| t.kind() == SyntaxKind::LowerName)
                        .map(|t| self.token_name(&t))
                        .collect();
                    let ty = match child.children().find(|n| n.kind() == SyntaxKind::Type) {
                        Some(n) => Some(self.type_ref(&n)?),
                        None => None,
                    };
                    let values: Vec<SyntaxNode> = child
                        .children()
                        .filter(|n| n.kind() != SyntaxKind::Type)
                        .collect();
                    match (names.as_slice(), values.as_slice()) {
                        ([name], [value]) => Some(StmtKind::Let {
                            name: name.clone(),
                            ty,
                            value: self.value_expr(value)?,
                        }),
                        _ => None,
                    }
                })(),
                SyntaxKind::ComputedAssign => (|| {
                    Some(StmtKind::Edit(FieldEdit::Compute {
                        field: self.name(&child, SyntaxKind::LowerName)?,
                        value: self.value_expr(&child.children().next()?)?,
                    }))
                })(),
                SyntaxKind::Assign => match self.lower_names(&child).as_slice() {
                    [field, param] => Some(StmtKind::Edit(FieldEdit::Assign {
                        field: field.clone(),
                        param: param.clone(),
                    })),
                    _ => None,
                },
                SyntaxKind::ListEdit => match self.lower_names(&child).as_slice() {
                    [field, operation, param] => Some(StmtKind::Edit(FieldEdit::List {
                        field: field.clone(),
                        operation: operation.clone(),
                        param: param.clone(),
                        deletion: None,
                    })),
                    _ => None,
                },
                // `lines[key].drop()` removes the entity (SPEC.md §7.25.2).
                SyntaxKind::DropMember => match self.lower_names(&child).as_slice() {
                    [list, key, name] => Some(StmtKind::Edit(FieldEdit::List {
                        field: list.clone(),
                        operation: Name {
                            text: "remove".to_string(),
                            span: name.span,
                        },
                        param: key.clone(),
                        deletion: Some(DeletionUse {
                            list: list.clone(),
                            name: name.clone(),
                        }),
                    })),
                    _ => None,
                },
                SyntaxKind::LineMember => (|| {
                    let names = self.lower_names(&child);
                    Some(StmtKind::Line {
                        list: names.first()?.clone(),
                        key: names.get(1)?.clone(),
                        change: self.line_change(&child)?,
                    })
                })(),
                SyntaxKind::EachMember => (|| {
                    Some(StmtKind::Each {
                        line: self.name(&child, SyntaxKind::LowerName)?,
                        change: self.line_change(&child)?,
                    })
                })(),
                SyntaxKind::ForEach => (|| {
                    // `for each line in lines`: `for` and `each` are names too.
                    let names = self.lower_names(&child);
                    // `where c` is an `if c` around the members (SPEC.md
                    // §7.14.4).
                    let filter = match child.children().find(|n| n.kind() == SyntaxKind::Where) {
                        Some(w) => Some(self.value_expr(&w.children().next()?)?),
                        None => None,
                    };
                    let (owner, list) = match names.get(4) {
                        Some(list) if names.len() == 5 => (Some(names.get(3)?.clone()), list),
                        _ => (None, names.get(3)?),
                    };
                    let line = names.get(2)?.clone();
                    let body = match filter {
                        Some(cond) => {
                            let span = cond.span;
                            vec![Stmt {
                                kind: StmtKind::If(If::new(cond, self.stmts(&child), Vec::new())),
                                span,
                            }]
                        }
                        None => self.stmts(&child),
                    };
                    Some(StmtKind::ForEach(ForEach {
                        line,
                        owner,
                        list: list.clone(),
                        body,
                    }))
                })(),
                SyntaxKind::IfMember => self.if_stmt(&child).map(StmtKind::If),
                SyntaxKind::Error => {
                    self.broken.set(true);
                    continue;
                }
                _ => continue,
            };
            match kind {
                Some(kind) => out.push(Stmt {
                    kind,
                    span: self.node_span_without_comma(&child),
                }),
                None => self.broken.set(true),
            }
        }
        out
    }

    fn if_stmt(&self, node: &SyntaxNode) -> Option<If> {
        let cond = node.children().find(|n| n.kind() == SyntaxKind::IfCond)?;
        let written = self.value_expr(&cond.children().next()?)?;
        let otherwise = match node.children().find(|n| n.kind() == SyntaxKind::ElseClause) {
            Some(clause) => self.stmts(&clause),
            None => Vec::new(),
        };
        Some(If::new(written, self.stmts(node), otherwise))
    }

    /// A member's span without its trailing comma.
    fn node_span_without_comma(&self, node: &SyntaxNode) -> Span {
        let mut span = self.node_span(node);
        let last = node
            .children_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| !t.kind().is_trivia())
            .last();
        if let Some(comma) = last.filter(|t| t.kind() == SyntaxKind::Comma) {
            let before = node
                .descendants_with_tokens()
                .filter_map(|e| e.into_token())
                .filter(|t| !t.kind().is_trivia())
                .take_while(|t| t.text_range() != comma.text_range())
                .last();
            if let Some(before) = before {
                span.end = self.index.span(before.text_range()).end;
            }
        }
        span
    }

    fn lower_names(&self, node: &SyntaxNode) -> Vec<Name> {
        tokens(node)
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .map(|t| self.token_name(&t))
            .collect()
    }

    fn field_init(&self, node: &SyntaxNode) -> Option<FieldInit> {
        match self.lower_names(node).as_slice() {
            [field, param] => Some(FieldInit {
                field: field.clone(),
                param: param.clone(),
            }),
            _ => None,
        }
    }

    /// The supplied fields of a move or start state, and whether one broke.
    fn supplies(&self, node: &SyntaxNode) -> (Vec<FieldInit>, Vec<ComputedInit>, bool) {
        let Some(supplies) = node.children().find(|n| n.kind() == SyntaxKind::Supplies) else {
            return (Vec::new(), Vec::new(), false);
        };
        let mut out = Vec::new();
        let mut computed = Vec::new();
        let mut broken = false;
        for child in supplies.children() {
            match child.kind() {
                SyntaxKind::FieldInit => out.extend(self.field_init(&child)),
                SyntaxKind::ComputedInit => match self.computed_init(&child) {
                    Some(init) => computed.push(init),
                    None => broken = true,
                },
                SyntaxKind::Error => broken = true,
                _ => {}
            }
        }
        (out, computed, broken)
    }

    /// `field := expression`.
    fn computed_init(&self, node: &SyntaxNode) -> Option<ComputedInit> {
        Some(ComputedInit {
            field: self.name(node, SyntaxKind::LowerName)?,
            value: self.value_expr(&node.children().next()?)?,
        })
    }

    fn field(&self, node: &SyntaxNode) -> Option<Field> {
        // `identity` is a lowerName before the field's name.
        let lower: Vec<SyntaxToken> = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::LowerName)
            .collect();
        let (generated, identity, name) = match lower.as_slice() {
            [first, marker, name, ..]
                if first.text() == "generated" && marker.text() == "identity" =>
            {
                (
                    Some(self.index.span(first.text_range())),
                    Some(self.index.span(marker.text_range())),
                    self.token_name(name),
                )
            }
            [marker, name, ..] if marker.text() == "identity" => (
                None,
                Some(self.index.span(marker.text_range())),
                self.token_name(name),
            ),
            [name, ..] => (None, None, self.token_name(name)),
            [] => return None,
        };
        Some(Field {
            name,
            ty: self.type_ref(&node.children().find(|n| n.kind() == SyntaxKind::Type)?)?,
            identity,
            generated,
        })
    }

    fn type_ref(&self, node: &SyntaxNode) -> Option<TypeRef> {
        let args = node
            .children()
            .find(|n| n.kind() == SyntaxKind::TypeArgs)
            .map(|args| {
                args.children()
                    .filter(|n| n.kind() == SyntaxKind::Type)
                    .filter_map(|n| self.type_ref(&n))
                    .collect()
            });
        // `function(Item): Bool` (SPEC.md §7.39.1): named `function`, with
        // the types of the parameters and then the result as arguments.
        if let Some(word) = tokens(node).find(|t| !t.kind().is_trivia())
            && word.kind() == SyntaxKind::Keyword
        {
            return Some(TypeRef {
                name: self.token_name(&word),
                args: Some(
                    node.children()
                        .filter(|n| n.kind() == SyntaxKind::Type)
                        .map(|n| self.type_ref(&n))
                        .collect::<Option<Vec<_>>>()?,
                ),
            });
        }
        Some(TypeRef {
            name: self.name(node, SyntaxKind::UpperName)?,
            args,
        })
    }

    fn dimension(&self, node: &SyntaxNode) -> Option<Dimension> {
        Some(self.states(node, self.name(node, SyntaxKind::LowerName)?))
    }

    /// The states that are children of `node`, as a dimension `name`.
    fn states(&self, node: &SyntaxNode, name: Name) -> Dimension {
        let mut dimension = Dimension {
            name,
            states: Vec::new(),
            has_broken_states: false,
            from: None,
            transitions: None,
        };
        for child in node.children() {
            match child.kind() {
                SyntaxKind::Transitions => {
                    let list = dimension.transitions.get_or_insert_with(Vec::new);
                    for t in child
                        .children()
                        .filter(|n| n.kind() == SyntaxKind::Transition)
                    {
                        let Some(set) = t.children().find(|n| n.kind() == SyntaxKind::StateSet)
                        else {
                            continue;
                        };
                        let sources = self.state_set(&set);
                        let target = tokens(&t)
                            .filter(|k| k.kind() == SyntaxKind::UpperName)
                            .last()
                            .map(|k| self.token_name(&k));
                        if let Some(target) = target.filter(|_| !sources.is_empty()) {
                            list.push(Transition { sources, target });
                        }
                    }
                }
                SyntaxKind::StateCase => {
                    if let Some(name) = self.name(&child, SyntaxKind::UpperName) {
                        let fields = child
                            .children()
                            .filter(|n| n.kind() == SyntaxKind::Field)
                            .filter_map(|n| self.field(&n))
                            .collect();
                        let start = self
                            .name(&child, SyntaxKind::LowerName)
                            .filter(|n| n.text == "start")
                            .map(|n| n.span);
                        dimension.states.push(StateCase {
                            name,
                            fields,
                            start,
                        });
                    }
                }
                SyntaxKind::Error => dimension.has_broken_states = true,
                _ => {}
            }
        }
        dimension
    }

    fn state_set(&self, node: &SyntaxNode) -> Vec<Name> {
        tokens(node)
            .filter(|t| t.kind() == SyntaxKind::UpperName)
            .map(|t| self.token_name(&t))
            .collect()
    }

    /// A rule `name: condition` (SPEC.md §7.7), of any declaration or of
    /// `requires`.
    fn invariant(&self, node: &SyntaxNode) -> Option<Invariant> {
        let condition = node
            .children()
            .find(|n| n.kind() == SyntaxKind::Condition)?;
        Some(Invariant::new(
            self.name(node, SyntaxKind::LowerName)?,
            self.value_expr(&condition.children().next()?)?,
        ))
    }
}

/// In an action's body, turns `field := name` and a state's `field :=
/// name` where `name` is not one of `params` into the expression `name`.
fn name_values(body: &mut [Stmt], params: &[String]) {
    let expr = named_value;
    for stmt in body {
        match &mut stmt.kind {
            StmtKind::Edit(FieldEdit::Assign { field, param }) if !params.contains(&param.text) => {
                stmt.kind = StmtKind::Edit(FieldEdit::Compute {
                    field: field.clone(),
                    value: expr(param),
                });
            }
            StmtKind::Move(m) => name_supplies(m, params),
            // A move of an entity, by identity or inside `for each`
            // (SPEC.md §7.12.13).
            StmtKind::Line { change, .. } | StmtKind::Each { change, .. } => {
                let mut change = change;
                while let LineChange::Nested { change: inner, .. } = change {
                    change = inner.as_mut();
                }
                if let LineChange::Move(m) = change {
                    name_supplies(m, params);
                }
            }
            StmtKind::If(i) => {
                name_values(&mut i.then, params);
                name_values(&mut i.otherwise, params);
            }
            StmtKind::ForEach(each) => name_values(&mut each.body, params),
            _ => {}
        }
    }
}

/// A move's `field := name` where `name` is not one of `params`, as the
/// expression `name`.
fn name_supplies(m: &mut Move, params: &[String]) {
    let (keep, named): (Vec<FieldInit>, Vec<FieldInit>) = std::mem::take(&mut m.supplies)
        .into_iter()
        .partition(|s| params.contains(&s.param.text));
    m.supplies = keep;
    m.computed.extend(named.iter().map(|s| ComputedInit {
        field: s.field.clone(),
        value: named_value(&s.param),
    }));
}

/// `name` after `:=` as an expression: `none`, or what the name means.
fn named_value(name: &Name) -> ValueExpr {
    ValueExpr {
        kind: match name.text.as_str() {
            "none" => ValueExprKind::None,
            text => ValueExprKind::Name(text.to_string()),
        },
        span: name.span,
    }
}

/// Whether a rule tests states and reads data, with every part on data
/// free of tests of states (SPEC.md §7.7.1).
pub fn mixes(e: &Expr) -> bool {
    let leaves = e.leaves();
    leaves.iter().any(|l| {
        matches!(
            l,
            Expr::Is { .. } | Expr::Quant { .. } | Expr::LineIs { .. }
        )
    }) && leaves.iter().any(|l| matches!(l, Expr::Data(_)))
        && leaves
            .iter()
            .all(|l| !matches!(l, Expr::Data(v) if tests_states(v)))
}

/// `e` with every part on data `true`.
pub fn without_data(e: &Expr) -> Expr {
    let go = |a: &Expr| Box::new(without_data(a));
    match e {
        Expr::Data(_) => Expr::Literal(true),
        Expr::Not(a) => Expr::Not(go(a)),
        Expr::And(a, b) => Expr::And(go(a), go(b)),
        Expr::Or(a, b) => Expr::Or(go(a), go(b)),
        Expr::Implies(a, b) => Expr::Implies(go(a), go(b)),
        atom => atom.clone(),
    }
}

/// What the state checker reads of a rule with parts on data: it holds
/// when some way of taking each part on data, true or false, makes it hold
/// (SPEC.md §7.7.1). Each part on data is its own, so with the negations
/// pushed to the atoms every part may be taken as it needs to be: true.
pub fn may_hold(e: &Expr) -> Expr {
    weakest(e, true)
}

/// What the state checker reads of the negation of a rule with parts on
/// data: where some way of taking the parts on data makes it false
/// (SPEC.md §7.7.1), the `else` of an `if`.
pub fn may_fail(e: &Expr) -> Expr {
    weakest(e, false)
}

/// `e` (`holds`) or `not e`, with each part on data taken as it needs.
fn weakest(e: &Expr, holds: bool) -> Expr {
    let go = |a: &Expr, h: bool| Box::new(weakest(a, h));
    match (e, holds) {
        (Expr::Data(_), _) => Expr::Literal(true),
        (Expr::Literal(b), h) => Expr::Literal(*b == h),
        (Expr::Not(a), h) => weakest(a, !h),
        (Expr::And(a, b), true) => Expr::And(go(a, true), go(b, true)),
        (Expr::And(a, b), false) => Expr::Or(go(a, false), go(b, false)),
        (Expr::Or(a, b), true) => Expr::Or(go(a, true), go(b, true)),
        (Expr::Or(a, b), false) => Expr::And(go(a, false), go(b, false)),
        (Expr::Implies(a, b), true) => Expr::Or(go(a, false), go(b, true)),
        (Expr::Implies(a, b), false) => Expr::And(go(a, true), go(b, false)),
        (atom, true) => atom.clone(),
        (atom, false) => Expr::Not(Box::new(atom.clone())),
    }
}

/// A rule or condition as the state checker reads it (SPEC.md §7.7): the
/// parts it knows (`dimension is States`, `line.dimension is States`,
/// `all` / `any` over an owned list with one test of the loop's states,
/// `not`, `and`, `or`, `implies`, `true`, `false`) and [`Expr::Data`] for
/// the rest. An expression with data and no test of states is one
/// [`Expr::Data`].
pub fn rule_expr(v: &ValueExpr) -> Expr {
    rule_expr_at(v, &[], &Lets::new())
}

/// The `let`s in scope at a condition, by name, each with its value as
/// written: a name of one in a condition is read as that value (SPEC.md
/// §7.7.1), since both are read on the states before the step.
pub type Lets = std::collections::HashMap<String, ValueExpr>;

/// [`rule_expr`] of a condition inside nested loops: a test of the states
/// of an enclosing loop's entity (`outer`), or of its own lists, is fixed
/// for each entity of the inner loop, so the state checker reads it as a
/// part on data, decided by its value (SPEC.md §7.14.10).
pub fn rule_expr_at(v: &ValueExpr, outer: &[String], lets: &Lets) -> Expr {
    let expr = mixed_expr(v, outer, lets);
    let leaves = expr.leaves();
    let reads_states = leaves.iter().any(|e| match e {
        Expr::Is { .. } | Expr::Quant { .. } | Expr::LineIs { .. } => true,
        Expr::Data(v) => tests_states(v),
        _ => false,
    });
    let reads_data = leaves.iter().any(|e| matches!(e, Expr::Data(_)));
    if reads_states || !reads_data {
        expr
    } else {
        Expr::Data(v.clone())
    }
}

/// Whether a test of states (`x is State`) is anywhere inside.
pub fn tests_states(v: &ValueExpr) -> bool {
    let any = |es: &[ValueExpr]| es.iter().any(tests_states);
    match &v.kind {
        ValueExprKind::IsStates { .. } => true,
        ValueExprKind::Template(es) | ValueExprKind::List(es) => any(es),
        ValueExprKind::Call { args, .. }
        | ValueExprKind::Operation { args, .. }
        | ValueExprKind::ActionCall { args, .. } => any(args),
        ValueExprKind::FieldCall { of, args, .. } => tests_states(of) || any(args),
        ValueExprKind::Record { fields, .. } => fields.iter().any(|(_, e)| tests_states(e)),
        ValueExprKind::With { base, fields } => {
            tests_states(base) || fields.iter().any(|(_, e)| tests_states(e))
        }
        ValueExprKind::Field { of, .. }
        | ValueExprKind::Unary { of, .. }
        | ValueExprKind::Group(of)
        | ValueExprKind::IsNone(of) => tests_states(of),
        ValueExprKind::Lambda { body, .. } => tests_states(body),
        ValueExprKind::Binary { left, right, .. } => tests_states(left) || tests_states(right),
        ValueExprKind::Else { of, otherwise } => tests_states(of) || tests_states(otherwise),
        ValueExprKind::Integer(_)
        | ValueExprKind::Decimal(_)
        | ValueExprKind::String(_)
        | ValueExprKind::Bool(_)
        | ValueExprKind::None
        | ValueExprKind::Constant { .. }
        | ValueExprKind::Name(_) => false,
    }
}

fn mixed_expr(v: &ValueExpr, outer: &[String], lets: &Lets) -> Expr {
    let e = v.ungrouped();
    let both = |a: &ValueExpr, b: &ValueExpr| {
        (
            Box::new(mixed_expr(a, outer, lets)),
            Box::new(mixed_expr(b, outer, lets)),
        )
    };
    match &e.kind {
        // A `let`'s name is read as its value; inside that value the `let`
        // itself is not in scope.
        ValueExprKind::Name(name) if lets.contains_key(name) => {
            let mut inner = lets.clone();
            let value = inner.remove(name).expect("checked");
            mixed_expr(&value, outer, &inner)
        }
        ValueExprKind::Unary {
            op: UnaryOp::Not,
            of,
            ..
        } => Expr::Not(Box::new(mixed_expr(of, outer, lets))),
        ValueExprKind::Binary {
            op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
            left,
            right,
            ..
        } => {
            let (a, b) = both(left, right);
            match op {
                BinaryOp::And => Expr::And(a, b),
                BinaryOp::Or => Expr::Or(a, b),
                _ => Expr::Implies(a, b),
            }
        }
        ValueExprKind::Bool(b) => Expr::Literal(*b),
        // A test over a list whose lambda reads a test of states that is
        // not of the item (of the aggregate, of a `let`, of an outer
        // loop's entity) is the same for every item, so the list test is
        // read on both ways of it: `S and all(B[S := true]) or not S and
        // all(B[S := false])` (SPEC.md §7.7.1). Repeated, every such part
        // is out of the lambda.
        ValueExprKind::Call { name, args, close }
            if matches!(name.text.as_str(), "all" | "any") && args.len() == 2 =>
        {
            let ValueExprKind::Lambda {
                params,
                arrow,
                body,
            } = &args[1].ungrouped().kind
            else {
                return atom_or_data(e, outer);
            };
            let [(param, _)] = params.as_slice() else {
                return atom_or_data(e, outer);
            };
            let Some(leaf) = item_free_test(body, &param.text, lets) else {
                // `all(lambda => true)` holds, `any(lambda => false)` not.
                return match (name.text.as_str(), &body.ungrouped().kind) {
                    ("all", ValueExprKind::Bool(true)) => Expr::Literal(true),
                    ("any", ValueExprKind::Bool(false)) => Expr::Literal(false),
                    _ => atom_or_data(e, outer),
                };
            };
            let way = |holds: bool| {
                let body = with_leaf(body, leaf, holds);
                let lambda = ValueExpr {
                    kind: ValueExprKind::Lambda {
                        params: params.clone(),
                        arrow: *arrow,
                        body: Box::new(body),
                    },
                    span: args[1].span,
                };
                let call = ValueExpr {
                    kind: ValueExprKind::Call {
                        name: name.clone(),
                        args: vec![args[0].clone(), lambda],
                        close: *close,
                    },
                    span: e.span,
                };
                mixed_expr(&call, outer, lets)
            };
            let test = mixed_expr(leaf, outer, lets);
            Expr::Or(
                Box::new(Expr::And(Box::new(test.clone()), Box::new(way(true)))),
                Box::new(Expr::And(
                    Box::new(Expr::Not(Box::new(test))),
                    Box::new(way(false)),
                )),
            )
        }
        _ => atom_or_data(e, outer),
    }
}

/// A part of a lambda's body, among its `not`, `and`, `or` and `implies`,
/// that tests states and does not read the item `param`: a test of
/// states, or the name of a `let` whose value tests states.
fn item_free_test<'v>(body: &'v ValueExpr, param: &str, lets: &Lets) -> Option<&'v ValueExpr> {
    let e = body.ungrouped();
    match &e.kind {
        ValueExprKind::Unary {
            op: UnaryOp::Not,
            of,
            ..
        } => item_free_test(of, param, lets),
        ValueExprKind::Binary {
            op: BinaryOp::And | BinaryOp::Or | BinaryOp::Implies,
            left,
            right,
            ..
        } => item_free_test(left, param, lets).or_else(|| item_free_test(right, param, lets)),
        ValueExprKind::Bool(_) => None,
        _ if mentions(e, param) => None,
        ValueExprKind::Name(name) => {
            let value = lets.get(name)?;
            let mut inner = lets.clone();
            inner.remove(name);
            reads_states(value, &inner).then_some(e)
        }
        _ => reads_states(e, lets).then_some(e),
    }
}

/// Whether `v` tests states, through the `let`s it names.
fn reads_states(v: &ValueExpr, lets: &Lets) -> bool {
    tests_states(v)
        || match &v.ungrouped().kind {
            ValueExprKind::Name(name) => lets.get(name).is_some_and(|value| {
                let mut inner = lets.clone();
                inner.remove(name);
                reads_states(value, &inner)
            }),
            ValueExprKind::Unary { of, .. } => reads_states(of, lets),
            ValueExprKind::Binary { left, right, .. } => {
                reads_states(left, lets) || reads_states(right, lets)
            }
            _ => false,
        }
}

/// `body` with the part `leaf` (by place) replaced by `holds`, and the
/// `not`, `and`, `or` and `implies` around it worked out where a side is
/// now `true` or `false`.
fn with_leaf(body: &ValueExpr, leaf: &ValueExpr, holds: bool) -> ValueExpr {
    let literal = |b: bool| ValueExpr {
        kind: ValueExprKind::Bool(b),
        span: body.span,
    };
    if std::ptr::eq(body, leaf) {
        return literal(holds);
    }
    let as_bool = |v: &ValueExpr| match v.ungrouped().kind {
        ValueExprKind::Bool(b) => Some(b),
        _ => None,
    };
    match &body.kind {
        ValueExprKind::Group(of) => {
            let of = with_leaf(of, leaf, holds);
            match as_bool(&of) {
                Some(b) => literal(b),
                None => ValueExpr {
                    kind: ValueExprKind::Group(Box::new(of)),
                    span: body.span,
                },
            }
        }
        ValueExprKind::Unary {
            op: UnaryOp::Not,
            op_span,
            of,
        } => {
            let of = with_leaf(of, leaf, holds);
            match as_bool(&of) {
                Some(b) => literal(!b),
                None => ValueExpr {
                    kind: ValueExprKind::Unary {
                        op: UnaryOp::Not,
                        op_span: *op_span,
                        of: Box::new(of),
                    },
                    span: body.span,
                },
            }
        }
        ValueExprKind::Binary {
            op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
            op_span,
            left,
            right,
        } => {
            let (l, r) = (with_leaf(left, leaf, holds), with_leaf(right, leaf, holds));
            let not = |v: ValueExpr| ValueExpr {
                span: v.span,
                kind: ValueExprKind::Unary {
                    op: UnaryOp::Not,
                    op_span: *op_span,
                    of: Box::new(v),
                },
            };
            match (op, as_bool(&l), as_bool(&r)) {
                (BinaryOp::And, Some(false), _) | (BinaryOp::And, _, Some(false)) => literal(false),
                (BinaryOp::And, Some(true), _) => r,
                (BinaryOp::And, _, Some(true)) => l,
                (BinaryOp::Or, Some(true), _) | (BinaryOp::Or, _, Some(true)) => literal(true),
                (BinaryOp::Or, Some(false), _) => r,
                (BinaryOp::Or, _, Some(false)) => l,
                (BinaryOp::Implies, Some(false), _) | (BinaryOp::Implies, _, Some(true)) => {
                    literal(true)
                }
                (BinaryOp::Implies, Some(true), _) => r,
                (BinaryOp::Implies, _, Some(false)) => not(l),
                _ => ValueExpr {
                    kind: ValueExprKind::Binary {
                        op: *op,
                        op_span: *op_span,
                        left: Box::new(l),
                        right: Box::new(r),
                    },
                    span: body.span,
                },
            }
        }
        _ => body.clone(),
    }
}

/// Whether the name `name` is read anywhere in `v`.
fn mentions(v: &ValueExpr, name: &str) -> bool {
    let any = |es: &[ValueExpr]| es.iter().any(|e| mentions(e, name));
    match &v.kind {
        ValueExprKind::Name(n) => n == name,
        ValueExprKind::IsStates { of, .. }
        | ValueExprKind::Field { of, .. }
        | ValueExprKind::Unary { of, .. }
        | ValueExprKind::Group(of)
        | ValueExprKind::IsNone(of) => mentions(of, name),
        ValueExprKind::Template(es) | ValueExprKind::List(es) => any(es),
        ValueExprKind::Call { args, .. }
        | ValueExprKind::Operation { args, .. }
        | ValueExprKind::ActionCall { args, .. } => any(args),
        ValueExprKind::FieldCall { of, args, .. } => mentions(of, name) || any(args),
        ValueExprKind::Record { fields, .. } => fields.iter().any(|(_, e)| mentions(e, name)),
        ValueExprKind::With { base, fields } => {
            mentions(base, name) || fields.iter().any(|(_, e)| mentions(e, name))
        }
        // A lambda's own parameter of the same name hides it.
        ValueExprKind::Lambda { params, body, .. } => {
            !params.iter().any(|(p, _)| p.text == name) && mentions(body, name)
        }
        ValueExprKind::Binary { left, right, .. } => mentions(left, name) || mentions(right, name),
        ValueExprKind::Else { of, otherwise } => mentions(of, name) || mentions(otherwise, name),
        ValueExprKind::Integer(_)
        | ValueExprKind::Decimal(_)
        | ValueExprKind::String(_)
        | ValueExprKind::Bool(_)
        | ValueExprKind::None
        | ValueExprKind::Constant { .. } => false,
    }
}

/// A test of states the state checker knows, or a part on data.
fn atom_or_data(e: &ValueExpr, outer: &[String]) -> Expr {
    state_atom(e)
        .filter(|atom| {
            let of = match atom {
                Expr::LineIs { line, .. } => Some(line),
                Expr::Quant { owner, .. } => owner.as_ref(),
                _ => None,
            };
            of.is_none_or(|n| !outer.contains(&n.text))
        })
        .unwrap_or_else(|| Expr::Data(e.clone()))
}

/// Reads again every condition of an action's body (SPEC.md §7.7.1,
/// §7.14.10), in order: a `let` before it in scope is read as its value,
/// and inside nested loops every loop around the innermost one is outer
/// ([`rule_expr_at`]). `current` is the entity of the loop `body` is in.
fn read_conditions(body: &mut [Stmt], outer: &[String], current: Option<&str>, lets: &Lets) {
    let mut lets = lets.clone();
    for stmt in body {
        match &mut stmt.kind {
            StmtKind::Let { name, value, .. } => {
                lets.insert(name.text.clone(), value.clone());
            }
            StmtKind::If(i) => {
                i.reading = rule_expr_at(&i.cond, outer, &lets);
                read_conditions(&mut i.then, outer, current, &lets);
                read_conditions(&mut i.otherwise, outer, current, &lets);
            }
            StmtKind::ForEach(each) => {
                let mut around = outer.to_vec();
                around.extend(current.map(str::to_string));
                read_conditions(&mut each.body, &around, Some(&each.line.text), &lets);
            }
            _ => {}
        }
    }
}

/// `name` as a [`Name`], when the expression is a plain name.
fn plain_name(v: &ValueExpr) -> Option<Name> {
    match &v.ungrouped().kind {
        ValueExprKind::Name(text) => Some(Name {
            text: text.clone(),
            span: v.ungrouped().span,
        }),
        _ => None,
    }
}

fn state_atom(e: &ValueExpr) -> Option<Expr> {
    match &e.kind {
        ValueExprKind::IsStates { of, states } => match &of.ungrouped().kind {
            ValueExprKind::Name(_) => Some(Expr::Is {
                dimension: plain_name(of)?,
                states: states.clone(),
            }),
            ValueExprKind::Field { of: line, field } => Some(Expr::LineIs {
                line: plain_name(line)?,
                dimension: field.clone(),
                states: states.clone(),
            }),
            _ => None,
        },
        // `lines |> all(lambda line => line.status is Shipped)` (SPEC.md
        // §7.14.5).
        ValueExprKind::Call { name, args, .. } if matches!(name.text.as_str(), "all" | "any") => {
            let [list, lambda] = args.as_slice() else {
                return None;
            };
            let (owner, list) = match &list.ungrouped().kind {
                ValueExprKind::Name(_) => (None, plain_name(list)?),
                ValueExprKind::Field { of, field } => (Some(plain_name(of)?), field.clone()),
                _ => return None,
            };
            let ValueExprKind::Lambda { params, body, .. } = &lambda.ungrouped().kind else {
                return None;
            };
            let [(param, _)] = params.as_slice() else {
                return None;
            };
            let Some(Expr::LineIs {
                line,
                dimension,
                states,
            }) = state_atom(body.ungrouped())
            else {
                return None;
            };
            if line.text != param.text {
                return None;
            }
            Some(Expr::Quant {
                quantifier: if name.text == "all" {
                    Quantifier::All
                } else {
                    Quantifier::Any
                },
                owner,
                list,
                dimension,
                states,
            })
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_source;

    fn lower_text(text: &str) -> SourceFile {
        let parsed = parse_source("T.entia", text.as_bytes());
        lower(&parsed.syntax(), &parsed.text)
    }

    #[test]
    fn line_index_counts_scalar_values() {
        let index = LineIndex::new("ab\nå x\n");
        assert_eq!(
            index.position(TextSize::from(6)),
            Position { line: 2, column: 3 }
        );
        assert_eq!(
            index.position(TextSize::from(8)),
            Position { line: 3, column: 1 }
        );
    }

    #[test]
    fn lowers_an_aggregate() {
        let file = lower_text(
            "aggregate Order {\n    n: List<Int>\n    s: state { start A {}, B { x: Int } }\n    invariants { g: not (t is C) and true, ij: s is A implies false }\n}\n",
        );
        let decl = file.decl.unwrap();
        assert_eq!(decl.kind, DeclKind::Aggregate);
        assert_eq!(decl.name.unwrap().text, "Order");
        assert_eq!(decl.fields[0].ty.args.as_ref().unwrap()[0].name.text, "Int");
        assert_eq!(decl.dimensions[0].states[1].fields[0].name.text, "x");
        let guard = &decl.invariants[0].reading;
        assert!(matches!(guard, Expr::And(a, _) if matches!(**a, Expr::Not(_))));
        assert_eq!(guard.atoms()[0].0.text, "t");
        assert!(matches!(decl.invariants[1].reading, Expr::Implies(_, _)));
        assert!(!decl.has_broken_members);
    }

    #[test]
    fn broken_members_are_dropped_and_recorded() {
        let file = lower_text(
            "aggregate T {\n    a Int\n    s: state { start A {}, b {} }\n    c: Int\n}",
        );
        let decl = file.decl.unwrap();
        assert!(decl.has_broken_members);
        assert_eq!(decl.fields.len(), 1);
        assert!(decl.dimensions[0].has_broken_states);
        assert_eq!(decl.dimensions[0].states.len(), 1);
    }

    #[test]
    fn wrong_class_name_is_not_declared() {
        assert_eq!(
            lower_text("value money { a: Int }").decl.unwrap().name,
            None
        );
    }

    #[test]
    fn lowers_actions() {
        let file = lower_text(
            "action Order.confirm(by: User) {\n    requires {\n        isA: p is A\n    }\n    s: A or B to C { f := by }\n    n := by\n    lines.append(by)\n}\n",
        );
        let a = file.action.unwrap();
        assert_eq!(a.dotted_name(), "Order.confirm");
        assert_eq!(a.kind, ActionKind::Change);
        assert_eq!(a.params[0].ty.name.text, "User");
        assert!(a.guard().is_some());
        assert_eq!(a.requires[0].name.text, "isA");
        assert_eq!(a.moves()[0].sources.len(), 2);
        assert_eq!(a.moves()[0].target.text, "C");
        assert_eq!(a.moves()[0].supplies[0].param.text, "by");
        assert_eq!(a.body.len(), 3);
        assert!(matches!(
            &a.body[2].kind,
            StmtKind::Edit(FieldEdit::List { operation, .. }) if operation.text == "append"
        ));
        let file = lower_text(
            "constructor Order.place(c: C) { return Order { c := c, s: A { x := c } } }",
        );
        let a = file.action.unwrap();
        assert_eq!(a.kind, ActionKind::New);
        assert_eq!(a.dotted_name(), "Order.place");
        assert_eq!(a.returned.as_ref().unwrap().text, "Order");
        assert_eq!(a.inits[0].field.text, "c");
        assert_eq!(a.starts[0].state.text, "A");
        let a = lower_text("deletion Order.purge() { requires { a: s is A, b: t is B } }")
            .action
            .unwrap();
        assert_eq!(a.kind, ActionKind::Delete);
        assert_eq!(a.requires.len(), 2);
        assert!(matches!(a.guard(), Some(Expr::And(..))));
        assert!(lower_text("deletion Order.Purge() {}").action.is_none());
        // An entity leaves an owned list through a deletion (SPEC.md §7.25.2).
        let a = lower_text("action Order.drop(k: Identity<Line>) {\n    lines[k].drop()\n}")
            .action
            .unwrap();
        assert!(matches!(
            &a.body[0].kind,
            StmtKind::Edit(FieldEdit::List { param, deletion: Some(d), .. })
                if param.text == "k" && d.list.text == "lines" && d.name.text == "drop"
        ));
    }

    #[test]
    fn lowers_lines_and_logic() {
        let file = lower_text(
            "action Order.ship(id: String) {\n    requires {\n        noneOpen: not (lines |> any(lambda line => line.status is Open))\n    }\n    lines[id].status: Open to Picked\n    lines[id].quantity := id\n    for each line in lines where line.status is Picked {\n        line.status: Picked to Shipped\n        if line.status is Open { line.quantity := id }\n    }\n    if lines |> all(lambda line => line.status is Shipped) { s: A to B } else if s is C { t: B to C } else { t: A to B }\n}\n",
        );
        let a = file.action.unwrap();
        assert!(!a.has_broken_members);
        assert!(matches!(
            &a.guard(),
            Some(Expr::Not(q)) if matches!(q.as_ref(), Expr::Quant {
                quantifier: Quantifier::Any,
                ..
            })
        ));
        assert_eq!(a.body.len(), 4);
        assert!(
            matches!(&a.body[0].kind, StmtKind::Line { key, change: LineChange::Move(_), .. } if key.text == "id")
        );
        assert!(matches!(
            &a.body[1].kind,
            StmtKind::Line {
                change: LineChange::Assign { .. },
                ..
            }
        ));
        let StmtKind::ForEach(each) = &a.body[2].kind else {
            panic!("for each");
        };
        assert_eq!(
            (each.line.text.as_str(), each.list.text.as_str()),
            ("line", "lines")
        );
        // `where` is an `if` around the members.
        let StmtKind::If(filter) = &each.body[0].kind else {
            panic!("where");
        };
        assert!(matches!(filter.reading, Expr::LineIs { .. }));
        assert!(matches!(&filter.then[0].kind, StmtKind::Each { .. }));
        let StmtKind::If(inner) = &filter.then[1].kind else {
            panic!("if in for each");
        };
        assert!(matches!(&inner.then[0].kind, StmtKind::Each { .. }));
        let StmtKind::If(top) = &a.body[3].kind else {
            panic!("if");
        };
        assert_eq!(top.then.len(), 1);
        let StmtKind::If(second) = &top.otherwise[0].kind else {
            panic!("else if");
        };
        assert!(matches!(&second.then[0].kind, StmtKind::Move(_)));
        assert!(matches!(&second.otherwise[0].kind, StmtKind::Move(_)));
        assert_eq!(a.moves().len(), 3);
        // The span of a member ends before its comma.
        assert_eq!(a.body[0].span.start.column, 5);
        assert_eq!(a.body[0].span.end.column, 37);

        let file =
            lower_text("value Line { identity id: String, n: Int, s: state { start A {} } }");
        let decl = file.decl.unwrap();
        assert!(decl.fields[0].identity.is_some() && decl.fields[1].identity.is_none());
        assert_eq!(decl.fields[0].name.text, "id");
        assert_eq!(decl.dimensions.len(), 1);
    }

    #[test]
    fn lowers_a_function() {
        let file = lower_text(
            "function demo(a: Int, b: Money): Money {\n\
             let x := a + 2 * -3 - 1\n\
             let ok := not x = 1 and a <= 3 or b.amount /= 2 implies true\n\
             return add(b, Money { amount := 1, currency := \"SEK\" }) with { amount := 12.50 }\n}\n",
        );
        let function = file.function.expect("a function");
        assert!(!function.has_broken_members);
        assert_eq!(function.params.len(), 2);
        assert_eq!(function.result.name.text, "Money");
        let [
            Statement::Let { value: first, .. },
            Statement::Let { value: second, .. },
            Statement::Return(result),
        ] = &function.body[..]
        else {
            panic!("two lets and a return");
        };
        // `a + 2 * -3 - 1` is `(a + (2 * -3)) - 1`.
        let ValueExprKind::Binary { op, left, .. } = &first.kind else {
            panic!("a binary expression");
        };
        assert_eq!(*op, BinaryOp::Sub);
        assert!(matches!(
            &left.kind,
            ValueExprKind::Binary { op: BinaryOp::Add, right, .. }
                if matches!(&right.kind, ValueExprKind::Binary { op: BinaryOp::Mul, .. })
        ));
        // `implies` binds loosest, then `or`, `and`, `not`, the comparison.
        let ValueExprKind::Binary { op, left, .. } = &second.kind else {
            panic!("a binary expression");
        };
        assert_eq!(*op, BinaryOp::Implies);
        assert!(matches!(
            &left.kind,
            ValueExprKind::Binary {
                op: BinaryOp::Or,
                ..
            }
        ));
        assert!(matches!(result.kind, ValueExprKind::With { .. }));
    }

    #[test]
    fn function_body_needs_one_result() {
        let file = lower_text("function f(): Int {\n    let x := 1\n}\n");
        assert!(file.function.expect("a function").has_broken_members);
        let file = lower_text(
            "function f(n: Int): Int {\n    if n > 0 {\n        return 1\n    } else {\n    }\n}\n",
        );
        assert!(file.function.expect("a function").has_broken_members);
        let file = lower_text(
            "function f(n: Int): Int {\n    var x := 0\n    for each k in 1 to n {\n        \
             invariants {\n            fine: x >= 0\n        }\n        x := x + k\n    }\n    return x\n}\n",
        );
        let function = file.function.expect("a function");
        assert!(!function.has_broken_members);
        assert!(matches!(
            &function.body[..],
            [Statement::Var { .. }, Statement::For { invariants, body, .. }, Statement::Return(_)]
                if invariants.len() == 1 && matches!(&body[..], [Statement::Assign { .. }])
        ));
        let file = lower_text(
            "function f(n: Int): Int {\n    if n > 0 {\n        return 1\n    } else if n < 0 {\n        return 2\n    } else {\n        return 3\n    }\n}\n",
        );
        let function = file.function.expect("a function");
        assert!(!function.has_broken_members);
        assert!(matches!(
            &function.body[..],
            [Statement::If { otherwise: Some(other), .. }]
                if matches!(&other[..], [Statement::If { otherwise: Some(_), .. }])
        ));
        let file = lower_text("function f(: Int {\n    return 1\n}\n");
        assert!(file.function.is_none() && file.broken_function);
    }

    #[test]
    fn unsupported_declaration_name() {
        let file = lower_text("event OrderPlaced { }");
        assert_eq!(file.unsupported_name.as_deref(), Some("OrderPlaced"));
        assert!(file.decl.is_none());
    }
}
