//! Node and token kinds of the lossless syntax tree (rowan).

use crate::lexer::TokenKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum SyntaxKind {
    // Tokens (mirroring `TokenKind`; all keywords share `Keyword`).
    Whitespace,
    Comment,
    DocComment,
    UpperName,
    LowerName,
    Keyword,
    Integer,
    Decimal,
    String,
    LeftBrace,
    RightBrace,
    LeftParen,
    RightParen,
    LeftBracket,
    RightBracket,
    LeftAngle,
    RightAngle,
    Comma,
    Colon,
    ColonEquals,
    Dot,
    Pipe,
    PipeArrow,
    FatArrow,
    Arrow,
    EqualEqual,
    Equals,
    NotEquals,
    LessEquals,
    GreaterEquals,
    Plus,
    Minus,
    Star,
    /// Text the lexer reported (SPEC.md §2.7). Skipped by the parser.
    ErrorToken,
    // Nodes.
    SourceFile,
    ValueDecl,
    /// `shape Name { fields }` (SPEC.md §7.18), or `shape Name<Item:
    /// Type> { ... }` (§7.24.1).
    ShapeDecl,
    /// `operator "<"(a: Item, b: Item): Bool` or `function name(of: Item):
    /// Type` in a shape (SPEC.md §7.24.1).
    ShapeSignature,
    /// `constant Item.zero: Item` in a shape (SPEC.md §7.42.5).
    ShapeConstant,
    /// `constant Int.zero := 0` (SPEC.md §7.42).
    ConstantDecl,
    /// `Int.zero`: a constant of a type (SPEC.md §7.42.3).
    ConstantExpr,
    /// `enumeration Name refines Base { case := literal ... }` (SPEC.md
    /// §7.53).
    EnumerationDecl,
    /// `never := "never"`: one case of an enumeration (SPEC.md §7.53.1).
    EnumerationCase,
    AggregateDecl,
    EntityDecl,
    /// A declaration of a reserved kind (SPEC.md §9).
    UnsupportedDecl,
    Field,
    Type,
    TypeArgs,
    /// `<Item: Type, ...>` after the name of a function or an operator
    /// (SPEC.md §7.22).
    TypeParameters,
    /// `Item: Type`.
    TypeParameter,
    /// `intrinsic type List<Item: Type> { }` (SPEC.md §7.21.1).
    TypeDecl,
    StateDim,
    StateCase,
    StateSet,
    /// An aggregate or action clause that is not supported yet (SPEC.md §9).
    UnsupportedClause,
    Invariant,
    /// `action Aggregate.name(params) ...` (SPEC.md §7.12).
    ActionDecl,
    ParamList,
    Param,
    /// `constructor` or `deletion` in front of `Type.name` (SPEC.md §7.25).
    Marker,
    /// `constructor Type.name(params) { return Type { ... } }` (SPEC.md §7.25.1).
    ConstructorDecl,
    /// `deletion Aggregate.name(params) { requires { ... } }` (SPEC.md §7.25.2).
    DeletionDecl,
    /// `return Type { fields, start states }` in a constructor.
    ConstructorReturn,
    /// `OrderLine.create(args)` as a literal: a call of a constructor.
    ConstructLiteral,
    /// `private` in front of `action` (SPEC.md §7.13).
    PrivateMarker,
    /// `name(arg, ...)`: a call of a private action (SPEC.md §7.13.2).
    Call,
    /// `d: A | B to C { field := param }` in a change action.
    Move,
    /// `{ field := param }` after a move or a start state.
    Supplies,
    /// `field := param` inside supplies, or a field set by a `new` action.
    FieldInit,
    /// `field := param`.
    Assign,
    /// `field.append(param)`.
    ListEdit,
    /// `d: State { ... }` in a `new` action.
    StartState,
    /// `fails A | B` after an action's parameters (SPEC.md §7.15.3).
    /// `lines[key].` followed by a `Move` or an `Assign` (SPEC.md §7.14.3).
    LineMember,
    /// `line.` followed by a `Move` or an `Assign`, in `for each`.
    EachMember,
    /// `for each line in lines [where c] { ... }` (SPEC.md §7.14.4).
    ForEach,
    /// `where c` of a `for each`.
    Where,
    /// `if c { ... } [else ...]` (SPEC.md §7.14.6).
    IfMember,
    /// The condition of an `if`.
    IfCond,
    /// `else { ... }` or `else if ...`.
    ElseClause,
    /// `fail Name [{ field: value }]` (SPEC.md §7.15.2).
    /// `field: value` in a `fail` payload; the value is `param` or `line.field`.
    /// `all | any | no list.dimension is States` (SPEC.md §7.14.5).
    QuantExpr,
    /// `line.dimension is States`, in `for each`.
    LineIsExpr,
    /// The single tag expression (with its comma) in an invariant body.
    Condition,
    ImpliesExpr,
    OrExpr,
    AndExpr,
    NotExpr,
    IsExpr,
    LiteralExpr,
    ParenExpr,
    /// `command name() { ... }` (SPEC.md §7.16).
    CommandDecl,
    /// `let x := Aggregate.name(args)` in a command.
    LetMember,
    /// `x.name(args)` in a command.
    CallMember,
    /// `(literal, ...)` in a command member.
    ArgList,
    /// A number, string, `true`, `false`, `none` or a let name as an argument.
    Literal,
    /// `[literal, ...]`.
    ListLiteral,
    /// `Name { field := literal }`.
    RecordLiteral,
    /// `field := literal` in a record literal.
    RecordField,
    /// `invariant name { expression }` in a value (SPEC.md §7.19.1).
    ValueInvariant,
    /// The expression (with its comma) in a value invariant.
    ValueCondition,
    /// `requires { rules }` in a function body (SPEC.md §7.19.2).
    Requires,
    /// `name: expression` in a `requires` block.
    RequiresRule,
    /// `ensures { rules }` in a function body, after `requires` (SPEC.md
    /// §7.43.1): its rules are `RequiresRule` nodes.
    Ensures,
    /// `invariants { name: expression }`: its members are `Invariant`
    /// or `ValueInvariant` nodes (SPEC.md §7.8, §7.19.1, §7.19.7).
    Invariants,
    /// `var name := expression` in a function (SPEC.md §7.17.2).
    FunctionVar,
    /// `name := expression` in a function.
    FunctionAssign,
    /// `for each name in from to to { statements }` in a function.
    FunctionFor,
    /// The first or the last number of a `for each` in a function.
    ForBound,
    /// `repeat { statements }` in a command with effects (SPEC.md §7.51).
    FunctionRepeat,
    /// `function name(params): Type { ... }` (SPEC.md §7.17).
    FunctionDecl,
    /// `let name := expression` in a function.
    FunctionLet,
    /// The result expression of a function.
    FunctionResult,
    /// `field := expression` in an action, where the value is more than a
    /// name (SPEC.md §7.12.2).
    ComputedAssign,
    /// `field := expression` in a state's fields, where the value is more
    /// than a name (SPEC.md §7.12.3).
    ComputedInit,
    /// `state Name { ... }`: a declaration of states (SPEC.md §7.1).
    StateDecl,
    /// `transitions { ... }` of a state declaration (SPEC.md §7.1.1).
    Transitions,
    /// `Draft or Placed to Cancelled` in `transitions`.
    Transition,
    /// `a op b` for every binary operator of SPEC.md §7.17.3.
    BinaryExpr,
    /// `not a` or `-a`.
    UnaryExpr,
    /// `a.field`.
    FieldExpr,
    /// `a with { field := b }`.
    WithExpr,
    /// `Name { field := a }`.
    RecordExpr,
    /// `field := expression` in a `RecordExpr` or a `WithExpr`.
    FieldValue,
    /// `[a, b]`.
    ListExpr,
    /// `name(a, b)`.
    CallExpr,
    /// A parameter, a let, or `none`.
    NameExpr,
    /// A number, a string, `true` or `false`.
    ValueLiteral,
    /// `(a)` in an expression of SPEC.md §7.17.3.
    GroupExpr,
    /// `import folder { entries }` (SPEC.md §1.5).
    ImportDecl,
    /// One entry of an `import` line: `operator "+"(Int, Int)` (SPEC.md §1.5.1).
    ImportEntry,
    /// `intrinsic effect Name { supports { kinds } }` (SPEC.md §7.26.1).
    EffectDecl,
    /// `supports { kinds }` in an effect (SPEC.md §13.4).
    Supports,
    /// One deployable kind in a `supports` block.
    SupportsKind,
    /// `commit { }` in an effect: what runs when a command ends well
    /// (SPEC.md §7.32.2).
    Commit,
    /// `intrinsic operation Effect.name(params): Type { }` (SPEC.md §7.26.1).
    OperationDecl,
    /// `uses { Effect }` as the first member of a command (SPEC.md §7.26.3).
    Uses,
    /// One effect in a `uses` block.
    UsesEntry,
    /// `Effect.name(args)`: a call of an operation (SPEC.md §7.26.4).
    OperationCallExpr,
    /// A call of an operation as a statement of its own (SPEC.md §7.26.4).
    FunctionDo,
    /// `defer Effect.name(args)`: a call that runs after the command ended
    /// well (SPEC.md §7.32.3).
    FunctionDefer,
    /// `name is none` in an expression of a function (SPEC.md §7.27.3).
    IsNoneExpr,
    /// `lifecycle is Draft or Placed`: a test of the states (SPEC.md §7.7).
    IsStatesExpr,
    /// `option else fallback` (SPEC.md §7.27.8).
    ElseExpr,
    /// `x.name(args)`: a call of an action of the aggregate in a let of a
    /// command with effects (SPEC.md §7.28.2).
    ActionCallExpr,
    /// `is A or B or ...` after the name of a value: a choice (SPEC.md
    /// §7.29.2).
    ChoiceCases,
    /// `when name { is Case { ... } ... }` (SPEC.md §7.29.5).
    WhenStmt,
    /// One `is Case { ... }` of a `when`.
    WhenArm,
    /// `lines[key].drop()`: an owned entity leaves through a deletion.
    DropMember,
    /// `parcels[key].` followed by a change, after `lines[key].` (SPEC.md
    /// §7.14.10): one entity of a list of an entity.
    NestedLine,
    /// `parcels[key].drop()` after `lines[key].` (SPEC.md §7.14.10).
    NestedDrop,
    /// `value |> name(args)`: a call written as a chain (SPEC.md §7.38).
    PipeExpr,
    /// `lambda a, b => expression` (SPEC.md §7.39).
    LambdaExpr,
    /// One name of a lambda, with its type when written.
    LambdaParam,
    /// `a.field(args)`: a call of the function a value keeps in its field
    /// (SPEC.md §7.50.3).
    FieldCallExpr,
    /// A member or construct that holds a syntax error; dropped from checks.
    Error,
}

const ALL: [SyntaxKind; 155] = {
    use SyntaxKind::*;
    [
        Whitespace,
        Comment,
        DocComment,
        UpperName,
        LowerName,
        Keyword,
        Integer,
        Decimal,
        String,
        LeftBrace,
        RightBrace,
        LeftParen,
        RightParen,
        LeftBracket,
        RightBracket,
        LeftAngle,
        RightAngle,
        Comma,
        Colon,
        ColonEquals,
        Dot,
        Pipe,
        PipeArrow,
        FatArrow,
        Arrow,
        EqualEqual,
        Equals,
        NotEquals,
        LessEquals,
        GreaterEquals,
        Plus,
        Minus,
        Star,
        ErrorToken,
        SourceFile,
        ValueDecl,
        ShapeDecl,
        ShapeSignature,
        ShapeConstant,
        ConstantDecl,
        ConstantExpr,
        EnumerationDecl,
        EnumerationCase,
        AggregateDecl,
        EntityDecl,
        UnsupportedDecl,
        Field,
        Type,
        TypeArgs,
        TypeParameters,
        TypeParameter,
        TypeDecl,
        StateDim,
        StateCase,
        StateSet,
        UnsupportedClause,
        Invariant,
        ActionDecl,
        ParamList,
        Param,
        Marker,
        ConstructorDecl,
        DeletionDecl,
        ConstructorReturn,
        ConstructLiteral,
        PrivateMarker,
        Call,
        Move,
        Supplies,
        FieldInit,
        Assign,
        ListEdit,
        StartState,
        LineMember,
        EachMember,
        ForEach,
        Where,
        IfMember,
        IfCond,
        ElseClause,
        QuantExpr,
        LineIsExpr,
        Condition,
        ImpliesExpr,
        OrExpr,
        AndExpr,
        NotExpr,
        IsExpr,
        LiteralExpr,
        ParenExpr,
        CommandDecl,
        LetMember,
        CallMember,
        ArgList,
        Literal,
        ListLiteral,
        RecordLiteral,
        RecordField,
        ValueInvariant,
        ValueCondition,
        Requires,
        RequiresRule,
        Ensures,
        Invariants,
        FunctionVar,
        FunctionAssign,
        FunctionFor,
        ForBound,
        FunctionRepeat,
        FunctionDecl,
        FunctionLet,
        FunctionResult,
        ComputedAssign,
        ComputedInit,
        StateDecl,
        Transitions,
        Transition,
        BinaryExpr,
        UnaryExpr,
        FieldExpr,
        WithExpr,
        RecordExpr,
        FieldValue,
        ListExpr,
        CallExpr,
        NameExpr,
        ValueLiteral,
        GroupExpr,
        ImportDecl,
        ImportEntry,
        EffectDecl,
        Supports,
        SupportsKind,
        Commit,
        OperationDecl,
        Uses,
        UsesEntry,
        OperationCallExpr,
        FunctionDo,
        FunctionDefer,
        IsNoneExpr,
        IsStatesExpr,
        ElseExpr,
        ActionCallExpr,
        ChoiceCases,
        WhenStmt,
        WhenArm,
        DropMember,
        NestedLine,
        NestedDrop,
        PipeExpr,
        LambdaExpr,
        LambdaParam,
        FieldCallExpr,
        Error,
    ]
};

impl SyntaxKind {
    pub fn is_trivia(self) -> bool {
        matches!(
            self,
            SyntaxKind::Whitespace
                | SyntaxKind::Comment
                | SyntaxKind::DocComment
                | SyntaxKind::ErrorToken
        )
    }

    pub fn is_comment(self) -> bool {
        matches!(self, SyntaxKind::Comment | SyntaxKind::DocComment)
    }

    pub fn is_expr(self) -> bool {
        use SyntaxKind::*;
        matches!(
            self,
            ImpliesExpr
                | OrExpr
                | AndExpr
                | NotExpr
                | IsExpr
                | QuantExpr
                | LineIsExpr
                | LiteralExpr
                | ParenExpr
        )
    }
}

impl From<TokenKind> for SyntaxKind {
    fn from(kind: TokenKind) -> Self {
        match kind {
            TokenKind::Whitespace => SyntaxKind::Whitespace,
            TokenKind::Comment => SyntaxKind::Comment,
            TokenKind::DocComment => SyntaxKind::DocComment,
            TokenKind::UpperName => SyntaxKind::UpperName,
            TokenKind::LowerName => SyntaxKind::LowerName,
            TokenKind::Keyword(_) => SyntaxKind::Keyword,
            TokenKind::Integer => SyntaxKind::Integer,
            TokenKind::Decimal => SyntaxKind::Decimal,
            TokenKind::String => SyntaxKind::String,
            TokenKind::LeftBrace => SyntaxKind::LeftBrace,
            TokenKind::RightBrace => SyntaxKind::RightBrace,
            TokenKind::LeftParen => SyntaxKind::LeftParen,
            TokenKind::RightParen => SyntaxKind::RightParen,
            TokenKind::LeftBracket => SyntaxKind::LeftBracket,
            TokenKind::RightBracket => SyntaxKind::RightBracket,
            TokenKind::LeftAngle => SyntaxKind::LeftAngle,
            TokenKind::RightAngle => SyntaxKind::RightAngle,
            TokenKind::Comma => SyntaxKind::Comma,
            TokenKind::Colon => SyntaxKind::Colon,
            TokenKind::ColonEquals => SyntaxKind::ColonEquals,
            TokenKind::Dot => SyntaxKind::Dot,
            TokenKind::Pipe => SyntaxKind::Pipe,
            TokenKind::PipeArrow => SyntaxKind::PipeArrow,
            TokenKind::FatArrow => SyntaxKind::FatArrow,
            TokenKind::Arrow => SyntaxKind::Arrow,
            TokenKind::EqualEqual => SyntaxKind::EqualEqual,
            TokenKind::Equals => SyntaxKind::Equals,
            TokenKind::NotEquals => SyntaxKind::NotEquals,
            TokenKind::LessEquals => SyntaxKind::LessEquals,
            TokenKind::GreaterEquals => SyntaxKind::GreaterEquals,
            TokenKind::Plus => SyntaxKind::Plus,
            TokenKind::Minus => SyntaxKind::Minus,
            TokenKind::Star => SyntaxKind::Star,
            TokenKind::Error => SyntaxKind::ErrorToken,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EntiaLanguage {}

impl rowan::Language for EntiaLanguage {
    type Kind = SyntaxKind;

    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        ALL.get(usize::from(raw.0))
            .copied()
            .unwrap_or(SyntaxKind::Error)
    }

    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        rowan::SyntaxKind(kind as u16)
    }
}

pub type SyntaxNode = rowan::SyntaxNode<EntiaLanguage>;
pub type SyntaxToken = rowan::SyntaxToken<EntiaLanguage>;
pub type SyntaxElement = rowan::SyntaxElement<EntiaLanguage>;

#[cfg(test)]
mod tests {
    use super::*;
    use rowan::Language;

    #[test]
    fn raw_round_trip() {
        for (i, kind) in ALL.iter().enumerate() {
            assert_eq!(*kind as usize, i);
            assert_eq!(
                EntiaLanguage::kind_from_raw(EntiaLanguage::kind_to_raw(*kind)),
                *kind
            );
        }
    }
}
