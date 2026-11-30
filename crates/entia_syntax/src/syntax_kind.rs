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
    LeftAngle,
    RightAngle,
    Comma,
    Colon,
    Dot,
    Pipe,
    Arrow,
    EqualEqual,
    Equals,
    /// Text the lexer reported (SPEC.md §2.7). Skipped by the parser.
    ErrorToken,
    // Nodes.
    SourceFile,
    ValueDecl,
    EntityDecl,
    /// A declaration of a reserved kind (SPEC.md §9).
    UnsupportedDecl,
    Field,
    Type,
    TypeArgs,
    StateDim,
    StateCase,
    Transitions,
    Transition,
    StateSet,
    Guard,
    /// An entity or transition clause that is not supported yet (SPEC.md §9).
    UnsupportedClause,
    Invariant,
    /// `action Entity.name(params) ...` (SPEC.md §7.12).
    ActionDecl,
    ParamList,
    Param,
    /// `new` or `delete` after an action's parameters.
    Marker,
    /// `private` in front of `action` (SPEC.md §7.13).
    PrivateMarker,
    /// `name(arg, ...)`: a call of a private action (SPEC.md §7.13.2).
    Call,
    /// `d: A | B -> C { field: param, }` in a change action.
    Move,
    /// `{ field: param, }` after a move or a start state.
    Supplies,
    /// `field: param` inside supplies, or a field set by a `new` action.
    FieldInit,
    /// `field = param`.
    Assign,
    /// `field.append(param)`.
    ListEdit,
    /// `d: State { ... }` in a `new` action.
    StartState,
    /// The single tag expression (with its comma) in an invariant body.
    Condition,
    ImpliesExpr,
    OrExpr,
    AndExpr,
    NotExpr,
    IsExpr,
    LiteralExpr,
    ParenExpr,
    /// A member or construct that holds a syntax error; dropped from checks.
    Error,
}

const ALL: [SyntaxKind; 59] = {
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
        LeftAngle,
        RightAngle,
        Comma,
        Colon,
        Dot,
        Pipe,
        Arrow,
        EqualEqual,
        Equals,
        ErrorToken,
        SourceFile,
        ValueDecl,
        EntityDecl,
        UnsupportedDecl,
        Field,
        Type,
        TypeArgs,
        StateDim,
        StateCase,
        Transitions,
        Transition,
        StateSet,
        Guard,
        UnsupportedClause,
        Invariant,
        ActionDecl,
        ParamList,
        Param,
        Marker,
        PrivateMarker,
        Call,
        Move,
        Supplies,
        FieldInit,
        Assign,
        ListEdit,
        StartState,
        Condition,
        ImpliesExpr,
        OrExpr,
        AndExpr,
        NotExpr,
        IsExpr,
        LiteralExpr,
        ParenExpr,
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
            ImpliesExpr | OrExpr | AndExpr | NotExpr | IsExpr | LiteralExpr | ParenExpr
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
            TokenKind::LeftAngle => SyntaxKind::LeftAngle,
            TokenKind::RightAngle => SyntaxKind::RightAngle,
            TokenKind::Comma => SyntaxKind::Comma,
            TokenKind::Colon => SyntaxKind::Colon,
            TokenKind::Dot => SyntaxKind::Dot,
            TokenKind::Pipe => SyntaxKind::Pipe,
            TokenKind::Arrow => SyntaxKind::Arrow,
            TokenKind::EqualEqual => SyntaxKind::EqualEqual,
            TokenKind::Equals => SyntaxKind::Equals,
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
