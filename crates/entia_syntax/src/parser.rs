//! Error-tolerant recursive-descent parser (SPEC.md §3) that builds a lossless
//! rowan tree. Every token, trivia included, ends up in the tree.
//!
//! Error handling (SPEC.md §3.3, §3.4):
//! - Each member (field, state dimension, state, transition, invariant,
//!   condition) and the declaration header run in a *scope*. The first syntax
//!   error in a scope puts it in failed mode: later expectations are no-ops,
//!   and at the end of the member the parser skips to the next `,` or `}` at
//!   the same depth. A failed member becomes an `Error` node, which lowering
//!   drops from all later checks.
//! - Syntax errors in a scope that also contains a lexer-reported token are
//!   dropped: the lexical diagnostic is the root cause.
//! - A member ends at the end of its line (SPEC.md §3); `,` separates two
//!   members on one line. A `,` at the end of a line or before `}` is
//!   `E0100`; parsing continues as if it were not there.

use crate::lexer::{Keyword, Token, TokenKind};
use crate::syntax_kind::{SyntaxKind, SyntaxNode};
use entia_diagnostics::{Code, Diagnostic, Fix, Position, Span};
use rowan::{Checkpoint, GreenNode, GreenNodeBuilder};

/// The result of parsing one file.
#[derive(Debug, Clone)]
pub struct Parse {
    pub green: GreenNode,
    pub diagnostics: Vec<Diagnostic>,
}

impl Parse {
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }
}

/// Parses the tokens of one file. `truncated` is set when the file was not
/// valid UTF-8 and only its valid prefix was lexed; syntax errors are then not
/// reported (SPEC.md §3.4).
pub fn parse(file: &str, tokens: &[Token], truncated: bool) -> Parse {
    let eof = tokens
        .last()
        .map(|t| t.span.end)
        .unwrap_or(Position { line: 1, column: 1 });
    let mut p = Parser {
        file,
        tokens,
        pos: 0,
        builder: GreenNodeBuilder::new(),
        scopes: Vec::new(),
        out: Vec::new(),
        last_end: Position { line: 1, column: 1 },
        eof,
        nesting: 0,
        member_failed: false,
        statement_returns: false,
        statement_repeats: false,
        block_broken: false,
        member_start: 0,
        intrinsic: false,
        in_command: false,
        command_result: false,
    };
    p.source_file();
    let mut diagnostics = p.out;
    if truncated {
        diagnostics.retain(|d| d.code != Code::UnexpectedToken.id());
    }
    Parse {
        green: p.builder.finish(),
        diagnostics,
    }
}

#[derive(Default)]
struct Scope {
    errors: Vec<Diagnostic>,
    failed: bool,
    lexical: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NameClass {
    Upper,
    Lower,
}

impl NameClass {
    fn kind(self) -> TokenKind {
        match self {
            NameClass::Upper => TokenKind::UpperName,
            NameClass::Lower => TokenKind::LowerName,
        }
    }

    fn describe(self) -> &'static str {
        match self {
            NameClass::Upper => "an UpperName",
            NameClass::Lower => "a lowerName",
        }
    }
}

fn is_name(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::UpperName | TokenKind::LowerName)
}

fn words(name: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut current = String::new();
    for c in name.chars() {
        if c.is_ascii_uppercase() && !current.is_empty() {
            out.push(std::mem::take(&mut current));
        }
        current.push(c.to_ascii_lowercase());
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

fn capitalize(word: &str) -> String {
    let mut chars = word.chars();
    match chars.next() {
        Some(first) => first.to_ascii_uppercase().to_string() + chars.as_str(),
        None => String::new(),
    }
}

/// Rewrites a name into another lexical class (SPEC.md §3.4), when possible.
fn convert_name(name: &str, class: NameClass) -> Option<String> {
    let words = words(name);
    if words.is_empty() || !words[0].starts_with(|c: char| c.is_ascii_lowercase()) {
        return None;
    }
    let converted = match class {
        NameClass::Upper => words.iter().map(|w| capitalize(w)).collect(),
        NameClass::Lower => {
            let mut s = words[0].clone();
            s.extend(words[1..].iter().map(|w| capitalize(w)));
            s
        }
    };
    (converted != name).then_some(converted)
}

fn is_declaration_keyword(kind: TokenKind) -> bool {
    use Keyword::*;
    matches!(
        kind,
        TokenKind::Keyword(
            Aggregate
                | Entity
                | Action
                | Function
                | Query
                | Command
                | Job
                | Event
                | Screen
                | Component
                | Permission
        )
    )
}

fn is_unsupported_member(kind: TokenKind) -> bool {
    use Keyword::*;
    matches!(kind, TokenKind::Keyword(In | Rule | Scope))
}

/// The future audit clause (`audit full`, SPEC.md §9): `audit` is not
/// reserved (§2.4), so it is a clause only as a member that is not a field,
/// a name and then no `:`.
fn at_audit_clause(p: &Parser<'_>) -> bool {
    p.at_marker("audit") && p.nth_kind(1) != Some(TokenKind::Colon)
}

fn keyword_text(kind: TokenKind, text: &str) -> String {
    match kind {
        TokenKind::Keyword(_) => format!("keyword `{text}`"),
        _ => format!("`{text}`"),
    }
}

struct Parser<'a> {
    file: &'a str,
    tokens: &'a [Token],
    pos: usize,
    builder: GreenNodeBuilder<'static>,
    scopes: Vec<Scope>,
    out: Vec<Diagnostic>,
    last_end: Position,
    eof: Position,
    /// Open `(` and `[` of the argument being parsed (SPEC.md §7.16.3), so
    /// that recovery skips the whole broken member.
    nesting: usize,
    /// Whether the member parsed last was dropped for a syntax error.
    member_failed: bool,
    /// The statement of a function just parsed returns on every path.
    statement_returns: bool,
    /// The statement just parsed is a `repeat` (SPEC.md §7.51).
    statement_repeats: bool,
    /// A statement of the function being parsed had a syntax error.
    block_broken: bool,
    /// The index of the first token of the member being parsed.
    member_start: usize,
    /// The declaration being parsed starts with `intrinsic` (SPEC.md §7.21).
    intrinsic: bool,
    /// The statements being parsed are the body of a command with effects
    /// (SPEC.md §7.26.4).
    in_command: bool,
    /// The command being parsed gives a value (SPEC.md §7.52.1).
    command_result: bool,
}

type Item = fn(&mut Parser<'_>) -> SyntaxKind;

impl Parser<'_> {
    // ---- token access -------------------------------------------------

    fn is_trivia(token: &Token) -> bool {
        matches!(
            token.kind,
            TokenKind::Whitespace | TokenKind::Comment | TokenKind::DocComment | TokenKind::Error
        )
    }

    fn nth_token(&self, n: usize) -> Option<&Token> {
        self.tokens[self.pos..]
            .iter()
            .filter(|t| !Self::is_trivia(t))
            .nth(n)
    }

    fn peek(&self) -> Option<&Token> {
        self.nth_token(0)
    }

    fn peek_kind(&self) -> Option<TokenKind> {
        self.peek().map(|t| t.kind)
    }

    fn nth_kind(&self, n: usize) -> Option<TokenKind> {
        self.nth_token(n).map(|t| t.kind)
    }

    fn failed(&self) -> bool {
        self.scopes.last().is_some_and(|s| s.failed)
    }

    /// Whether the next significant token has this kind (never in failed mode).
    fn at(&self, kind: TokenKind) -> bool {
        !self.failed() && self.peek_kind() == Some(kind)
    }

    fn at_keyword(&self, keyword: Keyword) -> bool {
        self.at(TokenKind::Keyword(keyword))
    }

    fn skip_trivia(&mut self) {
        while let Some(token) = self.tokens.get(self.pos) {
            if !Self::is_trivia(token) {
                break;
            }
            if token.kind == TokenKind::Error
                && let Some(scope) = self.scopes.last_mut()
            {
                scope.lexical = true;
            }
            self.builder.token(
                rowan::SyntaxKind(SyntaxKind::from(token.kind) as u16),
                &token.text,
            );
            self.pos += 1;
        }
    }

    fn bump(&mut self) {
        self.skip_trivia();
        if let Some(token) = self.tokens.get(self.pos) {
            self.builder.token(
                rowan::SyntaxKind(SyntaxKind::from(token.kind) as u16),
                &token.text,
            );
            self.last_end = token.span.end;
            self.pos += 1;
        }
    }

    fn start_node(&mut self, kind: SyntaxKind) {
        self.skip_trivia();
        self.builder.start_node(rowan::SyntaxKind(kind as u16));
    }

    fn finish_node(&mut self) {
        self.builder.finish_node();
    }

    fn checkpoint(&mut self) -> Checkpoint {
        self.skip_trivia();
        self.builder.checkpoint()
    }

    fn wrap(&mut self, checkpoint: Checkpoint, kind: SyntaxKind) {
        self.builder
            .start_node_at(checkpoint, rowan::SyntaxKind(kind as u16));
        self.builder.finish_node();
    }

    // ---- diagnostics --------------------------------------------------

    fn current_span(&self) -> Span {
        match self.peek() {
            Some(t) => t.span,
            None => Span {
                start: self.eof,
                end: self.eof,
            },
        }
    }

    fn found(&self) -> String {
        match self.peek() {
            Some(t) => keyword_text(t.kind, &t.text),
            None => "end of file".to_string(),
        }
    }

    /// Records a diagnostic in the innermost scope (or the output).
    fn push(&mut self, diagnostic: Diagnostic) {
        match self.scopes.last_mut() {
            Some(scope) => scope.errors.push(diagnostic),
            None => self.out.push(diagnostic),
        }
    }

    /// Reports `E0100` at the next token and enters failed mode.
    fn error_unexpected(&mut self, expected: &str) {
        self.error_unexpected_with(expected, None);
    }

    fn error_unexpected_with(&mut self, expected: &str, fix: Option<Fix>) {
        if self.failed() {
            return;
        }
        // A member ends at the end of its line (SPEC.md §3): what is missing
        // is missing there, not at the start of the next line.
        let line_ended = self.nesting == 0
            && expected != "`}`"
            && self.pos > self.member_start
            && self.on_new_line();
        let (found, span) = if line_ended {
            let at = Span {
                start: self.last_end,
                end: self.last_end,
            };
            ("the end of the line".to_string(), at)
        } else {
            (self.found(), self.current_span())
        };
        let diagnostic = Diagnostic::new(
            Code::UnexpectedToken,
            self.file,
            span,
            format!("expected {expected}, found {found}"),
        )
        .with_expected(expected)
        .with_found(found)
        .with_fix(fix);
        self.push(diagnostic);
        if let Some(scope) = self.scopes.last_mut() {
            scope.failed = true;
        }
    }

    /// A `,` at the end of a line or before `}` (SPEC.md §3): an ordinary
    /// `E0100`. The comma is skipped and parsing goes on as if the line
    /// ended there.
    fn comma_after_member(&mut self, span: Span) {
        let diagnostic = Diagnostic::new(
            Code::UnexpectedToken,
            self.file,
            span,
            "expected the end of the line, found `,`",
        )
        .with_expected("the end of the line")
        .with_found("`,`");
        self.push(diagnostic);
    }

    fn not_supported(&mut self, what: &str) {
        let span = self.current_span();
        let name = self.peek().map(|t| t.text.clone()).unwrap_or_default();
        let diagnostic = Diagnostic::new(
            Code::NotYetSupported,
            self.file,
            span,
            format!("{what} `{name}` is not supported yet in the aggregates track"),
        )
        .with_found(name);
        self.push(diagnostic);
    }

    /// Reports `E0900` for a reserved construct at `span` (SPEC.md §9).
    fn reserved(&mut self, span: Span, construct: &str, message: &str) {
        let diagnostic =
            Diagnostic::new(Code::NotYetSupported, self.file, span, message).with_found(construct);
        self.push(diagnostic);
    }

    /// The significant tokens from here to the end of the member: up to a
    /// line break that does not follow an operator, `,` or an open paren,
    /// or, with `brace`, up to the `{` that starts a block. Brackets nest.
    fn member_rest(&self, brace: bool) -> Vec<&Token> {
        let mut out: Vec<&Token> = Vec::new();
        let mut depth = 0usize;
        for (k, t) in self.tokens[self.pos..].iter().enumerate() {
            match t.kind {
                TokenKind::Comment | TokenKind::DocComment | TokenKind::Error => continue,
                TokenKind::Whitespace => {
                    // A line that starts with `|>` continues the one before
                    // it (SPEC.md §7.38).
                    let chained = self.tokens[self.pos + k + 1..]
                        .iter()
                        .find(|t| !Self::is_trivia(t))
                        .is_some_and(|t| t.kind == TokenKind::PipeArrow);
                    let continues = chained
                        || out.last().is_some_and(|l| {
                            matches!(
                                l.kind,
                                TokenKind::Keyword(
                                    Keyword::And | Keyword::Or | Keyword::Not | Keyword::Implies
                                ) | TokenKind::LeftParen
                                    | TokenKind::LeftBracket
                                    | TokenKind::Comma
                                    | TokenKind::Plus
                                    | TokenKind::Minus
                                    | TokenKind::Star
                                    | TokenKind::Equals
                                    | TokenKind::NotEquals
                                    | TokenKind::LessEquals
                                    | TokenKind::GreaterEquals
                                    | TokenKind::LeftAngle
                                    | TokenKind::RightAngle
                                    | TokenKind::PipeArrow
                            )
                        });
                    if !brace
                        && depth == 0
                        && t.text.contains('\n')
                        && !continues
                        && !out.is_empty()
                    {
                        break;
                    }
                }
                TokenKind::LeftBrace | TokenKind::RightBrace if depth == 0 => break,
                // Members on one line may still be parted by commas.
                TokenKind::Comma if depth == 0 && !brace => break,
                TokenKind::LeftParen | TokenKind::LeftBracket => {
                    depth += 1;
                    out.push(t);
                }
                TokenKind::RightParen | TokenKind::RightBracket => {
                    depth = depth.saturating_sub(1);
                    out.push(t);
                }
                _ => out.push(t),
            }
        }
        out
    }

    /// Whether the value after `:=` is one name alone (the form that
    /// passes a parameter on), not an expression.
    fn bare_name_ahead(&self) -> bool {
        matches!(self.member_rest(false).as_slice(), [t] if t.kind == TokenKind::LowerName)
    }

    /// Whether the condition from here (to the end of the member, or with
    /// `brace` to its block) reads data rather than state tags (SPEC.md
    /// §7.12.1): a state condition is made only of `name is States`,
    /// `all` / `any` / `no list.dimension is States`, `not`, `and`, `or`,
    /// `implies`, `true`, `false` and parentheses.
    fn at_marker(&self, text: &str) -> bool {
        !self.failed()
            && self
                .peek()
                .is_some_and(|t| t.kind == TokenKind::LowerName && t.text == text)
    }

    fn begin(&mut self) {
        self.scopes.push(Scope::default());
    }

    /// Closes a scope; returns whether it failed. Its diagnostics move to the
    /// enclosing scope unless a lexer-reported token was inside it.
    fn end(&mut self) -> bool {
        let scope = self.scopes.pop().expect("balanced scopes");
        if !scope.lexical {
            match self.scopes.last_mut() {
                Some(outer) => outer.errors.extend(scope.errors),
                None => self.out.extend(scope.errors),
            }
        }
        scope.failed
    }

    // ---- expectations -------------------------------------------------

    fn expect(&mut self, kind: TokenKind, expected: &str) -> bool {
        if self.failed() {
            return false;
        }
        if self.peek_kind() == Some(kind) {
            self.bump();
            true
        } else {
            self.error_unexpected(expected);
            false
        }
    }

    /// `:=`, which sets a value (SPEC.md §3.5). The `:` and `=` of earlier
    /// versions get a fix to `:=`.
    fn expect_fill(&mut self) -> bool {
        if self.failed() {
            return false;
        }
        match self.peek() {
            Some(t) if t.kind == TokenKind::ColonEquals => {
                self.bump();
                true
            }
            Some(t) if matches!(t.kind, TokenKind::Colon | TokenKind::Equals) => {
                let fix = Fix::replace(t.span, ":=");
                self.error_unexpected_with("`:=` (a value is set with `:=`)", Some(fix));
                false
            }
            _ => {
                self.error_unexpected("`:=`");
                false
            }
        }
    }

    fn expect_name(&mut self, class: NameClass) -> bool {
        if self.failed() {
            return false;
        }
        match self.peek() {
            Some(t) if t.kind == class.kind() => {
                self.bump();
                true
            }
            Some(t) if is_name(t.kind) => {
                let fix = convert_name(&t.text, class).map(|text| Fix::replace(t.span, text));
                self.error_unexpected_with(class.describe(), fix);
                false
            }
            _ => {
                self.error_unexpected(class.describe());
                false
            }
        }
    }

    /// Skips the rest of a broken member: up to the next line at depth 0 or
    /// a `}` (not consumed). A `,` at depth 0 is consumed and ends it too.
    fn recover(&mut self, open: usize) {
        let mut depth = open;
        while let Some(kind) = self.nth_kind(0) {
            match kind {
                TokenKind::Comma if depth == 0 => {
                    self.bump();
                    return;
                }
                TokenKind::RightBrace if depth == 0 => return,
                _ if depth == 0 && self.pos > self.member_start && self.on_new_line() => return,
                TokenKind::LeftBrace | TokenKind::LeftParen | TokenKind::LeftBracket => depth += 1,
                // A `)` whose `(` was consumed before the error (a broken
                // call or list edit) belongs to the broken member.
                TokenKind::RightBrace | TokenKind::RightParen | TokenKind::RightBracket => {
                    depth = depth.saturating_sub(1)
                }
                _ => {}
            }
            self.bump();
        }
    }

    /// Skips tokens up to (not including) one of `stops` at depth 0.
    fn skip_until(&mut self, stops: &[TokenKind]) {
        let mut depth = 0usize;
        let mut moved = false;
        while let Some(kind) = self.nth_kind(0) {
            if depth == 0
                && (stops.contains(&kind)
                    || kind == TokenKind::RightBrace
                    || moved && self.on_new_line())
            {
                return;
            }
            moved = true;
            match kind {
                TokenKind::LeftBrace | TokenKind::LeftParen => depth += 1,
                TokenKind::RightBrace | TokenKind::RightParen => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.bump();
        }
    }

    // ---- lists and members --------------------------------------------

    /// Parses members up to the closing `}` (not consumed). Returns the start
    /// position of each member.
    fn list(&mut self, item: Item) -> Vec<Span> {
        let mut starts = Vec::new();
        loop {
            match self.peek_kind() {
                None | Some(TokenKind::RightBrace) => return starts,
                Some(_) => {
                    starts.push(self.current_span());
                    self.member(item);
                }
            }
        }
    }

    /// Whether the next significant token starts on a later line than the
    /// last consumed one.
    fn on_new_line(&self) -> bool {
        self.peek()
            .is_some_and(|t| t.span.start.line > self.last_end.line)
    }

    /// One member, in its own scope (module docs). A member ends at the end
    /// of its line: the next member starts on a new line, or the list ends
    /// with `}` (SPEC.md §3). Two members on one line are separated by `,`;
    /// a `,` at the end of a line or before `}` is `E0100`.
    fn member(&mut self, item: Item) {
        let checkpoint = self.checkpoint();
        self.begin();
        let base = self.nesting;
        let outer_start = std::mem::replace(&mut self.member_start, self.pos);
        let kind = item(self);
        if !self.failed() {
            match self.peek() {
                None => {}
                Some(t) if t.kind == TokenKind::RightBrace => {}
                // `,` separates two members written on one line; at the end of
                // a line or before `}` it is `E0100`.
                Some(t) if t.kind == TokenKind::Comma => {
                    let span = t.span;
                    self.bump();
                    let separates = self.peek().is_some_and(|next| {
                        next.kind != TokenKind::RightBrace && next.span.start.line == span.end.line
                    });
                    if !separates {
                        self.comma_after_member(span);
                    }
                }
                Some(_) if self.on_new_line() => {}
                Some(_) => self.error_unexpected("`,` or the end of the line"),
            }
        }
        if self.failed() {
            self.recover(self.nesting - base);
        }
        self.nesting = base;
        self.member_start = outer_start;
        let failed = self.end();
        self.member_failed = failed;
        self.wrap(checkpoint, if failed { SyntaxKind::Error } else { kind });
    }

    /// Ends a braced body: expects `}`.
    fn close_brace(&mut self) {
        self.expect(TokenKind::RightBrace, "`}`");
    }

    // ---- file and declarations ----------------------------------------

    fn source_file(&mut self) {
        self.builder
            .start_node(rowan::SyntaxKind(SyntaxKind::SourceFile as u16));
        // `import` lines come first (SPEC.md §1.5.2).
        while self.peek_kind() == Some(TokenKind::Keyword(Keyword::Import)) {
            self.import_decl();
        }
        let file_name = self.file.rsplit('/').next();
        let imports_file = matches!(file_name, Some("imports.entia" | "imports.shared.entia"));
        match self.peek_kind() {
            // `imports.entia` holds nothing but `import` lines.
            None if imports_file => {}
            Some(_) if imports_file => {
                let span = self.current_span();
                self.out.push(Diagnostic::new(
                    Code::OneDeclarationPerFile,
                    self.file,
                    span,
                    format!(
                        "`{}` holds only `import` lines; move this declaration to its own file",
                        file_name.unwrap_or_default()
                    ),
                ));
                self.start_node(SyntaxKind::Error);
                while self.peek().is_some() {
                    self.bump();
                }
                self.finish_node();
            }
            None => {
                let start = Position { line: 1, column: 1 };
                self.out.push(Diagnostic::new(
                    Code::OneDeclarationPerFile,
                    self.file,
                    Span { start, end: start },
                    "the file holds no declaration; it must hold exactly one",
                ));
            }
            Some(_) => self.declaration(),
        }
        if let Some(token) = self.peek().cloned() {
            if is_declaration_keyword(token.kind)
                || self.at_private_action()
                || (self.at_marker("value") && self.nth_kind(1).is_some_and(is_name))
            {
                self.out.push(Diagnostic::new(
                    Code::OneDeclarationPerFile,
                    self.file,
                    token.span,
                    "a file holds exactly one declaration; move this one to its own file",
                ));
            } else {
                self.out.push(
                    Diagnostic::new(
                        Code::UnexpectedToken,
                        self.file,
                        token.span,
                        format!(
                            "expected end of file, found {}",
                            keyword_text(token.kind, &token.text)
                        ),
                    )
                    .with_expected("end of file")
                    .with_found(keyword_text(token.kind, &token.text)),
                );
            }
            self.start_node(SyntaxKind::Error);
            while self.peek().is_some() {
                self.bump();
            }
            self.finish_node();
        }
        self.skip_trivia();
        self.finish_node();
    }

    /// `import folder { entries }`, one entry per line, also for a single
    /// entry (SPEC.md §1.5.1). The folder's names are `lowerName`s joined by
    /// `.`; an entry is a concept and a name, and for a function or an
    /// operator the types of its parameters: `operator "+"(Int, Int)`.
    fn import_decl(&mut self) {
        let checkpoint = self.checkpoint();
        self.begin();
        let line = self.peek().map(|t| t.span.start.line).unwrap_or(0);
        self.bump(); // import
        let mut open = false;
        if self.expect_name(NameClass::Lower) {
            while self.at(TokenKind::Dot) {
                self.bump();
                if !self.expect_name(NameClass::Lower) {
                    break;
                }
            }
            if self.failed() {
            } else if self.at(TokenKind::LeftBrace) {
                self.bump();
                open = true;
                while !self.failed() && self.peek().is_some() && !self.at(TokenKind::RightBrace) {
                    self.import_entry();
                }
                if self.expect(TokenKind::RightBrace, "`}`") {
                    open = false;
                }
            } else {
                self.error_unexpected(
                    "`{` and what to import, one entry per line, as in `import standard {` / `value Int` / `}`",
                );
            }
        }
        if self.failed() {
            // Skip the rest of the broken line, and of a block it opened.
            let mut depth = usize::from(open);
            while let Some(token) = self.peek() {
                if depth == 0 && token.span.start.line > line {
                    break;
                }
                match token.kind {
                    TokenKind::LeftBrace => depth += 1,
                    TokenKind::RightBrace => {
                        if depth == 0 {
                            self.bump();
                            break;
                        }
                        depth -= 1;
                    }
                    _ => {}
                }
                self.bump();
            }
        }
        let failed = self.end();
        // A broken line is dropped from the checks.
        self.wrap(
            checkpoint,
            if failed {
                SyntaxKind::Error
            } else {
                SyntaxKind::ImportDecl
            },
        );
    }

    /// One entry of an `import` line: `value Int`, `function length(String)`,
    /// `operator "+"(Int, Int)`, `function total()` (SPEC.md §1.5.1).
    fn import_entry(&mut self) {
        let checkpoint = self.checkpoint();
        const EXPECTED: &str = "what to import: a concept (`value`, `shape`, `state`, `entity`, `aggregate`, \
                                `enumeration`, `type`, `function`, `operator` or `effect`) and a \
                                name, as in `value Int`";
        let concept = match self.peek() {
            Some(t) => match t.kind {
                // `value` is a word with this meaning only here and where
                // a declaration starts (SPEC.md §2.4).
                TokenKind::LowerName if t.text == "value" => Some("value"),
                TokenKind::Keyword(Keyword::Aggregate) => Some("aggregate"),
                TokenKind::Keyword(Keyword::Entity) => Some("entity"),
                TokenKind::Keyword(Keyword::State) => Some("state"),
                TokenKind::Keyword(Keyword::Function) => Some("function"),
                TokenKind::LowerName if t.text == "shape" => Some("shape"),
                TokenKind::LowerName if t.text == "type" => Some("type"),
                TokenKind::LowerName if t.text == "operator" => Some("operator"),
                TokenKind::LowerName if t.text == "effect" => Some("effect"),
                TokenKind::LowerName if t.text == "constant" => Some("constant"),
                // `enumeration AuditOption` (SPEC.md §7.53.6).
                TokenKind::LowerName if t.text == "enumeration" => Some("enumeration"),
                _ => None,
            },
            None => None,
        };
        let Some(concept) = concept else {
            self.error_unexpected(EXPECTED);
            return;
        };
        self.bump();
        let named = match concept {
            "function" => self.expect_name(NameClass::Lower),
            "operator" => self.expect(TokenKind::String, "an operator in quotes, as in `\"+\"`"),
            // `constant Int.zero` (SPEC.md §7.42.4).
            "constant" => {
                self.expect_name(NameClass::Upper)
                    && self.expect(TokenKind::Dot, "`.` and the name of the constant")
                    && self.expect_name(NameClass::Lower)
            }
            _ => self.expect_name(NameClass::Upper),
        };
        if named && !matches!(concept, "function" | "operator") && self.at(TokenKind::LeftParen) {
            self.error_unexpected(
                "the end of the entry: only a function or an operator lists the types of its parameters",
            );
        }
        if named
            && matches!(concept, "function" | "operator")
            && self.expect(
                TokenKind::LeftParen,
                "`(` and the types of the parameters, as in `(Int, Int)`",
            )
        {
            if !self.at(TokenKind::RightParen) {
                // A parameter that takes a function is the word
                // `function` (SPEC.md §7.39.1).
                while if self.at_keyword(Keyword::Function) {
                    self.bump();
                    true
                } else {
                    self.expect_name(NameClass::Upper)
                } {
                    if self.at(TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
            }
            self.expect(TokenKind::RightParen, "`,` and a type, or `)`");
        }
        self.wrap(checkpoint, SyntaxKind::ImportEntry);
    }

    /// Whether the `n`th significant token from here is the word `text`.
    fn nth_marker(&self, n: usize, text: &str) -> bool {
        self.nth_token(n)
            .is_some_and(|t| t.kind == TokenKind::LowerName && t.text == text)
    }

    fn declaration(&mut self) {
        // `intrinsic` is a word with this meaning only here, before the
        // kind of a declaration the compiler provides (SPEC.md §7.21).
        if self.at_marker("intrinsic") {
            match self.nth_kind(1) {
                Some(TokenKind::LowerName) if self.nth_marker(1, "value") => {
                    self.intrinsic = true;
                    return self.decl(SyntaxKind::ValueDecl, value_member);
                }
                Some(TokenKind::Keyword(Keyword::Function)) => {
                    self.intrinsic = true;
                    return self.function_decl();
                }
                Some(TokenKind::LowerName)
                    if self.nth_marker(1, "operator")
                        && self.nth_kind(2) == Some(TokenKind::String) =>
                {
                    self.intrinsic = true;
                    return self.function_decl();
                }
                // `intrinsic shape Type { }`: a shape whose meaning the
                // compiler gives, one of the kinds (SPEC.md §7.21.6).
                Some(TokenKind::LowerName)
                    if self.nth_marker(1, "shape")
                        && self.nth_kind(2) == Some(TokenKind::UpperName) =>
                {
                    self.intrinsic = true;
                    return self.decl(SyntaxKind::ShapeDecl, shape_member);
                }
                // `type` is a word with this meaning only after
                // `intrinsic`: a type that takes types (SPEC.md §7.21.1).
                Some(TokenKind::LowerName)
                    if self.nth_marker(1, "type")
                        && self.nth_kind(2) == Some(TokenKind::UpperName) =>
                {
                    return self.type_decl();
                }
                // `effect` and `operation` are words with this meaning only
                // after `intrinsic` (SPEC.md §7.26.1).
                Some(TokenKind::LowerName)
                    if self.nth_marker(1, "effect")
                        && self.nth_kind(2) == Some(TokenKind::UpperName) =>
                {
                    self.intrinsic = true;
                    return self.effect_decl();
                }
                Some(TokenKind::LowerName)
                    if self.nth_marker(1, "operation")
                        && self.nth_kind(2) == Some(TokenKind::UpperName) =>
                {
                    return self.operation_decl();
                }
                // What an operation does, a word in front of `operation`
                // (SPEC.md §7.32.1).
                Some(TokenKind::LowerName)
                    if OPERATION_KINDS.iter().any(|k| self.nth_marker(1, k))
                        && self.nth_marker(2, "operation")
                        && self.nth_kind(3) == Some(TokenKind::UpperName) =>
                {
                    return self.operation_decl();
                }
                _ => {}
            }
        }
        match self.peek_kind() {
            // `effect Name { ... }` without `intrinsic`: parsed as one, so
            // that the checker reports it as reserved (SPEC.md §7.26.1).
            Some(TokenKind::LowerName)
                if self.at_marker("effect") && self.nth_kind(1) == Some(TokenKind::UpperName) =>
            {
                self.effect_decl()
            }
            // `value` is a word with this meaning only here and in an
            // import entry (SPEC.md §2.4): elsewhere it is a name.
            Some(TokenKind::LowerName) if self.at_marker("value") => {
                self.decl(SyntaxKind::ValueDecl, value_member)
            }
            Some(TokenKind::Keyword(Keyword::Aggregate)) => {
                self.decl(SyntaxKind::AggregateDecl, aggregate_member)
            }
            // `shape` is a word with this meaning only here (SPEC.md §7.18).
            Some(TokenKind::LowerName) if self.at_marker("shape") => {
                self.decl(SyntaxKind::ShapeDecl, shape_member)
            }
            Some(TokenKind::Keyword(Keyword::Entity)) => {
                self.decl(SyntaxKind::EntityDecl, entity_member)
            }
            // `state Name { start A { } ... }` (SPEC.md §7.1).
            Some(TokenKind::Keyword(Keyword::State)) => {
                self.decl(SyntaxKind::StateDecl, state_member)
            }
            Some(TokenKind::Keyword(Keyword::Action)) => self.action_decl(),
            Some(_) if self.at_private_action() => self.action_decl(),
            // `constructor` and `deletion` are words with this meaning only
            // here, before `Type.name` (SPEC.md §7.25).
            Some(TokenKind::LowerName)
                if (self.at_marker("constructor") || self.at_marker("deletion"))
                    && self.nth_kind(1) == Some(TokenKind::UpperName) =>
            {
                self.constructor_decl()
            }
            Some(TokenKind::LowerName)
                if self.at_marker("private")
                    && (self.nth_marker(1, "constructor") || self.nth_marker(1, "deletion"))
                    && self.nth_kind(2) == Some(TokenKind::UpperName) =>
            {
                self.constructor_decl()
            }
            Some(TokenKind::Keyword(Keyword::Command))
                if self.nth_kind(1) == Some(TokenKind::LowerName)
                    && self.nth_kind(2) == Some(TokenKind::LeftParen) =>
            {
                self.command_decl()
            }
            Some(TokenKind::Keyword(Keyword::Function)) => self.function_decl(),
            // `enumeration` is a word with this meaning only here, before
            // a name (SPEC.md §7.53.1).
            Some(TokenKind::LowerName)
                if self.at_marker("enumeration")
                    && self.nth_kind(1) == Some(TokenKind::UpperName) =>
            {
                self.decl(SyntaxKind::EnumerationDecl, enumeration_member)
            }
            // `constant` is a word with this meaning only here, before
            // `Type.name` (SPEC.md §7.42).
            Some(TokenKind::LowerName)
                if self.at_marker("constant") && self.nth_kind(1) == Some(TokenKind::UpperName) =>
            {
                self.constant_decl()
            }
            // `operator` is a word with this meaning only here, before the
            // quoted operator (SPEC.md §7.20).
            Some(TokenKind::LowerName)
                if self.at_marker("operator") && self.nth_kind(1) == Some(TokenKind::String) =>
            {
                self.function_decl()
            }
            Some(kind) if is_declaration_keyword(kind) => self.unsupported_decl(),
            // `operator +(...)`: the operator goes in quotes.
            Some(TokenKind::LowerName)
                if self.at_marker("operator")
                    && self.nth_kind(1).is_some_and(|k| {
                        k != TokenKind::LeftParen && k != TokenKind::LeftBrace
                    }) =>
            {
                self.start_node(SyntaxKind::Error);
                self.bump();
                let found = self.found();
                let fix = self
                    .peek()
                    .map(|t| Fix::replace(t.span, format!("\"{}\"", t.text)));
                self.out.push(
                    Diagnostic::new(
                        Code::UnexpectedToken,
                        self.file,
                        self.current_span(),
                        format!(
                            "expected the operator in quotes, as in `operator \"+\"(...)`, \
                             found {found}"
                        ),
                    )
                    .with_expected("the operator in quotes")
                    .with_found(found)
                    .with_fix(fix),
                );
                while self.peek().is_some() {
                    self.bump();
                }
                self.finish_node();
            }
            _ => {
                let found = self.found();
                self.out.push(
                    Diagnostic::new(
                        Code::UnexpectedToken,
                        self.file,
                        self.current_span(),
                        format!(
                            "expected `value`, `entity`, `aggregate`, or `action`, found {found}"
                        ),
                    )
                    .with_expected("`value`, `entity`, `aggregate`, or `action`")
                    .with_found(found),
                );
                self.start_node(SyntaxKind::Error);
                while self.peek().is_some() {
                    self.bump();
                }
                self.finish_node();
            }
        }
    }

    fn decl(&mut self, kind: SyntaxKind, item: Item) {
        self.start_node(kind);
        // The header runs in a scope so that a lexical error in it suppresses
        // syntax errors (SPEC.md §3.4). A bad name does not stop parsing.
        self.begin();
        if std::mem::take(&mut self.intrinsic) {
            self.bump(); // intrinsic
        }
        self.bump(); // keyword
        match self.peek().cloned() {
            Some(t) if t.kind == TokenKind::UpperName => self.bump(),
            Some(t) if is_name(t.kind) => {
                let fix =
                    convert_name(&t.text, NameClass::Upper).map(|text| Fix::replace(t.span, text));
                self.error_unexpected_with("an UpperName", fix);
                self.start_node(SyntaxKind::Error);
                self.bump();
                self.finish_node();
            }
            _ => self.error_unexpected("an UpperName"),
        }
        // `value Counted<Key: Value>`: the type parameters of a value
        // (SPEC.md §7.49.1).
        if kind == SyntaxKind::ValueDecl {
            self.type_parameters();
            if self.failed() {
                while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                    self.bump();
                }
            }
        }
        // `refines` is a word with this meaning only here, after the name
        // of a value (SPEC.md §7.23).
        // An enumeration always refines one base (SPEC.md §7.53.1).
        if kind == SyntaxKind::EnumerationDecl {
            if self.at_marker("refines") {
                self.bump();
                type_ref(self);
                if self.at_keyword(Keyword::And) || self.at_keyword(Keyword::Or) {
                    self.error_unexpected(
                        "`{`: an enumeration refines one type, as in `enumeration AuditOption \
                         refines String {`",
                    );
                }
            } else {
                self.error_unexpected(
                    "`refines` and the type the enumeration refines, as in `enumeration \
                     AuditOption refines String {`",
                );
            }
        }
        if kind == SyntaxKind::ValueDecl && self.at_marker("refines") {
            self.bump();
            type_ref(self);
            // `refines A and B`: a combination with rules (SPEC.md §7.31).
            while self.at_keyword(Keyword::And) {
                self.bump();
                type_ref(self);
            }
            if self.at_keyword(Keyword::Or) {
                self.mixed_combination(
                    "`refines` takes `and`, not `or`: a refinement adds rules to one value or \
                     to a combination of values; a choice is `value Name is A or B`",
                );
            }
        }
        // `value Hint is TooLow or TooHigh or Correct`: a choice (SPEC.md
        // §7.29.2); `value Employee is Person and Contact`: a combination
        // (SPEC.md §7.31).
        if kind == SyntaxKind::ValueDecl && self.at_keyword(Keyword::Is) {
            self.start_node(SyntaxKind::ChoiceCases);
            self.bump();
            type_ref(self);
            let word = if self.at_keyword(Keyword::And) {
                Keyword::And
            } else {
                Keyword::Or
            };
            while self.at_keyword(word) {
                self.bump();
                type_ref(self);
            }
            if self.at_keyword(Keyword::And) || self.at_keyword(Keyword::Or) {
                self.mixed_combination(
                    "`and` and `or` are not mixed in one declaration: declare the combination \
                     or the choice on its own and name it here",
                );
            }
            self.finish_node();
        }
        // `shape Ordered<Item: Type>`: the type parameter that stands for
        // the type that fits the shape (SPEC.md §7.24.1).
        if kind == SyntaxKind::ShapeDecl {
            self.type_parameters();
        }
        // Resume normal mode for the body.
        if let Some(scope) = self.scopes.last_mut() {
            scope.failed = false;
        }
        // A value without fields and a choice need no body (SPEC.md
        // §7.29.1, §7.29.2): the declaration ends with the file.
        let bodiless = kind == SyntaxKind::ValueDecl && self.peek_kind().is_none();
        if !bodiless && self.peek_kind() != Some(TokenKind::LeftBrace) {
            self.error_unexpected("`{`");
            self.start_node(SyntaxKind::Error);
            while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                self.bump();
            }
            self.finish_node();
        }
        let has_body = self.peek_kind() == Some(TokenKind::LeftBrace);
        if has_body {
            self.bump();
        }
        self.end();
        if has_body {
            self.list(item);
            if self.peek_kind() == Some(TokenKind::RightBrace) {
                self.bump();
            } else {
                self.error_unexpected("`}`");
            }
        }
        self.finish_node();
    }

    /// An `and` or `or` that cannot follow here (SPEC.md §7.31.1):
    /// reported, and the rest of the header is skipped up to the body.
    fn mixed_combination(&mut self, message: &str) {
        if !self.failed() {
            let found = self.found();
            self.push(
                Diagnostic::new(
                    Code::InvalidCombination,
                    self.file,
                    self.current_span(),
                    message.to_string(),
                )
                .with_found(found),
            );
        }
        self.start_node(SyntaxKind::Error);
        while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
            self.bump();
        }
        self.finish_node();
    }

    /// `action Aggregate.name(params) ...` (SPEC.md §3, §7.12). The header (up
    /// to the body's `{`, or all of a `delete` action) is one error unit: a
    /// syntax error in it wraps it in an `Error` node, which drops the action.
    /// `private` right in front of `action` (SPEC.md §7.13): a marker, not
    /// a keyword.
    fn at_private_action(&self) -> bool {
        self.peek()
            .is_some_and(|t| t.kind == TokenKind::LowerName && t.text == "private")
            && self.nth_kind(1) == Some(TokenKind::Keyword(Keyword::Action))
    }

    fn action_decl(&mut self) {
        self.start_node(SyntaxKind::ActionDecl);
        let header = self.checkpoint();
        self.begin();
        let private = self.at_private_action();
        if private {
            self.start_node(SyntaxKind::PrivateMarker);
            self.bump();
            self.finish_node();
        }
        self.bump(); // action
        self.expect_name(NameClass::Upper);
        self.expect(TokenKind::Dot, "`.`");
        self.expect_name(NameClass::Lower);
        self.params();
        // An action's rules are a `requires` block at the start of its
        // body (SPEC.md §7.12.1); nothing follows the parameters but `{`.
        if !self.failed() && !self.at(TokenKind::LeftBrace) {
            self.error_unexpected("`{`");
        }
        let failed = self.failed();
        if failed {
            // Skip the rest of the header; a body after it is still parsed.
            while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                self.bump();
            }
        }
        self.end();
        if failed {
            self.wrap(header, SyntaxKind::Error);
        }
        if self.peek_kind() == Some(TokenKind::LeftBrace) {
            self.bump();
            // An optional `requires { name: condition }` block first
            // (SPEC.md §7.12.1), then the changes.
            if self.at_keyword(Keyword::Requires) {
                self.member(action_requires);
            }
            self.list(change_member);
            if self.peek_kind() == Some(TokenKind::RightBrace) {
                self.bump();
            } else {
                self.error_unexpected("`}`");
            }
        }
        self.finish_node();
    }

    /// `constructor Type.name(params) { ... }` or `deletion
    /// Aggregate.name(params) { requires { ... } }` (SPEC.md §7.25). The
    /// header up to `{` is one error unit, as for an action.
    fn constructor_decl(&mut self) {
        let private = self.at_marker("private");
        let deletion = self.nth_marker(usize::from(private), "deletion");
        self.start_node(if deletion {
            SyntaxKind::DeletionDecl
        } else {
            SyntaxKind::ConstructorDecl
        });
        let header = self.checkpoint();
        self.begin();
        if private {
            // Reserved (SPEC.md §7.25.3).
            let span = self.current_span();
            let construct = if deletion {
                "private deletion"
            } else {
                "private constructor"
            };
            self.reserved(
                span,
                construct,
                &format!("a `{construct}` is not supported yet"),
            );
            self.start_node(SyntaxKind::PrivateMarker);
            self.bump();
            self.finish_node();
        }
        self.start_node(SyntaxKind::Marker);
        self.bump(); // constructor | deletion
        self.finish_node();
        self.expect_name(NameClass::Upper);
        self.expect(TokenKind::Dot, "`.`");
        self.expect_name(NameClass::Lower);
        self.params();
        if !self.failed() && !self.at(TokenKind::LeftBrace) {
            self.error_unexpected("`{`");
        }
        let failed = self.failed();
        if failed {
            while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                self.bump();
            }
        }
        self.end();
        if failed {
            self.wrap(header, SyntaxKind::Error);
        }
        if self.peek_kind() == Some(TokenKind::LeftBrace) {
            self.bump();
            if deletion {
                self.list(deletion_member);
            } else {
                constructor_block(self, true);
            }
            if self.peek_kind() == Some(TokenKind::RightBrace) {
                self.bump();
            } else {
                self.error_unexpected("`}`");
            }
        }
        self.finish_node();
    }

    /// `(name: Type, ...)`; a trailing comma is allowed (SPEC.md §3.2.1).
    /// `intrinsic type List<Item: Type> { }`.
    fn type_decl(&mut self) {
        self.start_node(SyntaxKind::TypeDecl);
        self.begin();
        self.bump(); // intrinsic
        self.bump(); // type
        self.expect_name(NameClass::Upper);
        if !self.at(TokenKind::LeftAngle) {
            self.error_unexpected("`<` and the type parameters, as in `<Item: Type>`");
        }
        self.type_parameters();
        self.expect(TokenKind::LeftBrace, "`{`");
        self.expect(
            TokenKind::RightBrace,
            "`}`: an intrinsic type has nothing between its braces",
        );
        if self.failed() {
            while self.peek().is_some() {
                self.bump();
            }
        }
        self.end();
        self.finish_node();
    }

    /// `intrinsic effect Console { supports { console } }` (SPEC.md
    /// §7.26.1); also without `intrinsic`, which the checker reports.
    fn effect_decl(&mut self) {
        self.start_node(SyntaxKind::EffectDecl);
        self.begin();
        if std::mem::take(&mut self.intrinsic) {
            self.bump(); // intrinsic
        }
        self.bump(); // effect
        self.expect_name(NameClass::Upper);
        let open = self.expect(TokenKind::LeftBrace, "`{`");
        if self.failed() {
            while self.peek().is_some() {
                self.bump();
            }
        }
        self.end();
        if open {
            self.list(effect_member);
            self.close_brace();
        }
        self.finish_node();
    }

    /// `intrinsic operation Console.ask<Answer: Type>(question: String):
    /// Answer { }` (SPEC.md §7.26.1).
    fn operation_decl(&mut self) {
        self.start_node(SyntaxKind::OperationDecl);
        self.begin();
        self.bump(); // intrinsic
        if !self.at_marker("operation") {
            self.bump(); // read, immediate or atomic
        }
        self.bump(); // operation
        self.expect_name(NameClass::Upper);
        self.expect(TokenKind::Dot, "`.`");
        self.expect_name(NameClass::Lower);
        self.type_parameters();
        self.params();
        if self.at(TokenKind::Colon) {
            self.bump();
            type_ref(self);
        }
        self.expect(TokenKind::LeftBrace, "`{`");
        self.expect(
            TokenKind::RightBrace,
            "`}`: an operation has nothing between its braces",
        );
        if self.failed() {
            while self.peek().is_some() {
                self.bump();
            }
        }
        self.end();
        self.finish_node();
    }

    /// `<Item: Type, Other: Value>`: the type parameters of a function or
    /// an operator, each with its limit (SPEC.md §7.22.1).
    fn type_parameters(&mut self) {
        if self.failed() || !self.at(TokenKind::LeftAngle) {
            return;
        }
        self.start_node(SyntaxKind::TypeParameters);
        self.bump();
        loop {
            self.start_node(SyntaxKind::TypeParameter);
            self.expect_name(NameClass::Upper);
            self.expect(
                TokenKind::Colon,
                "`:` and what the type parameter stands for, as in `<Item: Type>`",
            );
            self.expect_name(NameClass::Upper);
            self.finish_node();
            if self.at(TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RightAngle, "`,` or `>`");
        self.finish_node();
    }

    fn params(&mut self) {
        if self.failed() {
            return;
        }
        if !self.at(TokenKind::LeftParen) {
            self.error_unexpected("`(`");
            return;
        }
        self.start_node(SyntaxKind::ParamList);
        self.bump();
        while !self.failed() && !self.at(TokenKind::RightParen) {
            self.start_node(SyntaxKind::Param);
            self.expect_name(NameClass::Lower);
            self.expect(TokenKind::Colon, "`:`");
            type_ref(self);
            self.finish_node();
            if self.at(TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RightParen, "`,` or `)`");
        self.finish_node();
    }

    /// `command name() { members }` (SPEC.md §7.16). Parameters are
    /// reserved: the command is then skipped like a reserved kind.
    fn command_decl(&mut self) {
        if self.command_has_effects() {
            return self.effect_command_decl();
        }
        if self.nth_kind(3) != Some(TokenKind::RightParen) {
            let span = self.nth_token(3).map(|t| t.span);
            let span = span.unwrap_or_else(|| self.current_span());
            self.reserved(
                span,
                "command parameters",
                "parameters of a command are not supported yet",
            );
            self.skip_decl();
            return;
        }
        self.start_node(SyntaxKind::CommandDecl);
        self.begin();
        self.bump(); // command
        self.bump(); // name
        self.bump(); // (
        self.bump(); // )
        let has_body = self.at(TokenKind::LeftBrace);
        if has_body {
            self.bump();
        } else {
            self.error_unexpected("`{`");
            while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                self.bump();
            }
            if self.peek_kind() == Some(TokenKind::LeftBrace) {
                self.bump();
            }
        }
        let failed = self.end();
        if failed {
            // A broken header drops the command (SPEC.md §3.3).
            self.start_node(SyntaxKind::Error);
            self.finish_node();
        }
        self.list(command_member);
        if self.peek_kind() == Some(TokenKind::RightBrace) {
            self.bump();
        } else {
            self.error_unexpected("`}`");
        }
        self.finish_node();
    }

    /// Whether the command's body begins with `uses {`, or with a call of
    /// an operation (`Console.write(...)`, which then needs a `uses`
    /// block): a command with effects (SPEC.md §7.26.3).
    fn command_has_effects(&self) -> bool {
        let mut depth = 0usize;
        let mut n = 2;
        while let Some(token) = self.nth_token(n) {
            match token.kind {
                TokenKind::LeftParen => depth += 1,
                TokenKind::RightParen => depth = depth.saturating_sub(1),
                TokenKind::LeftBrace if depth == 0 => {
                    let kind = |k: usize| self.nth_kind(n + k);
                    let uses =
                        self.nth_marker(n + 1, "uses") && kind(2) == Some(TokenKind::LeftBrace);
                    let call = kind(1) == Some(TokenKind::UpperName)
                        && kind(2) == Some(TokenKind::Dot)
                        && kind(3) == Some(TokenKind::LowerName)
                        && kind(4) == Some(TokenKind::LeftParen);
                    return uses || call;
                }
                TokenKind::RightBrace => return false,
                _ => {}
            }
            n += 1;
        }
        false
    }

    /// `command name(params) { uses { Effect } statements }` (SPEC.md
    /// §7.26.3, §7.26.4). A broken header drops the command.
    fn effect_command_decl(&mut self) {
        self.start_node(SyntaxKind::CommandDecl);
        self.begin();
        self.bump(); // command
        self.bump(); // name
        self.params();
        // A command used from other commands may give a value (SPEC.md
        // §7.52.1).
        let gives = !self.failed() && self.at(TokenKind::Colon);
        if gives {
            self.bump();
            type_ref(self);
        }
        if !self.failed() && !self.at(TokenKind::LeftBrace) {
            self.error_unexpected("`{`");
        }
        let failed = self.failed();
        if failed {
            while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                self.bump();
            }
        }
        self.end();
        if failed {
            self.start_node(SyntaxKind::Error);
            self.finish_node();
        }
        if self.peek_kind() == Some(TokenKind::LeftBrace) {
            self.bump();
            self.block_broken = failed;
            if self
                .peek()
                .is_some_and(|t| t.kind == TokenKind::LowerName && t.text == "uses")
            {
                self.member(uses_block);
                self.block_broken |= self.member_failed;
            }
            // What the value it gives is promised to be (SPEC.md §7.52.2).
            if gives && self.peek_kind() == Some(TokenKind::Keyword(Keyword::Ensures)) {
                self.member(function_ensures);
                self.block_broken |= self.member_failed;
            }
            self.in_command = true;
            self.command_result = gives;
            let returned = function_block(self);
            self.in_command = false;
            self.command_result = false;
            if gives && !returned && !self.block_broken {
                let found = self.found();
                let diagnostic = Diagnostic::new(
                    Code::UnexpectedToken,
                    self.file,
                    self.current_span(),
                    format!(
                        "expected `return expression` at the end of a command that gives a \
                         value, found {found}"
                    ),
                )
                .with_expected("`return`")
                .with_found(found);
                self.push(diagnostic);
            }
            if self.peek_kind() == Some(TokenKind::RightBrace) {
                self.bump();
            } else {
                self.error_unexpected("`}`");
            }
        }
        self.finish_node();
    }

    /// `function name(params): Type { lets, result }` (SPEC.md §7.17). The
    /// header is one error unit, like an action's: a syntax error in it
    /// wraps it in an `Error` node, which drops the function.
    /// `constant Type.name := expression`, or with its type written,
    /// `constant Type.name: Type := expression` (SPEC.md §7.42.1).
    fn constant_decl(&mut self) {
        self.start_node(SyntaxKind::ConstantDecl);
        self.begin();
        self.start_node(SyntaxKind::Marker);
        self.bump(); // constant
        self.finish_node();
        self.expect_name(NameClass::Upper);
        self.expect(
            TokenKind::Dot,
            "`.` and the name of the constant, as in `Int.zero`",
        );
        self.expect_name(NameClass::Lower);
        let typed = self.at(TokenKind::Colon);
        if typed {
            self.bump();
            type_ref(self);
        }
        if self.expect(
            TokenKind::ColonEquals,
            if typed {
                "`:=` and the value of the constant"
            } else {
                "`:=` and the value of the constant, or `:` and its type"
            },
        ) {
            value_expr(self);
        }
        let failed = self.failed();
        self.end();
        if failed {
            self.start_node(SyntaxKind::Error);
            while self.peek().is_some() {
                self.bump();
            }
            self.finish_node();
        }
        self.finish_node();
    }

    fn function_decl(&mut self) {
        self.start_node(SyntaxKind::FunctionDecl);
        let header = self.checkpoint();
        self.begin();
        let intrinsic = std::mem::take(&mut self.intrinsic);
        if intrinsic {
            self.bump(); // intrinsic
        }
        if self.at_marker("operator") {
            // `operator "+"(params): Type { ... }` (SPEC.md §7.20): a
            // function whose name is the quoted operator.
            self.bump();
            self.bump();
        } else {
            self.bump(); // function
            self.expect_name(NameClass::Lower);
        }
        self.type_parameters();
        self.params();
        self.expect(TokenKind::Colon, "`:` and the result type");
        type_ref(self);
        if !self.failed() && !self.at(TokenKind::LeftBrace) {
            self.error_unexpected("`{`");
        }
        let failed = self.failed();
        if failed {
            while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
                self.bump();
            }
        }
        self.end();
        if failed {
            self.wrap(header, SyntaxKind::Error);
        }
        if self.peek_kind() == Some(TokenKind::LeftBrace) {
            self.bump();
            // An optional `requires` block, then statements that end
            // with a `return` (SPEC.md §7.17.2, §7.19.2).
            if self.peek_kind() == Some(TokenKind::Keyword(Keyword::Requires)) {
                self.member(function_requires);
            }
            // Then an optional `ensures` block (SPEC.md §7.43.1).
            if !intrinsic && self.peek_kind() == Some(TokenKind::Keyword(Keyword::Ensures)) {
                self.member(function_ensures);
            }
            self.block_broken = failed;
            if intrinsic {
                // The compiler provides the body (SPEC.md §7.21.2).
                if self.peek_kind() != Some(TokenKind::RightBrace) {
                    let found = self.found();
                    let diagnostic = Diagnostic::new(
                        Code::UnexpectedToken,
                        self.file,
                        self.current_span(),
                        format!(
                            "an intrinsic has no body: expected `}}` after its rules, found \
                             {found}"
                        ),
                    )
                    .with_expected("`}`")
                    .with_found(found);
                    self.push(diagnostic);
                    self.start_node(SyntaxKind::Error);
                    while self.peek_kind().is_some_and(|k| k != TokenKind::RightBrace) {
                        self.bump();
                    }
                    self.finish_node();
                }
            } else if !function_block(self) && !self.block_broken {
                let found = self.found();
                let diagnostic = Diagnostic::new(
                    Code::UnexpectedToken,
                    self.file,
                    self.current_span(),
                    format!(
                        "expected `return expression` at the end of the function, found {found}"
                    ),
                )
                .with_expected("`return`")
                .with_found(found);
                self.push(diagnostic);
            }
            if self.peek_kind() == Some(TokenKind::RightBrace) {
                self.bump();
            } else {
                self.error_unexpected("`}`");
            }
        }
        self.finish_node();
    }

    fn unsupported_decl(&mut self) {
        self.not_supported("declaration kind");
        self.skip_decl();
    }

    /// Skips a reserved declaration up to its closing `}` (SPEC.md §9).
    fn skip_decl(&mut self) {
        self.start_node(SyntaxKind::UnsupportedDecl);
        self.bump();
        while self.peek_kind().is_some_and(|k| k != TokenKind::LeftBrace) {
            self.bump();
        }
        let mut depth = 0usize;
        while let Some(kind) = self.peek_kind() {
            self.bump();
            match kind {
                TokenKind::LeftBrace => depth += 1,
                TokenKind::RightBrace => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
        }
        self.finish_node();
    }
}

// ---- members ---------------------------------------------------------------

/// A name of any class followed by `:` is parsed as a field, so that a field
/// name of the wrong class gets a rename fix (SPEC.md §3.4).
fn at_field(p: &Parser<'_>) -> bool {
    p.peek_kind().is_some_and(is_name) && p.nth_kind(1) == Some(TokenKind::Colon)
}

/// A name followed by `:=` sets a value (SPEC.md §3.5). Where only a value
/// can be set, `:` and `=` are taken too, so that `expect_fill` can offer
/// the fix to `:=`.
fn at_fill(p: &Parser<'_>) -> bool {
    p.peek_kind().is_some_and(is_name)
        && matches!(
            p.nth_kind(1),
            Some(TokenKind::ColonEquals | TokenKind::Colon | TokenKind::Equals)
        )
}

/// A value's members. A state dimension parses, so that the checker can
/// point to `entity` (`E0239`, SPEC.md §7.14.1).
fn value_member(p: &mut Parser<'_>) -> SyntaxKind {
    match p.peek_kind() {
        _ if at_audit_clause(p) => unsupported_member(p),
        _ if at_state_dim(p) => state_dim(p),
        Some(TokenKind::Keyword(Keyword::Invariants)) => invariants(p, value_rule),
        Some(k) if is_name(k) => field(p),
        Some(k) if is_unsupported_member(k) => unsupported_member(p),
        _ => {
            p.error_unexpected("a field `name: Type`");
            SyntaxKind::Error
        }
    }
}

/// A case of an enumeration, `never := "never"` (SPEC.md §7.53.1): its
/// value is an expression here, and the checker asks for a literal.
fn enumeration_member(p: &mut Parser<'_>) -> SyntaxKind {
    match p.peek_kind() {
        Some(TokenKind::LowerName) if p.nth_kind(1) == Some(TokenKind::ColonEquals) => {
            p.bump();
            p.bump();
            value_expr(p);
            SyntaxKind::EnumerationCase
        }
        _ => {
            p.error_unexpected("a case `name := value`, as in `never := \"never\"`");
            SyntaxKind::Error
        }
    }
}

/// A shape's members: fields (SPEC.md §7.18.1) and operators (§7.23.1).
fn shape_member(p: &mut Parser<'_>) -> SyntaxKind {
    match p.peek_kind() {
        _ if at_audit_clause(p) => unsupported_member(p),
        _ if at_state_dim(p) => state_dim(p),
        Some(TokenKind::LowerName)
            if p.at_marker("operator") && p.nth_kind(1) == Some(TokenKind::String) =>
        {
            shape_signature(p)
        }
        Some(TokenKind::Keyword(Keyword::Function)) => shape_signature(p),
        // `constant Item.zero: Item` (SPEC.md §7.42.5).
        Some(TokenKind::LowerName)
            if p.at_marker("constant") && p.nth_kind(1) == Some(TokenKind::UpperName) =>
        {
            p.bump(); // constant
            p.expect_name(NameClass::Upper);
            p.expect(TokenKind::Dot, "`.` and the name of the constant");
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::Colon, "`:` and the type of the constant");
            type_ref(p);
            if !p.failed() && p.at(TokenKind::ColonEquals) {
                p.error_unexpected("the end of the line: what a shape asks for has no value");
            }
            SyntaxKind::ShapeConstant
        }
        Some(k) if is_name(k) => field(p),
        Some(k) if is_unsupported_member(k) => unsupported_member(p),
        _ => {
            p.error_unexpected("a field `name: Type`");
            SyntaxKind::Error
        }
    }
}

/// `operator "<"(a: Item, b: Item): Bool` or `function name(of: Item):
/// Type`, `Item` the shape's type parameter: what a shape asks for,
/// without a body (SPEC.md §7.24.1).
fn shape_signature(p: &mut Parser<'_>) -> SyntaxKind {
    if p.at_marker("operator") {
        p.bump(); // operator
        p.bump(); // "<"
    } else {
        p.bump(); // function
        p.expect_name(NameClass::Lower);
    }
    p.params();
    p.expect(TokenKind::Colon, "`:` and the result type");
    type_ref(p);
    if !p.failed() && p.at(TokenKind::LeftBrace) {
        p.error_unexpected("the end of the line: what a shape asks for has no body");
    }
    SyntaxKind::ShapeSignature
}

/// `invariants { name: expression }`: the rules are tag expressions in
/// an aggregate or an entity (SPEC.md §7.8) and expressions in a value or
/// a loop (§7.19.1, §7.19.7).
fn invariants(p: &mut Parser<'_>, rule: Item) -> SyntaxKind {
    p.bump(); // invariants
    if p.expect(TokenKind::LeftBrace, "`{`") {
        let starts = p.list(rule);
        if starts.is_empty() {
            let found = p.found();
            let diagnostic = Diagnostic::new(
                Code::UnexpectedToken,
                p.file,
                p.current_span(),
                format!("expected an invariant `name: expression`, found {found}"),
            )
            .with_expected("an invariant")
            .with_found(found);
            p.push(diagnostic);
        }
        p.close_brace();
    }
    SyntaxKind::Invariants
}

/// `name: expression` in the `invariants` of a value or a loop.
fn value_rule(p: &mut Parser<'_>) -> SyntaxKind {
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Colon, "`:` after the name of the invariant");
    if !p.failed() {
        p.start_node(SyntaxKind::ValueCondition);
        value_expr(p);
        p.finish_node();
    }
    SyntaxKind::ValueInvariant
}

/// `name: tag expression` in the `invariants` of an aggregate or entity.
fn tag_rule(p: &mut Parser<'_>) -> SyntaxKind {
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Colon, "`:` after the name of the invariant");
    if !p.failed() {
        p.start_node(SyntaxKind::Condition);
        value_expr(p);
        p.finish_node();
    }
    SyntaxKind::Invariant
}

/// An entity's members: fields (one marked `identity`), state dimensions
/// (SPEC.md §7.14.1) and invariants (SPEC.md §7.14.8).
fn entity_member(p: &mut Parser<'_>) -> SyntaxKind {
    match p.peek_kind() {
        _ if at_audit_clause(p) => unsupported_member(p),
        _ if at_state_dim(p) => state_dim(p),
        Some(TokenKind::Keyword(Keyword::Invariants)) => invariants(p, tag_rule),
        Some(k) if is_name(k) => field(p),
        Some(k) if is_unsupported_member(k) => unsupported_member(p),
        _ => {
            p.error_unexpected("a field `name: Type`, a state dimension, or `invariants`");
            SyntaxKind::Error
        }
    }
}

/// `name: state { ... }` is a state dimension (SPEC.md §3).
fn at_state_dim(p: &Parser<'_>) -> bool {
    at_field(p) && p.nth_kind(2) == Some(TokenKind::Keyword(Keyword::State))
}

fn aggregate_member(p: &mut Parser<'_>) -> SyntaxKind {
    match p.peek_kind() {
        _ if at_audit_clause(p) => unsupported_member(p),
        _ if at_state_dim(p) => state_dim(p),
        Some(TokenKind::LowerName) => field(p),
        _ if at_field(p) => field(p),
        Some(TokenKind::Keyword(Keyword::Invariants)) => invariants(p, tag_rule),
        Some(k) if is_unsupported_member(k) => unsupported_member(p),
        _ => {
            p.error_unexpected("a field, a state dimension, or `invariants`");
            SyntaxKind::Error
        }
    }
}

fn field_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.peek_kind().is_some_and(is_name) {
        field(p)
    } else {
        p.error_unexpected("a field `name: Type`");
        SyntaxKind::Error
    }
}

fn unsupported_member(p: &mut Parser<'_>) -> SyntaxKind {
    p.not_supported("clause");
    p.skip_until(&[TokenKind::Comma]);
    SyntaxKind::UnsupportedClause
}

fn field(p: &mut Parser<'_>) -> SyntaxKind {
    // `identity name: Type` (SPEC.md §7.14.1): the marker comes first.
    // `identity` is a marker, not a keyword: a field may be called
    // `identity`.
    // `generated identity name: Type` (SPEC.md §7.34.1): a store may give
    // the identity. `generated` is a marker too.
    if p.at_marker("generated")
        && p.nth_kind(1) == Some(TokenKind::LowerName)
        && p.nth_kind(2) == Some(TokenKind::LowerName)
    {
        p.bump();
    }
    if p.at_marker("identity") && p.nth_kind(1) == Some(TokenKind::LowerName) {
        p.bump();
    }
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Colon, "`:`");
    type_ref(p);
    SyntaxKind::Field
}

fn type_ref(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    p.start_node(SyntaxKind::Type);
    // `function(Item): Bool` (SPEC.md §7.39.1): the types of the
    // parameters, then the type of the result.
    if p.at_keyword(Keyword::Function) {
        p.bump();
        if p.expect(TokenKind::LeftParen, "`(`") {
            p.nesting += 1;
            while !p.failed() && !p.at(TokenKind::RightParen) {
                type_ref(p);
                if p.at(TokenKind::Comma) {
                    p.bump();
                } else {
                    break;
                }
            }
            if p.expect(TokenKind::RightParen, "`,` or `)`") {
                p.nesting -= 1;
            }
            p.expect(
                TokenKind::Colon,
                "`:` (a function type says its result: `function(Item): Bool`)",
            );
            type_ref(p);
        }
        p.finish_node();
        return;
    }
    p.expect_name(NameClass::Upper);
    if p.at(TokenKind::LeftAngle) {
        p.start_node(SyntaxKind::TypeArgs);
        p.bump();
        type_ref(p);
        while p.at(TokenKind::Comma) {
            p.bump();
            type_ref(p);
        }
        p.expect(TokenKind::RightAngle, "`>`");
        p.finish_node();
    }
    p.finish_node();
}

/// `name: state { ... }` written inside a declaration: no longer a form
/// (SPEC.md §7.1); it parses, to be reported once.
fn state_dim(p: &mut Parser<'_>) -> SyntaxKind {
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Colon, "`:`");
    if !p.failed() {
        let span = p.current_span();
        let file = p.file;
        p.push(
            Diagnostic::new(
                Code::UnexpectedToken,
                file,
                span,
                "the states of a dimension are declared in their own file: \
                 `state OrderLifecycle { ... }`, used as `lifecycle: OrderLifecycle`",
            )
            .with_expected("a type")
            .with_found("state"),
        );
    }
    p.expect(TokenKind::Keyword(Keyword::State), "`state`");
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(state_case);
        p.close_brace();
    }
    SyntaxKind::StateDim
}

/// A state, or the `transitions` block (SPEC.md §7.1.1); `transitions` is
/// a word with this meaning only here, before `{`.
fn state_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.at_marker("transitions") && p.nth_kind(1) == Some(TokenKind::LeftBrace) {
        p.bump();
        p.bump();
        p.list(transition);
        p.close_brace();
        return SyntaxKind::Transitions;
    }
    state_case(p)
}

/// `to` between the states of a transition (SPEC.md §7.1.1, §7.12): a
/// word with this meaning only here.
fn expect_to(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    if p.at_marker("to") {
        p.bump();
    } else {
        p.error_unexpected("`to`");
    }
}

/// `Draft or Placed to Cancelled`.
fn transition(p: &mut Parser<'_>) -> SyntaxKind {
    state_set(p);
    expect_to(p);
    p.expect_name(NameClass::Upper);
    SyntaxKind::Transition
}

fn state_case(p: &mut Parser<'_>) -> SyntaxKind {
    // `start` in front marks a state an aggregate or entity may start in
    // (SPEC.md §7.1).
    if p.at_marker("start") && p.nth_kind(1) == Some(TokenKind::UpperName) {
        p.bump();
    }
    p.expect_name(NameClass::Upper);
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(field_member);
        p.close_brace();
    }
    SyntaxKind::StateCase
}

fn state_set(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    p.start_node(SyntaxKind::StateSet);
    p.expect_name(NameClass::Upper);
    // `Draft or Confirmed` (SPEC.md §7.12): `or` before a state name
    // continues the list; `or` before anything else is the operator.
    while p.at_keyword(Keyword::Or) && p.nth_kind(1) == Some(TokenKind::UpperName) {
        p.bump();
        p.expect_name(NameClass::Upper);
    }
    p.finish_node();
}

// ---- action bodies (SPEC.md §3, §7.12) -------------------------------------

fn change_member(p: &mut Parser<'_>) -> SyntaxKind {
    let text = p.peek().map(|t| t.text.clone()).unwrap_or_default();
    let lower = p.peek_kind() == Some(TokenKind::LowerName);
    let second = p.nth_kind(1);
    // `if`, `for` and `fail` are keywords only at the start of a body member
    // (SPEC.md §3), and only when the member cannot be a change of a field
    // or dimension with that name.
    let plain = matches!(
        second,
        Some(
            TokenKind::Colon
                | TokenKind::ColonEquals
                | TokenKind::Equals
                | TokenKind::Dot
                | TokenKind::LeftParen
                | TokenKind::LeftBracket
        )
    );
    match p.peek_kind() {
        // `let name := expression` (SPEC.md §7.12.11).
        Some(TokenKind::Keyword(Keyword::Let)) => {
            p.bump();
            names_and_values(p, true);
            SyntaxKind::FunctionLet
        }
        _ if lower && text == "if" && !plain => if_member(p),
        _ if lower && text == "for" && p.nth_token(1).is_some_and(|t| t.text == "each") => {
            for_each(p)
        }
        _ if at_field(p) => move_member(p),
        Some(TokenKind::LowerName)
            if matches!(second, Some(TokenKind::ColonEquals | TokenKind::Equals)) =>
        {
            p.bump();
            p.expect_fill();
            if p.failed() || p.bare_name_ahead() {
                p.expect_name(NameClass::Lower);
                SyntaxKind::Assign
            } else {
                value_expr(p);
                SyntaxKind::ComputedAssign
            }
        }
        // `lines[key].` + a change of that line (SPEC.md §7.14.3), or a
        // deletion of it, `lines[key].drop()` (SPEC.md §7.25.2).
        Some(TokenKind::LowerName) if second == Some(TokenKind::LeftBracket) => {
            p.bump();
            p.bump();
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::RightBracket, "`]`");
            p.expect(TokenKind::Dot, "`.`");
            if !p.failed()
                && p.peek_kind() == Some(TokenKind::LowerName)
                && p.nth_kind(1) == Some(TokenKind::LeftParen)
            {
                p.bump();
                p.bump();
                p.expect(
                    TokenKind::RightParen,
                    "`)`: a deletion takes no arguments here",
                );
                return SyntaxKind::DropMember;
            }
            line_change(p);
            SyntaxKind::LineMember
        }
        // `line.` + a change of the loop's line (SPEC.md §7.14.4).
        Some(TokenKind::LowerName)
            if second == Some(TokenKind::Dot)
                && matches!(
                    p.nth_kind(3),
                    Some(
                        TokenKind::Colon
                            | TokenKind::ColonEquals
                            | TokenKind::Equals
                            | TokenKind::Dot
                    )
                ) =>
        {
            p.bump();
            p.bump();
            line_change(p);
            SyntaxKind::EachMember
        }
        Some(TokenKind::LowerName) if second == Some(TokenKind::Dot) => {
            p.bump();
            p.bump();
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::LeftParen, "`(`");
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::RightParen, "`)`");
            SyntaxKind::ListEdit
        }
        Some(TokenKind::LowerName) if second == Some(TokenKind::LeftParen) => call(p),
        // The rules go first (SPEC.md §7.12.1).
        Some(TokenKind::Keyword(Keyword::Requires)) => {
            p.error_unexpected("a change here: the `requires` block comes first in the body");
            SyntaxKind::Error
        }
        _ => {
            p.error_unexpected(
                "a transition `dimension: From to To`, `field := value`, `field.append(param)`, \
                 `list[key].deletion()`, a call `name(param)`, `let`, `if`, or `for each`",
            );
            SyntaxKind::Error
        }
    }
}

/// The change after `lines[key].` or `line.`: a move, `field := param` or
/// `field.append(param)` (SPEC.md §7.14.3).
fn line_change(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    if p.peek_kind() == Some(TokenKind::LowerName) && p.nth_kind(1) == Some(TokenKind::LeftBracket)
    {
        // `parcels[key].` + a change of that entity, or `parcels[key].drop()`
        // (SPEC.md §7.14.10).
        let checkpoint = p.checkpoint();
        p.bump();
        p.bump();
        p.expect_name(NameClass::Lower);
        p.expect(TokenKind::RightBracket, "`]`");
        p.expect(TokenKind::Dot, "`.`");
        if !p.failed()
            && p.peek_kind() == Some(TokenKind::LowerName)
            && p.nth_kind(1) == Some(TokenKind::LeftParen)
        {
            p.bump();
            p.bump();
            p.expect(
                TokenKind::RightParen,
                "`)`: a deletion takes no arguments here",
            );
            p.wrap(checkpoint, SyntaxKind::NestedDrop);
            return;
        }
        line_change(p);
        p.wrap(checkpoint, SyntaxKind::NestedLine);
    } else if at_field(p) {
        p.start_node(SyntaxKind::Move);
        move_member(p);
        p.finish_node();
    } else if p.peek_kind() == Some(TokenKind::LowerName)
        && matches!(
            p.nth_kind(1),
            Some(TokenKind::ColonEquals | TokenKind::Equals)
        )
    {
        // `field := expression` parses, to be reported as not yet
        // supported (SPEC.md §7.12.11).
        let checkpoint = p.checkpoint();
        p.bump();
        p.expect_fill();
        if p.failed() || p.bare_name_ahead() {
            p.expect_name(NameClass::Lower);
            p.wrap(checkpoint, SyntaxKind::Assign);
        } else {
            value_expr(p);
            p.wrap(checkpoint, SyntaxKind::ComputedAssign);
        }
    } else if p.peek_kind() == Some(TokenKind::LowerName) && p.nth_kind(1) == Some(TokenKind::Dot) {
        p.start_node(SyntaxKind::ListEdit);
        p.bump();
        p.bump();
        p.expect_name(NameClass::Lower);
        p.expect(TokenKind::LeftParen, "`(`");
        p.expect_name(NameClass::Lower);
        p.expect(TokenKind::RightParen, "`)`");
        p.finish_node();
    } else {
        p.error_unexpected(
            "a transition `dimension: From to To`, `field := param` or `field.append(param)`",
        );
    }
}

/// `if c { ... } [else if c { ... }] [else { ... }]` (SPEC.md §7.14.6).
fn if_member(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // if
    if_cond(p);
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(change_member);
        p.close_brace();
    }
    if p.at_marker("else") {
        p.start_node(SyntaxKind::ElseClause);
        p.bump();
        if p.at_marker("if") {
            p.start_node(SyntaxKind::IfMember);
            if_member(p);
            p.finish_node();
        } else if p.expect(TokenKind::LeftBrace, "`{` or `if`") {
            p.list(change_member);
            p.close_brace();
        }
        p.finish_node();
    }
    SyntaxKind::IfMember
}

/// The condition of an `if`: a `Bool` expression (SPEC.md §7.14.6).
fn if_cond(p: &mut Parser<'_>) {
    block_condition(p, SyntaxKind::IfCond);
}

/// A condition before a `{`, in a node of the given kind: a `Bool`
/// expression, which may read states and data (SPEC.md §7.7).
fn block_condition(p: &mut Parser<'_>, node: SyntaxKind) {
    if p.failed() {
        return;
    }
    p.start_node(node);
    if node == SyntaxKind::Where {
        p.bump(); // where
    }
    value_expr(p);
    if !p.failed() && p.peek_kind() != Some(TokenKind::LeftBrace) {
        p.error_unexpected("`{`");
    }
    p.finish_node();
}

/// `for each line in lines [where c] { ... }` (SPEC.md §7.14.4).
fn for_each(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // for
    p.bump(); // each
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Keyword(Keyword::In), "`in`");
    p.expect_name(NameClass::Lower);
    // `for each parcel in line.parcels`: a list of the loop's entity
    // (SPEC.md §7.14.10).
    if !p.failed() && p.at(TokenKind::Dot) {
        p.bump();
        p.expect_name(NameClass::Lower);
    }
    // `where` is a word only here (SPEC.md §2.4): elsewhere it is a name.
    if p.at_marker("where") {
        block_condition(p, SyntaxKind::Where);
    }
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(change_member);
        p.close_brace();
    }
    SyntaxKind::ForEach
}

/// `name(arg, ...)`: a call of a private action (SPEC.md §7.13.2). A
/// trailing comma is allowed, as in a parameter list.
fn call(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // name
    p.bump(); // (
    while !p.failed() && !p.at(TokenKind::RightParen) {
        p.expect_name(NameClass::Lower);
        if p.at(TokenKind::Comma) {
            p.bump();
        } else {
            break;
        }
    }
    p.expect(TokenKind::RightParen, "`,` or `)`");
    SyntaxKind::Call
}

fn move_member(p: &mut Parser<'_>) -> SyntaxKind {
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Colon, "`:`");
    state_set(p);
    expect_to(p);
    p.expect_name(NameClass::Upper);
    if p.at(TokenKind::LeftBrace) {
        supplies(p);
    }
    SyntaxKind::Move
}

fn supplies(p: &mut Parser<'_>) {
    p.start_node(SyntaxKind::Supplies);
    p.bump();
    p.list(field_init);
    p.close_brace();
    p.finish_node();
}

fn field_init(p: &mut Parser<'_>) -> SyntaxKind {
    if !at_fill(p) {
        p.error_unexpected("a field `name := param`");
        return SyntaxKind::Error;
    }
    p.expect_name(NameClass::Lower);
    p.expect_fill();
    if p.failed() || p.bare_name_ahead() {
        p.expect_name(NameClass::Lower);
        SyntaxKind::FieldInit
    } else {
        value_expr(p);
        SyntaxKind::ComputedInit
    }
}

/// The members of a block of a constructor (SPEC.md §7.25.1, §7.57): its
/// body (`top`) or a branch of an `if`. Returns whether the block returns
/// on every path; nothing may follow a member that does (`E0100`), as in a
/// function (§7.17.2).
fn constructor_block(p: &mut Parser<'_>, top: bool) -> bool {
    let mut returned = false;
    let mut reported = false;
    while p.peek_kind().is_some_and(|k| k != TokenKind::RightBrace) {
        let span = p.current_span();
        if returned && !reported {
            reported = true;
            let found = p.found();
            p.push(
                Diagnostic::new(
                    Code::UnexpectedToken,
                    p.file,
                    span,
                    "nothing can follow here: the block has already returned",
                )
                .with_expected("`}`")
                .with_found(found),
            );
        }
        p.statement_returns = false;
        if top {
            p.member(constructor_member);
        } else {
            p.member(branch_member);
        }
        returned |= p.statement_returns;
    }
    returned
}

/// A member of a branch of an `if` in a constructor (SPEC.md §7.57): a
/// `let`, an `if` or a `return`; the `requires` block comes first in the
/// body.
fn branch_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.at_keyword(Keyword::Requires) {
        p.error_unexpected(
            "a `let`, an `if` or a `return` (a `requires` block comes first in the body)",
        );
        return SyntaxKind::Error;
    }
    constructor_member(p)
}

/// `if c { ... } [else if c { ... }] [else { ... }]` in a constructor
/// (SPEC.md §7.57): its branches are blocks of the constructor.
fn constructor_if(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // if
    p.start_node(SyntaxKind::IfCond);
    value_expr(p);
    p.finish_node();
    let mut returns = false;
    let mut then = false;
    if p.expect(TokenKind::LeftBrace, "`{`") {
        then = constructor_block(p, false);
        p.close_brace();
    }
    if p.at_marker("else") {
        p.start_node(SyntaxKind::ElseClause);
        p.bump();
        if p.at_marker("if") {
            p.start_node(SyntaxKind::IfMember);
            constructor_if(p);
            returns = then && p.statement_returns;
            p.finish_node();
        } else if p.expect(TokenKind::LeftBrace, "`{` or `if`") {
            returns = constructor_block(p, false) && then;
            p.close_brace();
        }
        p.finish_node();
    }
    p.statement_returns = returns;
    SyntaxKind::IfMember
}

/// A member of a constructor's body (SPEC.md §7.25.1): a `requires`
/// block, `let`s, `if`s (§7.57) and `return Type { fields, start states }`.
/// The other statements of a function body are reserved for now (`E0900`)
/// and skipped.
fn constructor_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.at_keyword(Keyword::Requires) {
        return action_requires(p);
    }
    if p.at_marker("if") {
        return constructor_if(p);
    }
    if p.at_keyword(Keyword::Let) {
        p.bump();
        names_and_values(p, true);
        return SyntaxKind::FunctionLet;
    }
    if p.at_keyword(Keyword::Return) {
        p.bump();
        p.expect_name(NameClass::Upper);
        // `return Unidentified<Order> { ... }` (SPEC.md §7.34.2).
        if p.at(TokenKind::LeftAngle) {
            p.bump();
            p.expect_name(NameClass::Upper);
            p.expect(TokenKind::RightAngle, "`>`");
        }
        if p.expect(TokenKind::LeftBrace, "`{`") {
            p.list(new_member);
            p.close_brace();
        }
        p.statement_returns = true;
        return SyntaxKind::ConstructorReturn;
    }
    let span = p.current_span();
    let word = p.peek().map(|t| t.text.clone()).unwrap_or_default();
    p.reserved(
        span,
        "statement in a constructor",
        &format!(
            "`{word}` in a constructor is not supported yet: for now its body is a \
             `requires` block, `let`s, `if`s and `return Type {{ ... }}`"
        ),
    );
    p.recover(0);
    SyntaxKind::UnsupportedClause
}

/// The `requires` block of an action (SPEC.md §7.12.1): each rule is a
/// condition on the states or, otherwise, a `Bool` expression on data.
fn action_requires(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // requires
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(|p| {
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::Colon, "`:` after the name of the rule");
            if !p.failed() {
                p.start_node(SyntaxKind::Condition);
                value_expr(p);
                p.finish_node();
            }
            SyntaxKind::RequiresRule
        });
        p.close_brace();
    }
    SyntaxKind::Requires
}

/// A member of a deletion's body (SPEC.md §7.25.2): one `requires { name:
/// condition }` block, conditions on the states.
fn deletion_member(p: &mut Parser<'_>) -> SyntaxKind {
    if !p.at_keyword(Keyword::Requires) {
        p.error_unexpected("`requires { name: condition }`");
        return SyntaxKind::Error;
    }
    p.bump();
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(|p| {
            tag_rule(p);
            SyntaxKind::RequiresRule
        });
        p.close_brace();
    }
    SyntaxKind::Requires
}

fn new_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.peek_kind() == Some(TokenKind::LowerName) && p.nth_kind(1) == Some(TokenKind::LeftParen) {
        // Reserved (SPEC.md §7.13.2).
        let diagnostic = Diagnostic::new(
            Code::NotYetSupported,
            p.file,
            p.current_span(),
            "a call in a constructor is not supported yet",
        )
        .with_found("call in constructor");
        p.push(diagnostic);
        return call(p);
    }
    if !at_fill(p) {
        p.error_unexpected("a field `name := param` or a start state `dimension: State`");
        return SyntaxKind::Error;
    }
    if p.nth_kind(1) == Some(TokenKind::Colon) && p.nth_kind(2) == Some(TokenKind::UpperName) {
        p.expect_name(NameClass::Lower);
        p.bump(); // :
        p.bump(); // State
        if p.at(TokenKind::LeftBrace) {
            supplies(p);
        }
        SyntaxKind::StartState
    } else {
        field_init(p)
    }
}

/// A member of a command: `let x := Aggregate.name(args)` or
/// `x.name(args)` (SPEC.md §7.16.2).
fn command_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.at_keyword(Keyword::Let) {
        p.bump();
        p.expect_name(NameClass::Lower);
        p.expect_fill();
        p.expect_name(NameClass::Upper);
        p.expect(TokenKind::Dot, "`.`");
        p.expect_name(NameClass::Lower);
        arguments(p);
        return SyntaxKind::LetMember;
    }
    if p.peek_kind() != Some(TokenKind::LowerName) {
        p.error_unexpected("`let x := Aggregate.action(...)` or a call `x.action(...)`");
        return SyntaxKind::Error;
    }
    p.bump();
    p.expect(TokenKind::Dot, "`.`");
    p.expect_name(NameClass::Lower);
    arguments(p);
    SyntaxKind::CallMember
}

/// `(literal, ...)`; a trailing comma is allowed (SPEC.md §7.16.3).
fn arguments(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    if !p.at(TokenKind::LeftParen) {
        p.error_unexpected("`(`");
        return;
    }
    p.start_node(SyntaxKind::ArgList);
    p.bump();
    p.nesting += 1;
    while !p.failed() && !p.at(TokenKind::RightParen) {
        literal(p);
        if p.at(TokenKind::Comma) {
            p.bump();
        } else {
            break;
        }
    }
    if p.expect(TokenKind::RightParen, "`,` or `)`") {
        p.nesting -= 1;
    }
    p.finish_node();
}

fn literal(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    match p.peek_kind() {
        Some(
            TokenKind::Integer
            | TokenKind::Decimal
            | TokenKind::String
            | TokenKind::LowerName
            | TokenKind::Keyword(Keyword::True | Keyword::False),
        ) => {
            // Names inside a text are read in the expressions of functions
            // and commands so far (SPEC.md §7.30.5).
            if p.peek_kind() == Some(TokenKind::String)
                && p.peek()
                    .is_some_and(|t| !crate::ast::names_in_text(&t.text).is_empty())
            {
                let span = p.current_span();
                p.reserved(
                    span,
                    "name in a text",
                    "a name inside a text (`{name}`) is not supported here yet, only in a \
                     function or a command; write `\\{` for the character",
                );
            }
            p.start_node(SyntaxKind::Literal);
            p.bump();
            p.finish_node();
        }
        Some(TokenKind::LeftBracket) => {
            p.start_node(SyntaxKind::ListLiteral);
            p.bump();
            p.nesting += 1;
            while !p.failed() && !p.at(TokenKind::RightBracket) {
                literal(p);
                if p.at(TokenKind::Comma) {
                    p.bump();
                } else {
                    break;
                }
            }
            if p.expect(TokenKind::RightBracket, "`,` or `]`") {
                p.nesting -= 1;
            }
            p.finish_node();
        }
        // `OrderLine.create(args)`: a constructor call (SPEC.md §7.25.1).
        Some(TokenKind::UpperName) if p.nth_kind(1) == Some(TokenKind::Dot) => {
            p.start_node(SyntaxKind::ConstructLiteral);
            p.bump();
            p.bump();
            p.expect_name(NameClass::Lower);
            arguments(p);
            p.finish_node();
        }
        Some(TokenKind::UpperName) => {
            p.start_node(SyntaxKind::RecordLiteral);
            p.bump();
            if p.expect(TokenKind::LeftBrace, "`{`") {
                p.list(record_field);
                p.close_brace();
            }
            p.finish_node();
        }
        _ => p.error_unexpected("a literal"),
    }
}

fn record_field(p: &mut Parser<'_>) -> SyntaxKind {
    if !at_fill(p) {
        p.error_unexpected("a field `name := literal`");
        return SyntaxKind::Error;
    }
    p.expect_name(NameClass::Lower);
    p.expect_fill();
    literal(p);
    SyntaxKind::RecordField
}

// ---- effects (SPEC.md §7.26) ---------------------------------------------------

/// `supports { kinds }`, the one member of an effect (SPEC.md §7.26.1, §13.4).
/// The words that say what an operation does (SPEC.md §7.32.1).
pub const OPERATION_KINDS: [&str; 3] = ["read", "immediate", "atomic"];

fn effect_member(p: &mut Parser<'_>) -> SyntaxKind {
    // `commit { }`: empty while the effect is `intrinsic` (SPEC.md §7.32.2).
    if p.at_marker("commit") {
        p.bump();
        if p.expect(TokenKind::LeftBrace, "`{`") {
            p.expect(
                TokenKind::RightBrace,
                "`}`: the `commit` block of an intrinsic effect has nothing between its braces",
            );
        }
        return SyntaxKind::Commit;
    }
    if !p.at_marker("supports") {
        p.error_unexpected(
            "`supports { ... }`: the deployable kinds that support the effect, or `commit { }`",
        );
        return SyntaxKind::Error;
    }
    p.bump();
    if p.expect(TokenKind::LeftBrace, "`{`") {
        p.list(|p| {
            p.expect_name(NameClass::Lower);
            SyntaxKind::SupportsKind
        });
        p.close_brace();
    }
    SyntaxKind::Supports
}

/// `uses { Effect }`: one effect per line (SPEC.md §7.26.3).
fn uses_block(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // uses
    if p.expect(TokenKind::LeftBrace, "`{`") {
        let starts = p.list(|p| {
            p.expect_name(NameClass::Upper);
            SyntaxKind::UsesEntry
        });
        if starts.is_empty() && !p.failed() {
            let found = p.found();
            let diagnostic = Diagnostic::new(
                Code::UnexpectedToken,
                p.file,
                p.current_span(),
                format!("expected the name of an effect, as in `Console`, found {found}"),
            )
            .with_expected("the name of an effect")
            .with_found(found);
            p.push(diagnostic);
        }
        p.close_brace();
    }
    SyntaxKind::Uses
}

/// `Effect.name(args)`: a call of an operation (SPEC.md §7.26.4).
fn operation_call(p: &mut Parser<'_>) {
    p.start_node(SyntaxKind::OperationCallExpr);
    p.bump(); // Effect
    p.bump(); // .
    p.expect_name(NameClass::Lower);
    if p.expect(TokenKind::LeftParen, "`(` and the arguments") {
        expressions(p, TokenKind::RightParen, "`,` or `)`");
    }
    p.finish_node();
}

fn at_operation_call(p: &Parser<'_>) -> bool {
    !p.failed()
        && p.peek_kind() == Some(TokenKind::UpperName)
        && p.nth_kind(1) == Some(TokenKind::Dot)
        && p.nth_kind(2) == Some(TokenKind::LowerName)
        && p.nth_kind(3) == Some(TokenKind::LeftParen)
}

// ---- functions and expressions (SPEC.md §7.17) -------------------------------

/// `requires { name: expression }` (SPEC.md §7.19.2).
fn function_requires(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // requires
    if p.expect(TokenKind::LeftBrace, "`{`") {
        let starts = p.list(|p| {
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::Colon, "`:` after the name of the rule");
            if !p.failed() {
                value_expr(p);
            }
            SyntaxKind::RequiresRule
        });
        if starts.is_empty() {
            let found = p.found();
            let diagnostic = Diagnostic::new(
                Code::UnexpectedToken,
                p.file,
                p.current_span(),
                format!("expected a rule `name: expression`, found {found}"),
            )
            .with_expected("a rule")
            .with_found(found);
            p.push(diagnostic);
        }
        p.close_brace();
    }
    SyntaxKind::Requires
}

/// `ensures { name: expression }` (SPEC.md §7.43.1): written as `requires`
/// is.
fn function_ensures(p: &mut Parser<'_>) -> SyntaxKind {
    function_requires(p);
    SyntaxKind::Ensures
}

/// The statements of a function body or of a block in it, up to its `}`
/// (SPEC.md §7.17.2). Whether the block returns: its last statement does.
fn function_block(p: &mut Parser<'_>) -> bool {
    let mut returned = false;
    let mut repeated = false;
    let mut reported = false;
    while p.peek_kind().is_some_and(|k| k != TokenKind::RightBrace) {
        let span = p.current_span();
        if p.peek_kind() == Some(TokenKind::Keyword(Keyword::Ensures)) {
            let message = if p.in_command && !p.command_result {
                "a command has no `ensures` block unless it gives a value: `command \
                 name(...): Type`"
            } else if p.in_command {
                "a command has at most one `ensures` block, and it comes right after `uses`"
            } else {
                "a function has at most one `ensures` block, and it comes before the \
                 statements of the body, after `requires`"
            };
            p.push(
                Diagnostic::new(Code::UnexpectedToken, p.file, span, message)
                    .with_expected("a `let`, an `if` or a `return`"),
            );
            p.member(function_ensures);
            p.block_broken = true;
            continue;
        }
        if p.peek_kind() == Some(TokenKind::Keyword(Keyword::Requires)) {
            let message = if p.in_command {
                // Not yet (SPEC.md §7.26.4).
                "a command with effects has no `requires` block yet"
            } else {
                "a function has at most one `requires` block, and it comes first in the body"
            };
            p.push(
                Diagnostic::new(Code::UnexpectedToken, p.file, span, message)
                    .with_expected("a `let`, an `if` or a `return`"),
            );
            p.member(function_requires);
            p.block_broken = true;
            continue;
        }
        if p.peek_kind() == Some(TokenKind::Keyword(Keyword::Invariants)) {
            p.push(
                Diagnostic::new(
                    Code::UnexpectedToken,
                    p.file,
                    span,
                    "an `invariants` block belongs to a `for each` loop and comes first in \
                     its body",
                )
                .with_expected("a statement"),
            );
            p.block_broken = true;
            p.member(|p| invariants(p, value_rule));
            continue;
        }
        if returned && !reported {
            reported = true;
            let found = p.found();
            p.push(
                Diagnostic::new(
                    Code::UnexpectedToken,
                    p.file,
                    span,
                    match repeated {
                        true => "nothing can follow a `repeat`: only a `return` ends its rounds",
                        false => "nothing can follow here: the block has already returned",
                    },
                )
                .with_expected("`}`")
                .with_found(found),
            );
        }
        p.statement_returns = false;
        p.statement_repeats = false;
        p.member(function_member);
        p.block_broken |= p.member_failed;
        if p.statement_returns && !returned {
            repeated = p.statement_repeats;
        }
        returned |= p.statement_returns;
    }
    returned
}

/// `a := x` or `a, b := x, y`: as many expressions as names (SPEC.md
/// §7.17.2).
fn names_and_values(p: &mut Parser<'_>, declares: bool) {
    p.expect_name(NameClass::Lower);
    // `let name: Type := expression`: one name, with its type (SPEC.md
    // §7.17.2, X17).
    if declares && !p.failed() && p.at(TokenKind::Colon) {
        p.bump();
        type_ref(p);
        p.expect_fill();
        value_expr(p);
        return;
    }
    let mut names = 1;
    while !p.failed() && p.peek_kind() == Some(TokenKind::Comma) {
        p.bump();
        p.expect_name(NameClass::Lower);
        names += 1;
    }
    p.expect_fill();
    // A deferred call gives no value (SPEC.md §7.32.3).
    if p.at_marker("defer") && p.nth_kind(1) == Some(TokenKind::UpperName) {
        p.error_unexpected(
            "a value; a deferred call gives none, so `defer` stands only at the start of a \
             statement",
        );
    }
    value_expr(p);
    for _ in 1..names {
        if p.failed()
            || !p.expect(
                TokenKind::Comma,
                "`,` and one more value (every name gets one)",
            )
        {
            break;
        }
        value_expr(p);
    }
}

/// A statement of a function: `let`, `var`, an assignment, `if`, `for
/// each` or `return` (SPEC.md §7.17.2).
fn function_member(p: &mut Parser<'_>) -> SyntaxKind {
    if p.at_marker("if") {
        return function_if(p);
    }
    if p.at_keyword(Keyword::When) {
        return function_when(p);
    }
    if p.at_marker("for") && p.nth_token(1).is_some_and(|t| t.text == "each") {
        return function_for(p);
    }
    // `repeat { ... }` (SPEC.md §7.51); `repeat` is a word only before `{`.
    if p.at_marker("repeat") && p.nth_kind(1) == Some(TokenKind::LeftBrace) {
        return function_repeat(p);
    }
    // `var name := expression`: a name that can be assigned again.
    if p.at_marker("var") && p.nth_kind(1) == Some(TokenKind::LowerName) {
        p.bump();
        names_and_values(p, true);
        return SyntaxKind::FunctionVar;
    }
    // `name := expression`: a new value for a `var`. Several at once are
    // `a, b := x, y`: as many expressions as names (SPEC.md §7.17.2).
    if p.peek_kind() == Some(TokenKind::LowerName)
        && matches!(
            p.nth_kind(1),
            Some(TokenKind::ColonEquals | TokenKind::Comma)
        )
    {
        names_and_values(p, false);
        return SyntaxKind::FunctionAssign;
    }
    if p.at_keyword(Keyword::Let) {
        p.bump();
        names_and_values(p, true);
        return SyntaxKind::FunctionLet;
    }
    // `defer Effect.name(args)`: the call runs after the command ended well
    // (SPEC.md §7.32.3); in a function the checker reports it (`E0277`).
    if p.at_marker("defer") && p.nth_kind(1) == Some(TokenKind::UpperName) {
        p.bump(); // defer
        if at_operation_call(p) {
            operation_call(p);
        } else {
            p.error_unexpected("a call of an operation after `defer`, as in `Console.write(...)`");
        }
        return SyntaxKind::FunctionDefer;
    }
    // `Effect.name(args)` as a statement of its own (SPEC.md §7.26.4); in a
    // function the checker reports it (`E0277`).
    if at_operation_call(p) {
        operation_call(p);
        return SyntaxKind::FunctionDo;
    }
    // `x.name(args)` calls an action of the aggregate in the let `x`
    // (SPEC.md §7.28.2); in a function the checker reports it.
    if p.peek_kind() == Some(TokenKind::LowerName)
        && p.nth_kind(1) == Some(TokenKind::Dot)
        && p.nth_kind(2) == Some(TokenKind::LowerName)
        && p.nth_kind(3) == Some(TokenKind::LeftParen)
    {
        p.start_node(SyntaxKind::ActionCallExpr);
        p.bump(); // x
        p.bump(); // .
        p.bump(); // name
        p.bump(); // (
        expressions(p, TokenKind::RightParen, "`,` or `)`");
        p.finish_node();
        return SyntaxKind::FunctionDo;
    }
    // `name(args)` as a statement of its own in a command: a call of a
    // command that gives no value (SPEC.md §7.52.3).
    if p.in_command
        && p.peek_kind() == Some(TokenKind::LowerName)
        && p.nth_kind(1) == Some(TokenKind::LeftParen)
    {
        value_expr(p);
        return SyntaxKind::FunctionDo;
    }
    // `return expression` (SPEC.md §7.17.2); in a command with effects
    // `return` alone, which ends the command (SPEC.md §7.26.4).
    if p.at_keyword(Keyword::Return) {
        p.bump();
        if p.in_command && !p.command_result {
            let ends = p.peek_kind().is_none_or(|k| k == TokenKind::RightBrace) || p.on_new_line();
            if !ends {
                p.error_unexpected(
                    "the end of the line: `return` in a command ends it and has no value",
                );
            }
            p.statement_returns = true;
            return SyntaxKind::FunctionResult;
        }
    } else {
        let found = p.found();
        let diagnostic = Diagnostic::new(
            Code::UnexpectedToken,
            p.file,
            p.current_span(),
            "the result of a function is written `return expression`; name other values \
             with `let`",
        )
        .with_expected("a statement: `let`, `var`, `if`, `for each`, `repeat` or `return`")
        .with_found(found);
        p.push(diagnostic);
    }
    value_expr(p);
    p.statement_returns = true;
    SyntaxKind::FunctionResult
}

/// `for each name in from to to { statements }` in a function (SPEC.md
/// §7.17.2).
fn function_for(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // for
    p.bump(); // each
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Keyword(Keyword::In), "`in`");
    if !p.failed() {
        p.start_node(SyntaxKind::ForBound);
        value_expr(p);
        p.finish_node();
    }
    if p.at_marker("to") {
        p.bump();
        p.start_node(SyntaxKind::ForBound);
        value_expr(p);
        p.finish_node();
    } else if p.at(TokenKind::LeftBrace) {
        // `for each x in list { ... }`: every item of a list (SPEC.md
        // §7.17.2).
    } else if !p.failed() {
        p.error_unexpected("`to` and the last number");
    }
    if p.expect(TokenKind::LeftBrace, "`{`") {
        // What every round keeps true comes first (SPEC.md §7.19.7).
        while p.peek_kind() == Some(TokenKind::Keyword(Keyword::Invariants)) {
            p.member(|p| invariants(p, value_rule));
            p.block_broken |= p.member_failed;
        }
        function_block(p);
        p.close_brace();
    }
    p.statement_returns = false;
    SyntaxKind::FunctionFor
}

/// `repeat { statements }` (SPEC.md §7.51): rounds until a `return`; in
/// a function the checker reports it (`E0312`). Nothing runs after it, so
/// it returns.
fn function_repeat(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // repeat
    p.bump(); // {
    function_block(p);
    p.close_brace();
    p.statement_returns = true;
    p.statement_repeats = true;
    SyntaxKind::FunctionRepeat
}

/// `if condition { statements } else { statements }` in a function; `else
/// if` chains (SPEC.md §7.17.2). The statement returns when it has an
/// `else` and all its blocks return.
fn function_if(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // if
    p.start_node(SyntaxKind::IfCond);
    value_expr(p);
    p.finish_node();
    let mut returns = false;
    let mut then = false;
    if p.expect(TokenKind::LeftBrace, "`{`") {
        then = function_block(p);
        p.close_brace();
    }
    if p.at_marker("else") {
        p.start_node(SyntaxKind::ElseClause);
        p.bump();
        if p.at_marker("if") {
            p.start_node(SyntaxKind::IfMember);
            function_if(p);
            returns = then && p.statement_returns;
            p.finish_node();
        } else if p.expect(TokenKind::LeftBrace, "`{` or `if`") {
            returns = function_block(p) && then;
            p.close_brace();
        }
        p.finish_node();
    }
    p.statement_returns = returns;
    p.statement_repeats = false;
    SyntaxKind::IfMember
}

/// `when name { is Case { statements } ... }` (SPEC.md §7.29.5). The
/// statement returns when it has a case and every block returns.
fn function_when(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // when
    p.start_node(SyntaxKind::IfCond);
    value_expr(p);
    p.finish_node();
    let mut returns = true;
    let mut arms = 0;
    if p.expect(TokenKind::LeftBrace, "`{`") {
        while !p.failed() && p.peek_kind().is_some_and(|k| k != TokenKind::RightBrace) {
            if !p.at_keyword(Keyword::Is) {
                p.error_unexpected("`is` and a case, or `}`");
                break;
            }
            p.start_node(SyntaxKind::WhenArm);
            p.bump(); // is
            // `is AuditOption.never`: a case of an enumeration (SPEC.md
            // §7.53.5).
            if p.peek_kind() == Some(TokenKind::UpperName)
                && p.nth_kind(1) == Some(TokenKind::Dot)
                && p.nth_kind(2) == Some(TokenKind::LowerName)
            {
                p.start_node(SyntaxKind::ConstantExpr);
                p.bump();
                p.bump();
                p.bump();
                p.finish_node();
            } else if p.peek_kind() == Some(TokenKind::LowerName)
                && p.nth_kind(1) == Some(TokenKind::LeftBrace)
            {
                // `is never`: the checker says how a case is written
                // (SPEC.md §7.53.5).
                p.bump();
            } else {
                type_ref(p);
            }
            if p.expect(TokenKind::LeftBrace, "`{`") {
                returns &= function_block(p);
                p.close_brace();
            }
            p.finish_node();
            arms += 1;
        }
        p.close_brace();
    }
    p.statement_returns = returns && arms > 0;
    p.statement_repeats = false;
    SyntaxKind::WhenStmt
}

/// `expression` of SPEC.md §3: `implies`, right-associative.
fn value_expr(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    value_or(p);
    if p.at_keyword(Keyword::Implies) {
        p.bump();
        value_expr(p);
        p.wrap(checkpoint, SyntaxKind::BinaryExpr);
    }
}

fn value_or(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    value_and(p);
    while p.at_keyword(Keyword::Or) {
        p.bump();
        value_and(p);
        p.wrap(checkpoint, SyntaxKind::BinaryExpr);
    }
}

fn value_and(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    value_not(p);
    while p.at_keyword(Keyword::And) {
        p.bump();
        value_not(p);
        p.wrap(checkpoint, SyntaxKind::BinaryExpr);
    }
}

fn value_not(p: &mut Parser<'_>) {
    if p.at_keyword(Keyword::Not) {
        p.start_node(SyntaxKind::UnaryExpr);
        p.bump();
        value_not(p);
        p.finish_node();
    } else {
        comparison(p);
    }
}

fn at_comparison(p: &Parser<'_>) -> bool {
    !p.failed()
        && matches!(
            p.peek_kind(),
            Some(
                TokenKind::Equals
                    | TokenKind::EqualEqual
                    | TokenKind::NotEquals
                    | TokenKind::LeftAngle
                    | TokenKind::LessEquals
                    | TokenKind::RightAngle
                    | TokenKind::GreaterEquals
            )
        )
}

/// One comparison; comparisons do not chain (SPEC.md §7.17.3).
/// `option else fallback` (SPEC.md §7.27.8): binds tighter than a
/// comparison and looser than `+`; `a else b else c` is `a else (b else c)`.
fn else_expr(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    sum(p);
    if p.at_marker("else") {
        p.bump();
        else_expr(p);
        p.wrap(checkpoint, SyntaxKind::ElseExpr);
    }
}

fn comparison(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    else_expr(p);
    // `name is none` (SPEC.md §7.27.3): binds as a comparison does.
    if p.at_keyword(Keyword::Is) {
        p.bump();
        if p.at_marker("none") {
            p.bump();
            p.wrap(checkpoint, SyntaxKind::IsNoneExpr);
        } else if p.at(TokenKind::UpperName) {
            // `lifecycle is Draft or Placed` (SPEC.md §7.7): a test of the
            // states; `or` before a state name continues the set.
            state_set(p);
            p.wrap(checkpoint, SyntaxKind::IsStatesExpr);
        } else {
            p.error_unexpected(
                "a state (`lifecycle is Draft`) or `none` (`name is none`) after `is`",
            );
            return;
        }
        if at_comparison(p) || p.at_keyword(Keyword::Is) {
            p.error_unexpected(
                "`and`, `or` or the end of the expression (comparisons do not chain)",
            );
        }
        return;
    }
    if !at_comparison(p) {
        return;
    }
    if p.at(TokenKind::EqualEqual) {
        let fix = p.peek().map(|t| Fix::replace(t.span, "="));
        p.error_unexpected_with("`=` (equality is written with one `=`)", fix);
        return;
    }
    p.bump();
    else_expr(p);
    p.wrap(checkpoint, SyntaxKind::BinaryExpr);
    if at_comparison(p) || p.at_keyword(Keyword::Is) {
        p.error_unexpected("`and`, `or` or the end of the expression (comparisons do not chain)");
    }
}

fn sum(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    product(p);
    while p.at(TokenKind::Plus) || p.at(TokenKind::Minus) {
        p.bump();
        product(p);
        p.wrap(checkpoint, SyntaxKind::BinaryExpr);
    }
}

fn product(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    negation(p);
    while p.at(TokenKind::Star) {
        p.bump();
        negation(p);
        p.wrap(checkpoint, SyntaxKind::BinaryExpr);
    }
}

fn negation(p: &mut Parser<'_>) {
    if p.at(TokenKind::Minus) {
        p.start_node(SyntaxKind::UnaryExpr);
        p.bump();
        negation(p);
        p.finish_node();
    } else {
        postfix(p);
    }
}

fn postfix(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    primary(p);
    loop {
        if p.at(TokenKind::Dot) {
            p.bump();
            p.expect_name(NameClass::Lower);
            // `a.field(args)`: a call of the function the value keeps in
            // that field (SPEC.md §7.50.3).
            if p.at(TokenKind::LeftParen) && !p.on_new_line() {
                p.bump(); // (
                expressions(p, TokenKind::RightParen, "`,` or `)`");
                p.wrap(checkpoint, SyntaxKind::FieldCallExpr);
            } else {
                p.wrap(checkpoint, SyntaxKind::FieldExpr);
            }
        } else if p.at_marker("with") && p.nth_kind(1) == Some(TokenKind::LeftBrace) {
            p.bump(); // with
            p.bump(); // {
            if p.at(TokenKind::RightBrace) {
                p.error_unexpected("a field `name := expression` (`with` changes at least one)");
                p.bump(); // } (so that the member's recovery does not take it for the body's)
            } else {
                p.list(field_value);
                p.close_brace();
            }
            p.wrap(checkpoint, SyntaxKind::WithExpr);
        } else if p.at(TokenKind::PipeArrow) {
            // `value |> name(args)` (SPEC.md §7.38): the call `name(value,
            // args)`.
            p.bump();
            if p.at(TokenKind::LowerName) && p.nth_kind(1) == Some(TokenKind::LeftParen) {
                p.start_node(SyntaxKind::CallExpr);
                p.bump();
                p.bump();
                expressions(p, TokenKind::RightParen, "`,` or `)`");
                p.finish_node();
            } else {
                p.error_unexpected("a call `name(...)` (`|>` gives its left side to a function)");
            }
            p.wrap(checkpoint, SyntaxKind::PipeExpr);
        } else {
            return;
        }
    }
}

fn field_value(p: &mut Parser<'_>) -> SyntaxKind {
    if !at_fill(p) {
        p.error_unexpected("a field `name := expression`");
        return SyntaxKind::Error;
    }
    p.expect_name(NameClass::Lower);
    p.expect_fill();
    value_expr(p);
    SyntaxKind::FieldValue
}

/// `expression, ...` up to `close`; a trailing comma is allowed.
fn expressions(p: &mut Parser<'_>, close: TokenKind, expected: &str) {
    p.nesting += 1;
    while !p.failed() && !p.at(close) {
        value_expr(p);
        if p.at(TokenKind::Comma) {
            p.bump();
        } else {
            break;
        }
    }
    if p.expect(close, expected) {
        p.nesting -= 1;
    }
}

fn primary(p: &mut Parser<'_>) {
    if p.failed() {
        return;
    }
    match p.peek_kind() {
        Some(
            TokenKind::Integer
            | TokenKind::Decimal
            | TokenKind::String
            | TokenKind::Keyword(Keyword::True | Keyword::False),
        ) => {
            p.start_node(SyntaxKind::ValueLiteral);
            p.bump();
            p.finish_node();
        }
        // `lambda a, b => expression` (SPEC.md §7.39.2). `lambda` is a
        // word only here: before a name or `=>`.
        Some(TokenKind::LowerName)
            if p.at_marker("lambda")
                && matches!(
                    p.nth_kind(1),
                    Some(TokenKind::LowerName | TokenKind::FatArrow)
                ) =>
        {
            p.start_node(SyntaxKind::LambdaExpr);
            p.bump();
            while !p.failed() && p.at(TokenKind::LowerName) {
                p.start_node(SyntaxKind::LambdaParam);
                p.bump();
                if p.at(TokenKind::Colon) {
                    p.bump();
                    type_ref(p);
                }
                p.finish_node();
                if p.at(TokenKind::Comma) {
                    p.bump();
                    if !p.at(TokenKind::LowerName) {
                        p.error_unexpected("a name of the lambda");
                    }
                } else {
                    break;
                }
            }
            if p.expect(TokenKind::FatArrow, "`,` or `=>`") {
                value_expr(p);
            }
            p.finish_node();
        }
        Some(TokenKind::LowerName) if p.nth_kind(1) == Some(TokenKind::LeftParen) => {
            p.start_node(SyntaxKind::CallExpr);
            p.bump();
            p.bump();
            expressions(p, TokenKind::RightParen, "`,` or `)`");
            p.finish_node();
        }
        // A name; `value` names the value itself in the rules of a
        // refinement (SPEC.md §7.23.2).
        Some(TokenKind::LowerName) => {
            p.start_node(SyntaxKind::NameExpr);
            p.bump();
            p.finish_node();
        }
        // `Type.name`, a constant (SPEC.md §7.42.3).
        Some(TokenKind::UpperName)
            if p.nth_kind(1) == Some(TokenKind::Dot)
                && p.nth_kind(2) == Some(TokenKind::LowerName)
                && p.nth_kind(3) != Some(TokenKind::LeftParen) =>
        {
            p.start_node(SyntaxKind::ConstantExpr);
            p.bump();
            p.bump();
            p.bump();
            p.finish_node();
        }
        // `Effect.name(args)` (SPEC.md §7.26.4).
        Some(TokenKind::UpperName) if p.nth_kind(1) == Some(TokenKind::Dot) => operation_call(p),
        // `Identity<OrderLine> { value := code }` (SPEC.md §7.14.9),
        // `Pair<String, List<Int>> { ... }` (§7.49.4): a value of a type
        // with type arguments.
        Some(TokenKind::UpperName) if typed_record_ahead(p) => {
            p.start_node(SyntaxKind::RecordExpr);
            p.bump();
            p.start_node(SyntaxKind::TypeArgs);
            p.bump();
            type_ref(p);
            while p.at(TokenKind::Comma) {
                p.bump();
                type_ref(p);
            }
            p.expect(TokenKind::RightAngle, "`>`");
            p.finish_node();
            p.bump();
            p.list(field_value);
            p.close_brace();
            p.finish_node();
        }
        // A value without fields written by its name alone (SPEC.md
        // §7.29.1): `TooLow`, also where a block follows (`if x = TooLow {`).
        Some(TokenKind::UpperName)
            if p.nth_kind(1) != Some(TokenKind::LeftBrace)
                || !(p.nth_kind(2) == Some(TokenKind::RightBrace)
                    || (p.nth_kind(2) == Some(TokenKind::LowerName)
                        && p.nth_kind(3) == Some(TokenKind::ColonEquals))) =>
        {
            p.start_node(SyntaxKind::RecordExpr);
            p.bump();
            p.finish_node();
        }
        Some(TokenKind::UpperName) => {
            p.start_node(SyntaxKind::RecordExpr);
            p.bump();
            if p.expect(
                TokenKind::LeftBrace,
                "`{` (a value is written `Name { field := ... }`)",
            ) {
                p.list(field_value);
                p.close_brace();
            }
            p.finish_node();
        }
        Some(TokenKind::LeftBracket) => {
            p.start_node(SyntaxKind::ListExpr);
            p.bump();
            expressions(p, TokenKind::RightBracket, "`,` or `]`");
            p.finish_node();
        }
        Some(TokenKind::LeftParen) => {
            p.start_node(SyntaxKind::GroupExpr);
            p.bump();
            p.nesting += 1;
            value_expr(p);
            if p.expect(TokenKind::RightParen, "`)`") {
                p.nesting -= 1;
            }
            p.finish_node();
        }
        _ => p.error_unexpected("an expression"),
    }
}

/// Whether `Name<...> {` follows: type arguments of names, `<`, `>` and
/// `,` only, then `{`.
fn typed_record_ahead(p: &Parser<'_>) -> bool {
    if p.nth_kind(1) != Some(TokenKind::LeftAngle) {
        return false;
    }
    let mut depth = 0usize;
    let mut n = 1;
    loop {
        match p.nth_kind(n) {
            Some(TokenKind::LeftAngle) => depth += 1,
            Some(TokenKind::RightAngle) => {
                depth -= 1;
                if depth == 0 {
                    return p.nth_kind(n + 1) == Some(TokenKind::LeftBrace);
                }
            }
            Some(TokenKind::UpperName) => {}
            Some(TokenKind::Comma) if depth > 0 => {}
            _ => return false,
        }
        n += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    fn parse_text(text: &str) -> (SyntaxNode, Vec<Diagnostic>) {
        let (tokens, mut diagnostics) = lex("T.entia", text);
        let parse = parse("T.entia", &tokens, false);
        diagnostics.extend(parse.diagnostics.clone());
        (parse.syntax(), diagnostics)
    }

    fn codes(text: &str) -> Vec<(&'static str, u32, u32)> {
        parse_text(text)
            .1
            .iter()
            .map(|d| (d.code, d.span.start.line, d.span.start.column))
            .collect()
    }

    #[test]
    fn lossless() {
        let text = "/// doc\naggregate T { // c\n  a: List<Int>\n  s: S\n  invariants {\n    ij: true implies false\n      or true\n  }\n}\n";
        let (root, diagnostics) = parse_text(text);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(root.text().to_string(), text);
    }

    #[test]
    fn operator_declarations() {
        let text =
            "operator \"<=\"(a: Money, b: Money): Bool {\n    return a.amount <= b.amount\n}\n";
        let (root, diagnostics) = parse_text(text);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(root.text().to_string(), text);
        let function = crate::ast::lower(&root, text).function.expect("a function");
        assert_eq!(function.name.text, "atMost.operator.Money.Money");
        assert_eq!(function.operator.expect("an operator").text, "<=");
        // Without the quotes: one syntax error, at what should be quoted.
        assert_eq!(
            codes("operator +(a: Money, b: Money): Money {\n    return a\n}\n"),
            [("E0100", 1, 10)]
        );
        // `operator` is a name anywhere else.
        assert!(codes("function f(operator: Int): Int {\n    return operator\n}\n").is_empty());
    }

    #[test]
    fn expression_shapes() {
        let (root, _) = parse_text(
            "aggregate T { invariants { ij: a is A and b is B or not c is C implies true implies false } }",
        );
        let kinds: Vec<SyntaxKind> = root
            .descendants()
            .map(|n| n.kind())
            .filter(|k| {
                use SyntaxKind::*;
                matches!(
                    k,
                    BinaryExpr | IsStatesExpr | NameExpr | UnaryExpr | ValueLiteral
                )
            })
            .collect();
        use SyntaxKind::*;
        assert_eq!(
            kinds,
            [
                BinaryExpr,
                BinaryExpr,
                BinaryExpr,
                IsStatesExpr,
                NameExpr,
                IsStatesExpr,
                NameExpr,
                UnaryExpr,
                IsStatesExpr,
                NameExpr,
                BinaryExpr,
                ValueLiteral,
                ValueLiteral
            ]
        );
    }

    #[test]
    fn chains() {
        let body = |e: &str| format!("function f(a: Int): Int {{\n    return {e}\n}}");
        assert_eq!(codes(&body("a |> g()")), []);
        assert_eq!(codes(&body("a |> g(1) |> h()")), []);
        assert_eq!(codes(&body("a\n        |> g(1)\n        |> h()")), []);
        assert_eq!(codes(&body("(a + 1) |> g() + a.b |> h(2)")), []);
        // Only a call follows `|>` (SPEC.md §7.38.1).
        assert_eq!(codes(&body("a |> g")), [("E0100", 2, 17)]);
        assert_eq!(codes(&body("a |> 4")), [("E0100", 2, 17)]);
        assert_eq!(codes(&body("a |> Console.write()")), [("E0100", 2, 17)]);
        // It is the call with the left side first.
        let text = body("a |> g(1) |> h()");
        let (root, _) = parse_text(&text);
        let function = crate::ast::lower(&root, &text)
            .function
            .expect("a function");
        let crate::ast::Statement::Return(result) = &function.body[0] else {
            panic!("a return");
        };
        let crate::ast::ValueExprKind::Call { name, args, .. } = &result.kind else {
            panic!("a call");
        };
        assert_eq!(name.text, "h");
        let crate::ast::ValueExprKind::Call { name, args, .. } = &args[0].kind else {
            panic!("a call");
        };
        assert_eq!(name.text, "g");
        assert_eq!(args.len(), 2);
    }

    #[test]
    fn lambdas() {
        let body = |e: &str| format!("function f(a: Int): Int {{\n    return {e}\n}}");
        assert_eq!(codes(&body("g(a, lambda n => n + 1)")), []);
        assert_eq!(codes(&body("a |> g(lambda n, m => n + m)")), []);
        assert_eq!(codes(&body("g(lambda => 0, a)")), []);
        assert_eq!(codes(&body("g(lambda n: Int, m: List<Int> => n)")), []);
        assert_eq!(codes(&body("g(lambda n => h(n, lambda m => m))")), []);
        // `lambda` is a name where no name or `=>` follows it.
        assert_eq!(codes(&body("lambda + a")), []);
        assert_eq!(codes(&body("g(lambda)")), []);
        // The names, `=>`, one expression (SPEC.md §7.39.2).
        assert_eq!(codes(&body("g(lambda n)")), [("E0100", 2, 22)]);
        assert_eq!(codes(&body("g(lambda n =>)")), [("E0100", 2, 25)]);
        assert_eq!(codes(&body("g(lambda n, => n)")), [("E0100", 2, 24)]);
        // A parameter that takes a function (§7.39.1).
        assert_eq!(
            codes("function f(a: Int, keep: function(Int, Int): Bool): Int {\n    return a\n}"),
            []
        );
        assert_eq!(
            codes("function f(make: function(): Int): Int {\n    return make()\n}"),
            []
        );
        assert_eq!(
            codes("function f(make: function(Int)): Int {\n    return 1\n}"),
            [("E0100", 1, 31)]
        );
        let text = body("g(lambda n: Int, m => n)");
        let (root, _) = parse_text(&text);
        let function = crate::ast::lower(&root, &text)
            .function
            .expect("a function");
        let crate::ast::Statement::Return(result) = &function.body[0] else {
            panic!("a return");
        };
        let crate::ast::ValueExprKind::Call { args, .. } = &result.kind else {
            panic!("a call");
        };
        let crate::ast::ValueExprKind::Lambda { params, .. } = &args[0].kind else {
            panic!("a lambda");
        };
        assert_eq!(params.len(), 2);
        assert_eq!(
            params[0].1.as_ref().map(|t| t.name.text.as_str()),
            Some("Int")
        );
        assert!(params[1].1.is_none());
    }

    #[test]
    fn is_none_in_a_function() {
        let body = |e: &str| format!("function f(a: Option<Int>): Bool {{\n    return {e}\n}}");
        assert_eq!(codes(&body("a is none")), []);
        assert_eq!(codes(&body("not (a is none) or a is none")), []);
        // `none` or states follow `is` (SPEC.md §7.27.3, §7.7).
        assert_eq!(codes(&body("a is some")), [("E0100", 2, 17)]);
        // A state after `is` parses (SPEC.md §7.7); the checker says
        // where it may stand.
        assert_eq!(codes(&body("a is Open")), []);
        // It does not chain, as a comparison does not.
        assert_eq!(codes(&body("a is none = true")), [("E0100", 2, 22)]);
        assert_eq!(codes(&body("a = a is none")), [("E0100", 2, 18)]);
    }

    #[test]
    fn recovers_per_member() {
        assert_eq!(
            codes("value T {\n    a Int\n    b:\n    c: Int\n}"),
            [("E0100", 2, 7), ("E0100", 3, 7)]
        );
    }

    #[test]
    fn a_member_ends_at_the_end_of_its_line() {
        assert_eq!(codes("value T {\n    a: Int\n    b: Int\n}"), []);
        // An expression goes on after a line break when it is not done.
        assert_eq!(
            codes("function f(a: Int): Int {\n    return a +\n        a\n        - 1\n}"),
            []
        );
        // Two members on one line.
        assert_eq!(codes("value T { a: Int b: Int }"), [("E0100", 1, 18)]);
        // A field may be called `identity`; the marker comes first.
        assert_eq!(codes("value T {\n    a: Int\n    identity: Int\n}"), []);
        // `unique` is not a word of the language (dropped 2026-12-11 until
        // it is designed), and `key` after the type is no marker.
        assert_eq!(
            codes("aggregate T {\n    unique code: Int\n}"),
            [("E0100", 2, 12)]
        );
        assert_eq!(
            codes("entity T {\n    id: String key\n}"),
            [("E0100", 2, 16)]
        );
        assert_eq!(
            codes("entity T {\n    id: String unique\n}"),
            [("E0100", 2, 16)]
        );
    }

    #[test]
    fn comma_after_member() {
        assert_eq!(
            codes("value T {\n    a: Int,\n    b: Int, // note\n}"),
            [("E0100", 2, 11), ("E0100", 3, 11)]
        );
        // On one line a `,` separates members; before `}` it is E0100.
        assert_eq!(codes("value T { a: Int, b: Int }"), []);
        assert_eq!(codes("value T { a: Int, b: Int, }"), [("E0100", 1, 25)]);
    }

    #[test]
    fn wrong_name_class_has_fix() {
        let (_, diagnostics) = parse_text("aggregate T { invariants { AlwaysHolds: true } }");
        let fix = diagnostics[0].fix.as_ref().expect("fix");
        assert_eq!(fix.edits[0].text, "alwaysHolds");
        let (_, diagnostics) = parse_text("value T { Amount: Int }");
        assert_eq!(diagnostics[0].fix.as_ref().unwrap().edits[0].text, "amount");
        assert_eq!(
            convert_name("money", NameClass::Upper).as_deref(),
            Some("Money")
        );
        assert_eq!(
            convert_name("orderLine", NameClass::Upper).as_deref(),
            Some("OrderLine")
        );
    }

    #[test]
    fn lexical_errors_suppress_syntax_errors_in_their_member() {
        assert_eq!(codes("value T {\n    a_b: Int\n}"), [("E0001", 2, 6)]);
        // A lexical error elsewhere does not hide a syntax error in another member.
        assert_eq!(
            codes("value T {\n    a: Int#\n    b Int\n}"),
            [("E0001", 2, 11), ("E0100", 3, 7)]
        );
    }

    #[test]
    fn declarations_per_file() {
        assert_eq!(codes(""), [("E0212", 1, 1)]);
        assert_eq!(codes("// only a comment\n"), [("E0212", 1, 1)]);
        assert_eq!(codes("value A {}\naggregate B {}"), [("E0212", 2, 1)]);
        assert_eq!(codes("value A {} x"), [("E0100", 1, 12)]);
        assert_eq!(codes("x"), [("E0100", 1, 1)]);
    }

    #[test]
    fn unsupported_constructs() {
        assert_eq!(codes("query listOrders { a b { c } }"), [("E0900", 1, 1)]);
        assert_eq!(
            codes("aggregate T {\n    scope s { x == y }\n}"),
            [("E0900", 2, 5)]
        );
        assert_eq!(
            codes("action T.a() where x and y requires z when s is A { }"),
            [("E0100", 1, 14)]
        );
    }

    #[test]
    fn invariants_block() {
        assert_eq!(codes("aggregate T { invariants {} }"), [("E0100", 1, 27)]);
        assert_eq!(
            codes("aggregate T { invariants { true } }"),
            [("E0100", 1, 28)]
        );
        assert_eq!(codes("value T { invariants { ab: 1 > 0 } }"), []);
        // `invariant name { }` is no form at all: an ordinary syntax error.
        for text in [
            "aggregate T { invariant ab { true } }",
            "value T { invariant ab { 1 > 0 } }",
        ] {
            let found = codes(text);
            assert!(
                !found.is_empty() && found.iter().all(|c| c.0 == "E0100"),
                "{found:?}"
            );
        }
    }

    #[test]
    fn actions() {
        let text = "action Order.confirm(by: User, n: List<Int>,) {\n    requires {\n        isA: s is A\n    }\n\n    s: A or B to C { f := by }\n    t: X to Y\n    n := m\n    lines.append(line)\n}\n";
        let (root, diagnostics) = parse_text(text);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(root.text().to_string(), text);
        let kinds: Vec<SyntaxKind> = root.descendants().map(|n| n.kind()).collect();
        use SyntaxKind::*;
        for kind in [
            ActionDecl,
            ParamList,
            Param,
            Requires,
            RequiresRule,
            Move,
            Supplies,
            FieldInit,
            Assign,
            ListEdit,
        ] {
            assert!(kinds.contains(&kind), "{kind:?}");
        }
        assert_eq!(
            codes(
                "constructor O.p(c: C) {\n    return O {\n        c := c\n        s: A { x := y }\n        t: B\n    }\n}"
            ),
            []
        );
        assert_eq!(
            codes("deletion O.d() {\n    requires {\n        a: s is A\n    }\n}"),
            []
        );
        assert_eq!(codes("deletion O.d() {}"), []);
        assert_eq!(codes("action O.d(k: K) {\n    lines[k].drop()\n}"), []);
        assert_eq!(
            codes("action O.d(k: K) {\n    lines[k].drop(k)\n}"),
            [("E0100", 2, 19)]
        );
        // The old form is gone.
        assert_eq!(
            codes("action O.d(k: K) {\n    lines.remove(lines[k].drop())\n}"),
            [("E0100", 2, 23)]
        );
        assert_eq!(codes("action O.d() {}"), []);
        assert_eq!(codes("action O.d {}"), [("E0100", 1, 12)]);
        // The old markers are gone.
        assert_eq!(codes("action O.p() new {}"), [("E0100", 1, 14)]);
        assert_eq!(codes("action O.d() delete"), [("E0100", 1, 14)]);
        assert_eq!(
            codes("constructor O.p() when s is A {}"),
            [("E0100", 1, 19)]
        );
        assert_eq!(codes("deletion O.d() { s: A to B }"), [("E0100", 1, 18)]);
        // A constructor has `requires`, `let`s (D2) and `if`s (X1b-2);
        // other statements are reserved.
        assert_eq!(
            codes("constructor O.p() {\n    let x := 1\n    return O {}\n}"),
            []
        );
        assert_eq!(
            codes(
                "constructor O.p() {\n    if x {\n        return O {}\n    }\n    return O {}\n}"
            ),
            []
        );
        assert_eq!(
            codes("constructor O.p() {\n    repeat {\n    }\n    return O {}\n}"),
            [("E0900", 2, 5)]
        );
        // Nothing follows a return, and a branch has no `requires`.
        assert_eq!(
            codes("constructor O.p() {\n    return O {}\n    let x := 1\n}"),
            [("E0100", 3, 5)]
        );
        assert_eq!(
            codes(
                "constructor O.p() {\n    if x {\n        requires {\n        }\n    }\n    return O {}\n}"
            ),
            [("E0100", 3, 9)]
        );
        assert_eq!(
            codes("action O.d() {\n    s: A to\n    t := u\n}"),
            [("E0100", 2, 12)]
        );
        // `->` is no longer a form (SPEC.md §7.1.1).
        assert_eq!(
            codes("action O.d() {\n    s: A -> B\n}"),
            [("E0100", 2, 10)]
        );
    }

    #[test]
    fn action_header_error_drops_action() {
        let (root, _) = parse_text("action O.D() { s: A to B }");
        let decl = root.children().next().unwrap();
        assert_eq!(decl.kind(), SyntaxKind::ActionDecl);
        assert!(decl.children().any(|n| n.kind() == SyntaxKind::Error));
        assert!(decl.children().any(|n| n.kind() == SyntaxKind::Move));
    }

    #[test]
    fn eof_inside_declaration() {
        assert_eq!(codes("value T {\n    a: Int\n"), [("E0100", 3, 1)]);
    }
}
