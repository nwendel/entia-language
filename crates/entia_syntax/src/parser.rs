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
        test: None,
        nesting: 0,
        texts: Vec::new(),
        header: None,
        member_failed: false,
        statement_returns: false,
        statement_repeats: false,
        block_broken: false,
        member_start: 0,
        intrinsic: false,
        body: Body::Function,
        gives: true,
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

/// A test with `is` that was parsed: places in the tokens, each end the one
/// after the last.
struct Test {
    /// With the parentheses around it.
    all: (usize, usize),
    inner: (usize, usize),
    is: usize,
    not: Option<usize>,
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
    /// The last test with `is`.
    test: Option<Test>,
    /// Open `(` and `[` of the argument being parsed (SPEC.md §7.16.3), so
    /// that recovery skips the whole broken member.
    nesting: usize,
    /// The nesting around each text whose expression is being parsed.
    texts: Vec<usize>,
    /// The nesting at which an expression in front of a block is parsed
    /// (`if size = Small {`): a `{` after a name there may open the block.
    header: Option<usize>,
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
    /// What the statements being parsed are the body of.
    body: Body,
    /// It gives a value: its `return` is followed by one.
    gives: bool,
}

/// The declarations with a body of statements. The statements are the same
/// in all of them (SPEC.md §3); this says only how a report calls it, and
/// which blocks of rules come first.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    Function,
    Command,
    Action,
    Constructor,
    Deletion,
}

impl Body {
    fn text(self) -> &'static str {
        match self {
            Body::Function => "a function",
            Body::Command => "a command",
            Body::Action => "an action",
            Body::Constructor => "a constructor",
            Body::Deletion => "a deletion",
        }
    }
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

    /// A `,` at the start or end of a line or before `}` (SPEC.md §3): an ordinary
    /// `E0100`. The comma is skipped and parsing goes on as if the line
    /// ended there.
    fn comma_expected(&mut self, span: Span, expected: &str) {
        let diagnostic = Diagnostic::new(
            Code::UnexpectedToken,
            self.file,
            span,
            format!("expected {expected}, found `,`"),
        )
        .with_expected(expected)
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
    fn recover(&mut self, open: usize, mut texts: Vec<usize>) {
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
                TokenKind::TextStart => {
                    texts.push(depth);
                    depth += 1;
                }
                // It closes what its expressions left open.
                TokenKind::TextEnd => depth = texts.pop().unwrap_or(depth),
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

    /// Whether the token `n` places on is `kind` and goes on with the one
    /// before it: a `(` or `[` that starts a line does not (SPEC.md §3,
    /// "Read with the grammar").
    fn goes_on(&self, n: usize, kind: TokenKind) -> bool {
        let before = match n {
            0 => Some(self.last_end.line),
            n => self.nth_token(n - 1).map(|t| t.span.end.line),
        };
        !self.failed()
            && self
                .nth_token(n)
                .is_some_and(|t| t.kind == kind && Some(t.span.start.line) == before)
    }

    /// One member, in its own scope (module docs). A member ends at the end
    /// of its line: the next member starts on a new line, or the list ends
    /// with `}` (SPEC.md §3). Two members on one line are separated by `,`;
    /// a `,` at the start or end of a line or before `}` is `E0100`.
    fn member(&mut self, item: Item) {
        let checkpoint = self.checkpoint();
        self.begin();
        let base = self.nesting;
        let texts = self.texts.len();
        let outer_start = std::mem::replace(&mut self.member_start, self.pos);
        let outer_header = self.header.take();
        let kind = item(self);
        if !self.failed() {
            match self.peek() {
                None => {}
                Some(t) if t.kind == TokenKind::RightBrace => {}
                // `,` separates two members written on one line; anywhere
                // else it is `E0100`.
                Some(t) if t.kind == TokenKind::Comma => {
                    let span = t.span;
                    let starts_line = self.on_new_line();
                    self.bump();
                    let separates = !starts_line
                        && self.peek_kind() != Some(TokenKind::RightBrace)
                        && self.peek().is_some()
                        && !self.on_new_line();
                    if starts_line {
                        self.comma_expected(
                            span,
                            "the next member (the line break ends the last one)",
                        );
                    } else if !separates {
                        self.comma_expected(span, "the end of the line");
                    }
                }
                Some(_) if self.on_new_line() => {}
                Some(_) => self.error_unexpected("`,` or the end of the line"),
            }
        }
        if self.failed() {
            let around = self.texts[texts..].iter().map(|n| n - base).collect();
            self.recover(self.nesting - base, around);
        }
        self.nesting = base;
        self.texts.truncate(texts);
        self.member_start = outer_start;
        self.header = outer_header;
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
            // `constant howTrue`, `constant Int.zero` (SPEC.md §7.42.4).
            "constant" if self.at(TokenKind::LowerName) => self.expect_name(NameClass::Lower),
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
            // `constructor` and `deletion` are words with this meaning only
            // here, before `Type.name` (SPEC.md §7.25).
            Some(TokenKind::LowerName)
                if (self.at_marker("constructor") || self.at_marker("deletion"))
                    && self.nth_kind(1) == Some(TokenKind::UpperName) =>
            {
                self.constructor_decl()
            }
            Some(TokenKind::Keyword(Keyword::Command)) => self.command_decl(),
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
            // `Type.name` or `name` (SPEC.md §7.42).
            Some(TokenKind::LowerName) if self.at_marker("constant") => self.constant_decl(),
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
    fn action_decl(&mut self) {
        self.start_node(SyntaxKind::ActionDecl);
        let header = self.checkpoint();
        self.begin();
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
            self.statements(Body::Action, false, failed);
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
        let deletion = self.at_marker("deletion");
        self.start_node(if deletion {
            SyntaxKind::DeletionDecl
        } else {
            SyntaxKind::ConstructorDecl
        });
        let header = self.checkpoint();
        self.begin();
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
            match deletion {
                true => self.statements(Body::Deletion, false, failed),
                false => self.statements(Body::Constructor, true, failed),
            };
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
        let open = self.expect(TokenKind::LeftBrace, "`{`");
        // `fails { NotFound }` (SPEC.md §7.60.3).
        if open && self.at_marker("fails") {
            self.list(|p| match p.at_marker("fails") {
                true => names_block(p, SyntaxKind::Fails, "a failure, as in `NotFound`"),
                false => {
                    p.error_unexpected("`}`: an operation has only its `fails` block");
                    SyntaxKind::Error
                }
            });
            self.close_brace();
        } else {
            self.expect(
                TokenKind::RightBrace,
                "`}` or `fails`: an operation has only its `fails` block",
            );
        }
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

    /// `command name(params) { uses { Effect } statements }` (SPEC.md
    /// §7.16): every command has this one form; `uses` is there when the
    /// command uses effects (SPEC.md §7.26.3).
    /// A broken header drops the command.
    fn command_decl(&mut self) {
        self.start_node(SyntaxKind::CommandDecl);
        self.begin();
        self.bump(); // command
        self.expect_name(NameClass::Lower);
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
            let returned = self.statements(Body::Command, gives, failed);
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
    /// `constant Type.name := expression` or `constant name := expression`,
    /// or with its type written, `constant name: Type := expression` (SPEC.md
    /// §7.42.1).
    fn constant_decl(&mut self) {
        self.start_node(SyntaxKind::ConstantDecl);
        self.begin();
        self.start_node(SyntaxKind::Marker);
        self.bump(); // constant
        self.finish_node();
        if self.at(TokenKind::UpperName) {
            self.expect_name(NameClass::Upper);
            self.expect(
                TokenKind::Dot,
                "`.` and the name of the constant, as in `Int.zero` (a constant that belongs to no \
                 type has a name with a lower case first letter, as in `limit`)",
            );
        }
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
            if intrinsic {
                if self.at_keyword(Keyword::Requires) {
                    self.member(requires);
                }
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
            } else if !self.statements(Body::Function, true, failed) && !self.block_broken {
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

    /// A body up to its `}` (SPEC.md §3): `uses`, `requires` and `ensures`,
    /// then its statements. Every kind of declaration is read the same; what
    /// one of them may not have is reported with the reason. Whether the
    /// statements return.
    fn statements(&mut self, body: Body, gives: bool, broken: bool) -> bool {
        self.body = body;
        self.gives = gives;
        self.block_broken = broken;
        if self.at_marker("uses") && self.nth_kind(1) == Some(TokenKind::LeftBrace) {
            self.head(uses_block, |p| {
                (body != Body::Command).then(|| {
                    let message = format!("only a command uses effects, {} does not", p);
                    (Code::EffectInFunction, message)
                })
            });
        }
        if self.at_keyword(Keyword::Requires) {
            self.head(requires, |_| {
                (body == Body::Command).then(|| {
                    let message = "a command has no `requires`: what it is given comes from \
                                   outside, so test it with `if`";
                    (Code::ActionFormMismatch, message.to_string())
                })
            });
        }
        if self.at_keyword(Keyword::Ensures) {
            self.head(ensures, |p| match body {
                Body::Function => None,
                Body::Command if gives => None,
                Body::Command => Some((
                    Code::ActionFormMismatch,
                    "`ensures` says what the `result` is, and this command gives none".to_string(),
                )),
                _ => Some((
                    Code::NotYetSupported,
                    format!("`ensures` of {p} is not supported yet"),
                )),
            });
        }
        let returned = block(self);
        self.body = Body::Function;
        self.gives = true;
        returned
    }

    /// One of the blocks in front of a body's statements, with the reason
    /// when this kind of declaration may not have it.
    fn head(&mut self, item: Item, refused: impl Fn(&str) -> Option<(Code, String)>) {
        if let Some((code, message)) = refused(self.body.text()) {
            let span = self.current_span();
            let found = format!("`{}`", self.peek().map_or("", |t| &t.text));
            self.push(Diagnostic::new(code, self.file, span, message).with_found(found));
        }
        self.member(item);
        self.block_broken |= self.member_failed;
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
/// say that a state is a declaration of its own (SPEC.md §7.1).
fn value_member(p: &mut Parser<'_>) -> SyntaxKind {
    match p.peek_kind() {
        _ if at_audit_clause(p) => unsupported_member(p),
        _ if at_state_dim(p) => state_dim(p),
        Some(TokenKind::Keyword(Keyword::Invariants)) => invariants(p, rule),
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

/// `name: condition` in an `invariants` block: of a value, a loop, an
/// aggregate or an entity (SPEC.md §7.7).
fn rule(p: &mut Parser<'_>) -> SyntaxKind {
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
        Some(TokenKind::Keyword(Keyword::Invariants)) => invariants(p, rule),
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
        Some(TokenKind::Keyword(Keyword::Invariants)) => invariants(p, rule),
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
    // continues the list; `or` before anything else is the operator, also
    // before a value that starts with such a name (`or Int.zero = n`).
    while p.at_keyword(Keyword::Or)
        && p.nth_kind(1) == Some(TokenKind::UpperName)
        && !value_goes_on(p, 2)
    {
        p.bump();
        p.expect_name(NameClass::Upper);
    }
    p.finish_node();
}

/// What stands after an `is`, in an expression and in a `when` (SPEC.md
/// §7.61.1): `Draft or Placed`, `none`, `AuditOption.never`. An `or` goes
/// on with the list where one more of these follows, and is the operator
/// before anything else, also before a value that starts with such a name
/// (`or Int.zero = n`).
fn pattern_set(p: &mut Parser<'_>, goes_on: fn(&Parser<'_>) -> bool) {
    if p.failed() {
        return;
    }
    p.start_node(SyntaxKind::PatternSet);
    pattern(p);
    while p.at_keyword(Keyword::Or) && goes_on(p) {
        p.bump();
        pattern(p);
    }
    p.finish_node();
}

fn pattern(p: &mut Parser<'_>) {
    match (p.peek_kind(), p.nth_kind(1), p.nth_kind(2)) {
        // A case of an enumeration (SPEC.md §7.53.5).
        (Some(TokenKind::UpperName), Some(TokenKind::Dot), Some(TokenKind::LowerName)) => {
            constant(p);
        }
        // `is none`; and `is never {`: the checker says how a case is
        // written.
        (Some(TokenKind::Keyword(Keyword::None)), ..)
        | (Some(TokenKind::LowerName), Some(TokenKind::LeftBrace), _) => p.bump(),
        _ => type_ref(p),
    }
}

/// Whether one more of a [`pattern_set`] follows the `or` here.
fn pattern_ahead(p: &Parser<'_>) -> bool {
    let after = match (p.nth_kind(1), p.nth_kind(2), p.nth_kind(3)) {
        (Some(TokenKind::Keyword(Keyword::None)), ..) => 2,
        (Some(TokenKind::UpperName), Some(TokenKind::Dot), Some(TokenKind::LowerName)) => 4,
        _ => match type_end(p, 1) {
            Some(end) => end,
            None => return false,
        },
    };
    p.nth_kind(after) != Some(TokenKind::LeftParen) && !value_goes_on(p, after)
}

// ---- action bodies (SPEC.md §3, §7.12) -------------------------------------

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
    names_block(p, SyntaxKind::Uses, "an effect, as in `Console`")
}

/// `uses { Console }` and `fails { NotFound }`: one name or more.
fn names_block(p: &mut Parser<'_>, block: SyntaxKind, of: &str) -> SyntaxKind {
    p.bump(); // uses or fails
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
                format!("expected the name of {of}, found {found}"),
            )
            .with_expected(format!(
                "the name of {}",
                of.split(',').next().unwrap_or(of)
            ))
            .with_found(found);
            p.push(diagnostic);
        }
        p.close_brace();
    }
    block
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
        && p.goes_on(3, TokenKind::LeftParen)
}

/// Whether a call starts here, `call` of the grammar: of a function, an
/// operation (SPEC.md §7.26.4), an action (§7.28.2), another action
/// (§7.13.2), a command (§7.52.3), a deletion (§7.25.2), or `append` and
/// `remove` of a list (§7.12.11).
fn at_call(p: &Parser<'_>) -> bool {
    let place = after_place(p);
    p.at(TokenKind::LowerName) && matches!(place, Some((TokenKind::LeftParen, _)))
        || (p.at_keyword(Keyword::Own) || at_constant(p))
            && matches!(place, Some((TokenKind::LeftParen, true)))
        || at_operation_call(p)
}

// ---- functions and expressions (SPEC.md §7.17) -------------------------------

/// `requires { name: expression }`, the rules of any body (SPEC.md §7.19.2,
/// §7.12.1).
fn requires(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // requires
    if p.expect(TokenKind::LeftBrace, "`{`") {
        let starts = p.list(|p| {
            p.expect_name(NameClass::Lower);
            p.expect(TokenKind::Colon, "`:` after the name of the rule");
            if !p.failed() {
                p.start_node(SyntaxKind::Condition);
                value_expr(p);
                p.finish_node();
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
fn ensures(p: &mut Parser<'_>) -> SyntaxKind {
    requires(p);
    SyntaxKind::Ensures
}

/// The statements of a function body or of a block in it, up to its `}`
/// (SPEC.md §7.17.2). Whether the block returns: its last statement does.
fn block(p: &mut Parser<'_>) -> bool {
    let mut returned = false;
    let mut repeated = false;
    let mut reported = false;
    while p.peek_kind().is_some_and(|k| k != TokenKind::RightBrace) {
        let span = p.current_span();
        if p.peek_kind() == Some(TokenKind::Keyword(Keyword::Ensures)) {
            let message = match p.body {
                Body::Command if !p.gives => "a command has no `ensures` block unless it gives \
                                              a value: `command name(...): Type`"
                    .to_string(),
                Body::Command => "a command has at most one `ensures` block, and it comes right \
                                  after `uses`"
                    .to_string(),
                Body::Function => "a function has at most one `ensures` block, and it comes \
                                   before the statements of the body, after `requires`"
                    .to_string(),
                other => format!("{} has no `ensures` block", other.text()),
            };
            p.push(
                Diagnostic::new(Code::UnexpectedToken, p.file, span, message)
                    .with_expected("a `let`, an `if` or a `return`"),
            );
            p.member(ensures);
            p.block_broken = true;
            continue;
        }
        if p.peek_kind() == Some(TokenKind::Keyword(Keyword::Requires)) {
            let message = match p.body {
                // Nobody calls it with a proof (SPEC.md §7.26.4).
                Body::Command => "a command has no `requires` block".to_string(),
                other => format!(
                    "{} has at most one `requires` block, and it comes first in the body",
                    other.text()
                ),
            };
            p.push(
                Diagnostic::new(Code::UnexpectedToken, p.file, span, message)
                    .with_expected("a `let`, an `if` or a `return`"),
            );
            p.member(requires);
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
            p.member(|p| invariants(p, rule));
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
                        true => "nothing can follow a `repeat`: only a `return` or a `fail` ends its rounds",
                        false => "nothing can follow here: the block has already ended",
                    },
                )
                .with_expected("`}`")
                .with_found(found),
            );
        }
        p.statement_returns = false;
        p.statement_repeats = false;
        p.member(statement);
        p.block_broken |= p.member_failed;
        if p.statement_returns && !returned {
            repeated = p.statement_repeats;
        }
        returned |= p.statement_returns;
    }
    returned
}

/// The names of a `let` or a `var` and their values, `a := x` or `a, b :=
/// x, y`: as many expressions as names (SPEC.md §7.17.2).
fn names_and_values(p: &mut Parser<'_>) {
    let mut names = 0;
    loop {
        p.expect_name(NameClass::Lower);
        names += 1;
        // `let name: Type := expression`: a name with its type.
        if p.at(TokenKind::Colon) {
            p.bump();
            type_ref(p);
        }
        if p.failed() || !p.at(TokenKind::Comma) {
            break;
        }
        p.bump();
    }
    p.expect_fill();
    values(p, names);
}

/// The values of `names` names or places.
fn values(p: &mut Parser<'_>, names: usize) {
    if p.failed() {
        return;
    }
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

/// Whether `Type.name` stands here.
fn at_constant(p: &Parser<'_>) -> bool {
    p.peek_kind() == Some(TokenKind::UpperName)
        && p.nth_kind(1) == Some(TokenKind::Dot)
        && p.nth_kind(2) == Some(TokenKind::LowerName)
}

/// `Type.name`, a constant (SPEC.md §7.42.3).
fn constant(p: &mut Parser<'_>) {
    p.start_node(SyntaxKind::ConstantExpr);
    p.bump();
    p.bump();
    p.bump();
    p.finish_node();
}

/// Which token follows the place that starts here, `name`, `self` or
/// `Type.name`, `.name` and `[expression]` one after another, and whether it is more
/// than a name.
fn after_place(p: &Parser<'_>) -> Option<(TokenKind, bool)> {
    let starts = |kind| is_name(kind) || kind == TokenKind::Keyword(Keyword::Own);
    let of_type = at_constant(p);
    if p.failed() || !(of_type || p.peek_kind().is_some_and(starts)) {
        return None;
    }
    let mut n = if of_type { 3 } else { 1 };
    loop {
        match p.nth_kind(n)? {
            TokenKind::Dot if p.nth_kind(n + 1).is_some_and(is_name) => n += 2,
            TokenKind::LeftBracket if p.goes_on(n, TokenKind::LeftBracket) => {
                // To its `]`; a `}` first ends the body: the `]` is missing.
                let mut open = Vec::new();
                loop {
                    let kind = p.nth_kind(n)?;
                    match kind {
                        TokenKind::LeftBracket | TokenKind::LeftBrace => open.push(kind),
                        TokenKind::RightBracket if open.last()? == &TokenKind::LeftBracket => {
                            open.pop();
                        }
                        TokenKind::RightBrace if open.last()? == &TokenKind::LeftBrace => {
                            open.pop();
                        }
                        TokenKind::RightBracket | TokenKind::RightBrace => return None,
                        _ => {}
                    }
                    n += 1;
                    if open.is_empty() {
                        break;
                    }
                }
            }
            // The next line is not about this place.
            TokenKind::LeftParen if !p.goes_on(n, TokenKind::LeftParen) => return None,
            next => return Some((next, n > 1)),
        }
    }
}

/// A place a line changes: `total`, `line.quantity`,
/// `self.lines[line].parcels[parcel].weight` (SPEC.md §7.12.11).
fn place(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    if at_constant(p) {
        // Never one that changes, which the checker says.
        constant(p);
    } else if p.at_keyword(Keyword::Own) {
        p.bump();
        p.wrap(checkpoint, SyntaxKind::NameExpr);
    } else if p.expect_name(NameClass::Lower) {
        p.wrap(checkpoint, SyntaxKind::NameExpr);
    }
    place_steps(p, checkpoint);
}

fn place_steps(p: &mut Parser<'_>, checkpoint: Checkpoint) {
    loop {
        if p.at(TokenKind::Dot) {
            p.bump();
            p.expect_name(NameClass::Lower);
            p.wrap(checkpoint, SyntaxKind::FieldExpr);
        } else if p.goes_on(0, TokenKind::LeftBracket) {
            index(p);
            p.wrap(checkpoint, SyntaxKind::IndexExpr);
        } else {
            return;
        }
    }
}

/// `[identity]` after a list of entities (SPEC.md §7.14.3).
fn index(p: &mut Parser<'_>) {
    p.bump(); // [
    p.nesting += 1;
    value_expr(p);
    if p.expect(TokenKind::RightBracket, "`]`") {
        p.nesting -= 1;
    }
}

/// A statement of any body (SPEC.md §3, §7.17.2). What a kind of
/// declaration may not do is reported by the checker, from what the
/// statement means.
fn statement(p: &mut Parser<'_>) -> SyntaxKind {
    let next = after_place(p);
    // `if`, `for`, `var`, `repeat` and `defer` are words only where the
    // line cannot be a change of a place with that name.
    let changes = matches!(
        next,
        Some((TokenKind::ColonEquals | TokenKind::Colon, _) | (TokenKind::Equals, false))
    );
    if p.at_marker("if") && !changes {
        return if_statement(p);
    }
    if p.at_keyword(Keyword::When) {
        return when_statement(p);
    }
    if p.at_marker("for") && p.nth_token(1).is_some_and(|t| t.text == "each") {
        return for_statement(p);
    }
    // `repeat { ... }` (SPEC.md §7.51); `repeat` is a word only before `{`.
    if p.at_marker("repeat") && p.nth_kind(1) == Some(TokenKind::LeftBrace) {
        return repeat_statement(p);
    }
    // `var name := expression`: a name that can be assigned again.
    if p.at_marker("var")
        && matches!(
            p.nth_kind(1),
            Some(TokenKind::LowerName | TokenKind::Keyword(_))
        )
    {
        p.bump();
        names_and_values(p);
        return SyntaxKind::FunctionVar;
    }
    if p.at_keyword(Keyword::Let) {
        p.bump();
        names_and_values(p);
        return SyntaxKind::FunctionLet;
    }
    // `defer Effect.name(args)`: the call runs after the command ended well
    // (SPEC.md §7.32.3); elsewhere the checker reports it (`E0277`).
    if p.at_marker("defer")
        && matches!(
            p.nth_kind(1),
            Some(TokenKind::UpperName | TokenKind::LowerName | TokenKind::Keyword(Keyword::Own))
        )
    {
        p.bump(); // defer
        if at_call(p) {
            postfix(p);
        } else {
            p.error_unexpected("a call");
        }
        return SyntaxKind::FunctionDefer;
    }
    // `place := expression`; several at once are `a, b := x, y`: as many
    // expressions as places (SPEC.md §7.17.2).
    if matches!(
        next,
        Some((
            TokenKind::ColonEquals | TokenKind::Colon | TokenKind::Comma | TokenKind::Equals,
            _,
        ))
    ) {
        let mut places = 1;
        place(p);
        while !p.failed() && p.at(TokenKind::Comma) {
            p.bump();
            place(p);
            places += 1;
        }
        p.expect_fill();
        values(p, places);
        return SyntaxKind::FunctionAssign;
    }
    // A call as a statement of its own, and nothing after it on the line:
    // what is made of its value has no use.
    if at_call(p) {
        postfix(p);
        return SyntaxKind::FunctionDo;
    }
    // `try` before one is refused for what it means: nobody looks at what
    // it gives (SPEC.md §7.60.4).
    if p.at_keyword(Keyword::Try) {
        negation(p);
        return SyntaxKind::FunctionDo;
    }
    if p.at_keyword(Keyword::Return) {
        p.bump();
        p.statement_returns = true;
        // `return` alone ends the body (SPEC.md §7.26.4).
        let ends = p.peek_kind().is_none_or(|k| k == TokenKind::RightBrace)
            || p.on_new_line()
            || p.at(TokenKind::Comma);
        if p.gives && ends {
            p.error_unexpected(&format!(
                "a value after `return`: {} gives one",
                p.body.text()
            ));
        }
        if !p.gives {
            if !ends {
                p.error_unexpected(&format!(
                    "the end of the line: `return` in {} ends it and has no value",
                    p.body.text()
                ));
            }
            return SyntaxKind::FunctionResult;
        }
        value_expr(p);
        return SyntaxKind::FunctionResult;
    }
    // `fail value` (SPEC.md §7.60.2): nothing follows it in its block.
    if p.at_keyword(Keyword::Fail) {
        p.bump();
        p.statement_returns = true;
        value_expr(p);
        return SyntaxKind::FailStmt;
    }
    if !p.gives {
        p.error_unexpected(
            "a statement: `let`, `var`, `if`, `for each`, `when`, `return`, `fail`, a change `place := \
             value`, or a call",
        );
        return SyntaxKind::Error;
    }
    let found = p.found();
    let message = format!(
        "the result of {} is written `return expression`; name other values with `let`",
        p.body.text()
    );
    let diagnostic = Diagnostic::new(Code::UnexpectedToken, p.file, p.current_span(), message)
        .with_expected("a statement: `let`, `var`, `if`, `for each`, `repeat` or `return`")
        .with_found(found);
    p.push(diagnostic);
    p.statement_returns = true;
    // The rest of the line is not read: it has its report.
    if let Some(scope) = p.scopes.last_mut() {
        scope.failed = true;
    }
    SyntaxKind::Error
}

/// `for each name in from to to { statements }` in a function (SPEC.md
/// §7.17.2).
fn for_statement(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // for
    p.bump(); // each
    p.expect_name(NameClass::Lower);
    p.expect(TokenKind::Keyword(Keyword::In), "`in`");
    if !p.failed() {
        p.start_node(SyntaxKind::ForBound);
        head_expr(p);
        p.finish_node();
    }
    if p.at_marker("to") {
        p.bump();
        p.start_node(SyntaxKind::ForBound);
        head_expr(p);
        p.finish_node();
    } else if p.at(TokenKind::LeftBrace) || p.at_marker("where") {
        // `for each x in list { ... }`: every item of a list (SPEC.md
        // §7.17.2).
    } else if !p.failed() {
        p.error_unexpected("`to` and the last number");
    }
    // `where` is a word only here (SPEC.md §2.4): elsewhere it is a name.
    if p.at_marker("where") {
        p.start_node(SyntaxKind::Where);
        p.bump();
        head_expr(p);
        p.finish_node();
    }
    if p.expect(TokenKind::LeftBrace, "`{`") {
        // What every round keeps true comes first (SPEC.md §7.19.7).
        while p.peek_kind() == Some(TokenKind::Keyword(Keyword::Invariants)) {
            p.member(|p| invariants(p, rule));
            p.block_broken |= p.member_failed;
        }
        block(p);
        p.close_brace();
    }
    p.statement_returns = false;
    SyntaxKind::FunctionFor
}

/// `repeat { statements }` (SPEC.md §7.51): rounds until a `return`; in
/// a function the checker reports it (`E0312`). Nothing runs after it, so
/// it returns.
fn repeat_statement(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // repeat
    p.bump(); // {
    block(p);
    p.close_brace();
    p.statement_returns = true;
    p.statement_repeats = true;
    SyntaxKind::FunctionRepeat
}

/// The expression in front of a block: of an `if`, a `when`, a `for each`.
/// So a `{` after a name in it starts the block.
fn head_expr(p: &mut Parser<'_>) {
    let outer = p.header.replace(p.nesting);
    value_expr(p);
    p.header = outer;
}

/// Whether the `n`th token from here, after the name of a type, goes on
/// with a value that starts with that name.
fn value_goes_on(p: &Parser<'_>, n: usize) -> bool {
    match p.nth_token(n) {
        Some(t) => match t.kind {
            TokenKind::Dot
            | TokenKind::LeftBracket
            | TokenKind::PipeArrow
            | TokenKind::Equals
            | TokenKind::NotEquals
            | TokenKind::LeftAngle
            | TokenKind::LessEquals
            | TokenKind::RightAngle
            | TokenKind::GreaterEquals
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Star
            | TokenKind::Keyword(Keyword::Is) => true,
            TokenKind::LeftBrace => !opens_block(p, n),
            TokenKind::LowerName => {
                t.text == "else"
                    || (t.text == "with" && p.nth_kind(n + 1) == Some(TokenKind::LeftBrace))
            }
            _ => false,
        },
        None => false,
    }
}

/// Whether the `n`th token from here, a `{` after the name of a type,
/// opens the block the expression stands in front of, and not a value of
/// that type: nothing on the line follows its `}`, or the `else` of the
/// `if` does.
fn opens_block(p: &Parser<'_>, n: usize) -> bool {
    if p.header != Some(p.nesting) {
        return false;
    }
    let mut depth = 0usize;
    let mut rest = p.tokens[p.pos..]
        .iter()
        .filter(|t| !Parser::is_trivia(t))
        .skip(n);
    for t in rest.by_ref() {
        match t.kind {
            TokenKind::LeftBrace => depth += 1,
            TokenKind::RightBrace => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            let line = t.span.end.line;
            let Some(next) = rest.next() else {
                return true;
            };
            // `else {` and `else if` belong to the `if`; any other `else`
            // gives an option's other value.
            let mut of_if = || {
                let after = rest.next();
                after.is_none_or(|t| t.kind == TokenKind::LeftBrace || t.text == "if")
            };
            // A line that starts with `|>` goes on with the one before it.
            return next.span.start.line > line && next.kind != TokenKind::PipeArrow
                || matches!(next.kind, TokenKind::RightBrace | TokenKind::Comma)
                || (next.text == "else" && of_if());
        }
    }
    false
}

/// `if condition { statements } else { statements }` in a function; `else
/// if` chains (SPEC.md §7.17.2). The statement returns when it has an
/// `else` and all its blocks return.
fn if_statement(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // if
    p.start_node(SyntaxKind::IfCond);
    head_expr(p);
    p.finish_node();
    let mut returns = false;
    let mut then = false;
    if p.expect(TokenKind::LeftBrace, "`{`") {
        then = block(p);
        p.close_brace();
    }
    if p.at_marker("else") {
        p.start_node(SyntaxKind::ElseClause);
        p.bump();
        if p.at_marker("if") {
            p.start_node(SyntaxKind::IfMember);
            if_statement(p);
            returns = then && p.statement_returns;
            p.finish_node();
        } else if p.expect(TokenKind::LeftBrace, "`{` or `if`") {
            returns = block(p) && then;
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
fn when_statement(p: &mut Parser<'_>) -> SyntaxKind {
    p.bump(); // when
    p.start_node(SyntaxKind::IfCond);
    head_expr(p);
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
            if p.at_keyword(Keyword::Not) {
                p.error_unexpected("a case (a `when` names each in the block that runs for it)");
            }
            // Only patterns stand before the block.
            pattern_set(p, |_| true);
            if p.expect(TokenKind::LeftBrace, "`{`") {
                returns &= block(p);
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

/// `lambda a, b => expression` (SPEC.md §7.39.2). `lambda` is a word only
/// here: before a name or `=>`.
fn at_lambda(p: &Parser<'_>) -> bool {
    p.at_marker("lambda")
        && matches!(
            p.nth_kind(1),
            Some(
                TokenKind::LowerName
                    | TokenKind::FatArrow
                    | TokenKind::Keyword(
                        Keyword::None | Keyword::True | Keyword::False | Keyword::Own
                    )
            )
        )
}

fn lambda(p: &mut Parser<'_>) {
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

/// `expression` of SPEC.md §3: a lambda, or `implies`, right-associative.
fn value_expr(p: &mut Parser<'_>) {
    if at_lambda(p) {
        return lambda(p);
    }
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
        let not = p.pos;
        p.bump();
        p.skip_trivia();
        let start = p.pos;
        value_not(p);
        p.finish_node();
        if let Some(test) = p.test.take_if(|t| t.all == (start, p.pos)) {
            not_before_a_test(p, not, &test);
        }
    } else {
        comparison(p);
    }
}

/// `not (a is B)`: what a value is not is written in one way, `a is not B`
/// (SPEC.md §7.61.1).
fn not_before_a_test(p: &mut Parser<'_>, not: usize, test: &Test) {
    if p.failed() {
        return;
    }
    let text = |from: usize, to: usize| -> String {
        p.tokens[from..to].iter().map(|t| t.text.as_str()).collect()
    };
    let at = p.tokens[not].span;
    let end = p.tokens[test.all.1 - 1].span.end;
    // The `not` goes over to the `is`, or away with the one that is there.
    let (word, after) = match test.not {
        Some(not) => ("is", not + 1),
        None => ("is not", test.is + 1),
    };
    let (from, to) = test.inner;
    let mut wanted = format!("{}{word}{}", text(from, test.is), text(after, to));
    // What follows would be read as one more of the names after the `is`.
    if p.at_keyword(Keyword::Or) && pattern_ahead(p) {
        wanted = format!("({wanted})");
    }
    let mut message = "`not` does not stand before a test with `is`".to_string();
    // On several lines the parentheses may be what holds them together.
    let fix = (at.start.line == end.line).then(|| {
        message += &format!(": write `{wanted}`");
        Fix::replace(
            Span {
                start: at.start,
                end,
            },
            wanted,
        )
    });
    let diagnostic = Diagnostic::new(Code::NotBeforeTest, p.file, at, message)
        .with_expected(format!("`{word}`"))
        .with_found("`not`")
        .with_fix(fix);
    p.push(diagnostic);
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
    let start = p.pos;
    else_expr(p);
    // `status is Draft or Placed`, `name is none` (SPEC.md §7.61): binds as
    // a comparison does.
    if p.at_keyword(Keyword::Is) {
        p.skip_trivia();
        let is = p.pos;
        p.bump();
        let not = p.at_keyword(Keyword::Not).then(|| {
            p.bump();
            p.pos - 1
        });
        if !(p.at_keyword(Keyword::None)
            || p.at_keyword(Keyword::Function)
            || p.at(TokenKind::UpperName))
        {
            p.error_unexpected(
                "a state (`status is Draft`), a case (`hint is TooLow`) or `none` (`name is \
                 none`) after `is`",
            );
            return;
        }
        pattern_set(p, pattern_ahead);
        p.wrap(checkpoint, SyntaxKind::IsExpr);
        let all = (start, p.pos);
        p.test = Some(Test {
            all,
            inner: all,
            is,
            not,
        });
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
    } else if p.at_keyword(Keyword::Try) {
        p.start_node(SyntaxKind::TryExpr);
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
            if p.goes_on(0, TokenKind::LeftParen) {
                p.bump(); // (
                expressions(p, TokenKind::RightParen, "`,` or `)`");
                p.wrap(checkpoint, SyntaxKind::FieldCallExpr);
            } else {
                p.wrap(checkpoint, SyntaxKind::FieldExpr);
            }
        } else if p.goes_on(0, TokenKind::LeftBracket) {
            index(p);
            p.wrap(checkpoint, SyntaxKind::IndexExpr);
        } else if p.goes_on(0, TokenKind::LeftParen) {
            // `pick(true)(3)`: a call of the function the expression gives
            // (SPEC.md §7.50.3).
            p.bump(); // (
            expressions(p, TokenKind::RightParen, "`,` or `)`");
            p.wrap(checkpoint, SyntaxKind::ApplyExpr);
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
            if p.at(TokenKind::LowerName) && p.goes_on(1, TokenKind::LeftParen) {
                p.start_node(SyntaxKind::CallExpr);
                p.bump();
                p.bump();
                expressions(p, TokenKind::RightParen, "`,` or `)`");
                p.finish_node();
            } else if p.at(TokenKind::LeftParen)
                || (p.at(TokenKind::LowerName) || p.at_keyword(Keyword::Own))
                    && p.nth_kind(1) == Some(TokenKind::Dot)
                || at_constant(p)
            {
                piped_value(p);
            } else {
                p.error_unexpected("a call `name(...)` (`|>` gives its left side to a function)");
            }
            p.wrap(checkpoint, SyntaxKind::PipeExpr);
        } else {
            return;
        }
    }
}

/// `rule.score(args)`, `Int.small(args)` or `(steps |> at(1))(args)` after `|>`: the call of
/// what is before the arguments, with the value as its first (SPEC.md
/// §7.50.3).
fn piped_value(p: &mut Parser<'_>) {
    let checkpoint = p.checkpoint();
    match at_constant(p) {
        true => constant(p),
        false => primary(p),
    }
    if !p.failed() && p.goes_on(0, TokenKind::LeftParen) {
        p.bump(); // (
        expressions(p, TokenKind::RightParen, "`,` or `)`");
        p.wrap(checkpoint, SyntaxKind::ApplyExpr);
        return;
    }
    while !p.failed() && p.at(TokenKind::Dot) {
        p.bump();
        p.expect_name(NameClass::Lower);
        if p.goes_on(0, TokenKind::LeftParen) {
            p.bump(); // (
            expressions(p, TokenKind::RightParen, "`,` or `)`");
            p.wrap(checkpoint, SyntaxKind::FieldCallExpr);
            return;
        }
        p.wrap(checkpoint, SyntaxKind::FieldExpr);
    }
    p.error_unexpected("`(`: `|>` gives its left side to a function");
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
    // A lambda goes as far as its expression can, so inside a larger one it
    // has its own `( )` (SPEC.md §3, "Read with the grammar").
    if at_lambda(p) {
        return p.error_unexpected(
            "a value: a lambda inside a larger expression stands in `( )`, `(lambda n => ...)`",
        );
    }
    match p.peek_kind() {
        Some(
            TokenKind::Integer
            | TokenKind::Decimal
            | TokenKind::String
            | TokenKind::Keyword(Keyword::True | Keyword::False | Keyword::None),
        ) => {
            p.start_node(SyntaxKind::ValueLiteral);
            p.bump();
            p.finish_node();
        }
        // `"Took {total + 1}."` (SPEC.md §7.30.1): every `{` closes.
        Some(TokenKind::TextStart) => {
            p.start_node(SyntaxKind::TextExpr);
            p.texts.push(p.nesting);
            p.nesting += 1;
            loop {
                p.bump();
                value_expr(p);
                if !p.at(TokenKind::TextMiddle) {
                    break;
                }
            }
            if p.expect(TokenKind::TextEnd, "`}` and the rest of the text") {
                p.nesting -= 1;
                p.texts.pop();
            }
            p.finish_node();
        }
        Some(TokenKind::LowerName) if p.goes_on(1, TokenKind::LeftParen) => {
            p.start_node(SyntaxKind::CallExpr);
            p.bump();
            p.bump();
            expressions(p, TokenKind::RightParen, "`,` or `)`");
            p.finish_node();
        }
        // A name; `value` names the value itself in the rules of a
        // refinement (SPEC.md §7.23.2), and `self` what an action or a
        // deletion is of (§7.12.11).
        Some(TokenKind::LowerName | TokenKind::Keyword(Keyword::Own)) => {
            p.start_node(SyntaxKind::NameExpr);
            p.bump();
            p.finish_node();
        }
        // `Type.name`, a constant (SPEC.md §7.42.3).
        Some(TokenKind::UpperName) if at_constant(p) && !p.goes_on(3, TokenKind::LeftParen) => {
            constant(p)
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
                || opens_block(p, 1)
                || !(p.nth_kind(2) == Some(TokenKind::RightBrace)
                    || (p.nth_kind(2) == Some(TokenKind::LowerName)
                        && matches!(
                            p.nth_kind(3),
                            Some(TokenKind::ColonEquals | TokenKind::Colon)
                        ))) =>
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
            let open = p.pos;
            p.bump();
            p.nesting += 1;
            p.skip_trivia();
            let inside = p.pos;
            value_expr(p);
            let to = p.pos;
            if p.expect(TokenKind::RightParen, "`)`") {
                let end = p.pos;
                if let Some(test) = p.test.as_mut().filter(|t| t.all == (inside, to)) {
                    test.all = (open, end);
                }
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
    type_args_end(p, 1).is_some_and(|end| {
        p.nth_kind(end + 1) == Some(TokenKind::LeftBrace) && !opens_block(p, end + 1)
    })
}

/// Where the type arguments that start at the `n`th token from here end, if
/// that is what they are.
fn type_args_end(p: &Parser<'_>, n: usize) -> Option<usize> {
    if p.nth_kind(n) != Some(TokenKind::LeftAngle) {
        return None;
    }
    types_end(p, n + 1, TokenKind::RightAngle)
}

/// Where `close` is after the types from token `n`, with `,` between them.
fn types_end(p: &Parser<'_>, mut n: usize, close: TokenKind) -> Option<usize> {
    while p.nth_kind(n) != Some(close) {
        n = type_end(p, n)?;
        match p.nth_kind(n) {
            Some(TokenKind::Comma) => n += 1,
            kind if kind == Some(close) => {}
            _ => return None,
        }
    }
    Some(n)
}

/// The token after the type that starts at token `n`.
fn type_end(p: &Parser<'_>, n: usize) -> Option<usize> {
    match (p.nth_kind(n), p.nth_kind(n + 1)) {
        (Some(TokenKind::UpperName), Some(TokenKind::LeftAngle)) => {
            type_args_end(p, n + 1).map(|end| end + 1)
        }
        (Some(TokenKind::UpperName), _) => Some(n + 1),
        (Some(TokenKind::Keyword(Keyword::Function)), Some(TokenKind::LeftParen)) => {
            let end = types_end(p, n + 2, TokenKind::RightParen)?;
            match p.nth_kind(end + 1) {
                Some(TokenKind::Colon) => type_end(p, end + 2),
                _ => None,
            }
        }
        _ => None,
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
                matches!(k, BinaryExpr | IsExpr | NameExpr | UnaryExpr | ValueLiteral)
            })
            .collect();
        use SyntaxKind::*;
        assert_eq!(
            kinds,
            [
                BinaryExpr,
                BinaryExpr,
                BinaryExpr,
                IsExpr,
                NameExpr,
                IsExpr,
                NameExpr,
                UnaryExpr,
                IsExpr,
                NameExpr,
                BinaryExpr,
                ValueLiteral,
                ValueLiteral
            ]
        );
    }

    /// `not` before one test with `is` is written `is not` (SPEC.md §7.61.1).
    #[test]
    fn not_before_a_test_with_is() {
        let fixed = |e: &str| {
            let text = format!("function f(a: Int): Bool {{\n    return {e}\n}}");
            let (_, diagnostics) = parse_text(&text);
            let fixes = diagnostics.iter().map(|d| {
                assert_eq!(d.code, "E0104", "{e}: {}", d.message);
                d.fix.as_ref().map(|f| f.edits[0].text.clone())
            });
            fixes.collect::<Vec<_>>()
        };
        let to = |text: &str| vec![Some(text.to_string())];
        assert_eq!(fixed("not (a is none)"), to("a is not none"));
        assert_eq!(fixed("not a is none"), to("a is not none"));
        assert_eq!(fixed("not ((a is B or C)) and b"), to("a is not B or C"));
        assert_eq!(fixed("not (a is not none)"), to("a is none"));
        assert_eq!(fixed("not ((a + 1) is B)"), to("(a + 1) is not B"));
        assert_eq!(
            fixed("a |> any(lambda b => not (b is C))"),
            to("b is not C")
        );
        assert_eq!(fixed("not not (a is B)"), to("a is not B"));
        assert_eq!(
            fixed("not (a |> any(lambda b => b is C) is D)"),
            to("a |> any(lambda b => b is C) is not D")
        );
        // What follows is not to become one of the names of the test.
        assert_eq!(fixed("not (a is B) or C.d"), to("(a is not B)"));
        assert_eq!(fixed("not (a is not B) or C.d"), to("(a is B)"));
        assert_eq!(fixed("not ((a is none)) or C"), to("(a is not none)"));
        assert_eq!(fixed("(not (a is B)) or C.d"), to("a is not B"));
        assert_eq!(fixed("not (a is B) or C.d > 1"), to("a is not B"));
        assert_eq!(fixed("not (a is B) or c"), to("a is not B"));
        assert_eq!(fixed("not (a is B) and C.d"), to("a is not B"));
        // Over several lines the parentheses may be needed.
        assert_eq!(fixed("not (a\n        is none)"), [None]);
        for e in [
            "not (a is B and b is C)",
            "not (a is B) = b",
            "not (a |> any(lambda b => b is C))",
            "not (a implies b is C)",
            "not f(a is B)",
            "not [a is B]",
            "not (a = b)",
            "(a is B) and not b",
        ] {
            assert_eq!(fixed(e), [], "{e}");
        }
    }

    /// The text with the fix of `E0104` means the opposite of the test that
    /// the `not` stood before, and the rest stays what it was.
    #[test]
    fn the_fix_of_not_before_a_test_keeps_the_meaning() {
        use crate::ast::{Statement, ValueExpr, ValueExprKind, lower};
        let read = |text: &str| -> (ValueExpr, Vec<Diagnostic>) {
            let (root, diagnostics) = parse_text(text);
            let function = lower(&root, text).function.expect("a function");
            let Statement::Return(value) = &function.body[0] else {
                panic!("a return");
            };
            (value.clone(), diagnostics)
        };
        // Whether it is a test, not of a group, with `is`, and of how many.
        fn shape(e: &ValueExpr) -> String {
            match &e.ungrouped().kind {
                ValueExprKind::Is { not, cases, .. } => format!("{not} {}", cases.len()),
                ValueExprKind::Binary {
                    op, left, right, ..
                } => {
                    format!("({} {op:?} {})", shape(left), shape(right))
                }
                _ => "other".to_string(),
            }
        }
        for test in ["a is B", "a is not B", "a is B or C", "(a is not none)"] {
            for after in [
                "",
                " or C.d",
                " or C",
                " or c",
                " or C.d > 1",
                " and C.d",
                " implies C.d",
            ] {
                let text =
                    format!("function f(a: Int): Bool {{\n    return not ({test}){after}\n}}");
                let (old, diagnostics) = read(&text);
                let edit = &diagnostics[0].fix.as_ref().expect("a fix").edits[0];
                let line = text.lines().nth(1).expect("a line");
                let (from, to) = (edit.span.start.column, edit.span.end.column);
                let new = format!(
                    "function f(a: Int): Bool {{\n{}{}{}\n}}",
                    &line[..from as usize - 1],
                    edit.text,
                    &line[to as usize - 1..]
                );
                let (new, diagnostics) = read(&new);
                assert!(diagnostics.is_empty(), "{text}");
                assert_eq!(shape(&old), shape(&new), "{text}");
            }
        }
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
        assert_eq!(codes(&body("a |> Console")), [("E0100", 2, 17)]);
        // A constant that is a function; that `Console.write` is none, the
        // checker says (`E0295`).
        assert_eq!(codes(&body("a |> Int.small()")), []);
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
        assert_eq!(codes(&body("a is not none or a is none")), []);
        assert_eq!(codes(&body("a is not B or C or b is not D and c")), []);
        assert_eq!(codes(&body("a is not")), [("E0100", 2, 20)]);
        assert_eq!(codes(&body("a is not not none")), [("E0100", 2, 21)]);
        assert_eq!(codes(&body("a is not none = true")), [("E0100", 2, 26)]);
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
        // Nor does it start a line.
        assert_eq!(
            codes("value T {\n    a: Int\n    , b: Int\n}"),
            [("E0100", 3, 5)]
        );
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
        let text = "action Order.confirm(by: User, n: List<Int>,) {\n    requires {\n        isA: s is A\n    }\n\n    s := C { f := by }\n    t := Y\n    n := m\n    lines.append(line)\n}\n";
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
            RecordExpr,
            FieldValue,
            FunctionAssign,
            FunctionDo,
        ] {
            assert!(kinds.contains(&kind), "{kind:?}");
        }
        assert_eq!(
            codes(
                "constructor O.p(c: C) {\n    return O {\n        c := c\n        s := A { x := y }\n        t := B\n    }\n}"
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
            codes("action O.d(k: K) {\n    let q := lines[k].parcels[f(k)].weight\n    return\n}"),
            []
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
        assert_eq!(codes("deletion O.d() { s := B }"), []);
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
            codes("constructor O.p() {\n    repeat {\n        return O {}\n    }\n}"),
            []
        );
        // Nothing follows a return, and a branch has no `requires`.
        assert_eq!(
            codes("constructor O.p() {\n    return O {}\n    let x := 1\n}"),
            [("E0100", 3, 5)]
        );
        assert_eq!(
            codes(
                "constructor O.p() {\n    if x {\n        requires {\n            r: x\n        }\n    }\n    return O {}\n}"
            ),
            [("E0100", 3, 9)]
        );
        assert_eq!(codes("action O.d() {\n    s :=\n}"), [("E0100", 2, 9)]);
        // A state is set as any place is: `s: A to B` and, in what a
        // constructor makes, `s: A` are no form (SPEC.md §7.12.3).
        assert_eq!(
            codes("action O.d() {\n    s: A to B\n    t := u\n}"),
            [("E0100", 2, 6)]
        );
        assert_eq!(
            codes("constructor O.p() {\n    return O {\n        s: A\n        t := B\n    }\n}"),
            [("E0100", 3, 10)]
        );
    }

    #[test]
    fn action_header_error_drops_action() {
        let (root, _) = parse_text("action O.D() { s := B }");
        let decl = root.children().next().unwrap();
        assert_eq!(decl.kind(), SyntaxKind::ActionDecl);
        assert!(decl.children().any(|n| n.kind() == SyntaxKind::Error));
        assert!(
            decl.children()
                .any(|n| n.kind() == SyntaxKind::FunctionAssign)
        );
    }

    #[test]
    fn eof_inside_declaration() {
        assert_eq!(codes("value T {\n    a: Int\n"), [("E0100", 3, 1)]);
    }
}
