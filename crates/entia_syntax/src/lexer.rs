//! Lossless lexer for SPEC.md §2. Every byte of the input belongs to exactly
//! one token (trivia included), so a later rowan tree can be built on top.
//! Errors never stop lexing: the offending text becomes an `Error` token and a
//! diagnostic, and lexing continues (SPEC.md §2.7).

use entia_diagnostics::{Code, Diagnostic, Position, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Keyword {
    // Aggregates track (SPEC.md §2.4). `value` is not reserved: it is a
    // word with its meaning only where a declaration or an import entry
    // starts (SPEC.md §2.4).
    Aggregate,
    Entity,
    Action,
    State,
    Invariants,
    When,
    Is,
    Not,
    And,
    Or,
    Implies,
    True,
    False,
    None,
    // Reserved for later kinds and clauses.
    Function,
    Query,
    Command,
    Job,
    Event,
    Screen,
    Component,
    Permission,
    In,
    Rule,
    Scope,
    Requires,
    Ensures,
    Match,
    Let,
    Return,
    /// `fail value` ends a command (SPEC.md §7.60.2).
    Fail,
    /// `try` in front of a call keeps its failure (SPEC.md §7.60.4).
    Try,
    /// `self`: what an action or a deletion is of (SPEC.md §7.12.11).
    Own,
    Using,
    May,
    Import,
}

impl Keyword {
    pub fn from_word(word: &str) -> Option<Keyword> {
        use Keyword::*;
        Some(match word {
            "aggregate" => Aggregate,
            "entity" => Entity,
            "action" => Action,
            "state" => State,
            "invariants" => Invariants,
            "when" => When,
            "is" => Is,
            "not" => Not,
            "and" => And,
            "or" => Or,
            "implies" => Implies,
            "true" => True,
            "false" => False,
            "none" => Keyword::None,
            "function" => Function,
            "query" => Query,
            "command" => Command,
            "job" => Job,
            "event" => Event,
            "screen" => Screen,
            "component" => Component,
            "permission" => Permission,
            "in" => In,
            "rule" => Rule,
            "scope" => Scope,
            "requires" => Requires,
            "ensures" => Ensures,
            "match" => Match,
            "let" => Let,
            "return" => Return,
            "fail" => Fail,
            "try" => Try,
            "self" => Own,
            "using" => Using,
            "may" => May,
            "import" => Import,
            _ => return Option::None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    Whitespace,
    Comment,
    DocComment,
    UpperName,
    LowerName,
    Keyword(Keyword),
    Integer,
    Decimal,
    String,
    /// `"Took {`, `} of {` and `}."`: the pieces of a text around the
    /// expressions in it (SPEC.md §7.30.1).
    TextStart,
    TextMiddle,
    TextEnd,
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
    /// `:=`, which sets a value (SPEC.md §2.6).
    ColonEquals,
    Dot,
    Pipe,
    /// `|>`, which chains a call (SPEC.md §7.38).
    PipeArrow,
    /// `=>`, between the names of a lambda and its expression (SPEC.md
    /// §7.39).
    FatArrow,
    Arrow,
    EqualEqual,
    Equals,
    /// `/=`, not equal (SPEC.md §7.17.3).
    NotEquals,
    LessEquals,
    GreaterEquals,
    Plus,
    Minus,
    Star,
    /// Text that could not be lexed; a diagnostic was reported for it.
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub text: String,
    pub span: Span,
}

/// Lexes raw file bytes. Invalid UTF-8 is reported as `E0004` at the first
/// invalid byte; the valid prefix is still lexed.
pub fn lex_bytes(file: &str, bytes: &[u8]) -> (Vec<Token>, Vec<Diagnostic>) {
    match std::str::from_utf8(bytes) {
        Ok(text) => lex(file, text),
        Err(error) => {
            let prefix = std::str::from_utf8(&bytes[..error.valid_up_to()]).expect("valid prefix");
            let (tokens, mut diagnostics) = lex(file, prefix);
            let end = end_position(prefix);
            diagnostics.push(Diagnostic::new(
                Code::InvalidEncoding,
                file,
                Span { start: end, end },
                "source file is not valid UTF-8",
            ));
            (tokens, diagnostics)
        }
    }
}

fn end_position(text: &str) -> Position {
    let mut p = Position { line: 1, column: 1 };
    for c in text.chars() {
        if c == '\n' {
            p.line += 1;
            p.column = 1;
        } else {
            p.column += 1;
        }
    }
    p
}

pub fn lex(file: &str, text: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lexer = Lexer {
        file,
        chars: text.chars().collect(),
        index: 0,
        position: Position { line: 1, column: 1 },
        tokens: Vec::new(),
        diagnostics: Vec::new(),
        open: Vec::new(),
    };
    lexer.run();
    (lexer.tokens, lexer.diagnostics)
}

struct Lexer<'a> {
    file: &'a str,
    chars: Vec<char>,
    index: usize,
    position: Position,
    tokens: Vec<Token>,
    diagnostics: Vec<Diagnostic>,
    /// The texts with an open `{` around this place, the innermost last:
    /// how many `{` are open since.
    open: Vec<usize>,
}

impl Lexer<'_> {
    fn peek(&self, offset: usize) -> Option<char> {
        self.chars.get(self.index + offset).copied()
    }

    fn bump(&mut self) -> char {
        let c = self.chars[self.index];
        self.index += 1;
        if c == '\n' {
            self.position.line += 1;
            self.position.column = 1;
        } else {
            self.position.column += 1;
        }
        c
    }

    fn report(&mut self, code: Code, start: Position, message: impl Into<String>) {
        let span = Span {
            start,
            end: self.position,
        };
        self.diagnostics
            .push(Diagnostic::new(code, self.file, span, message));
    }

    fn run(&mut self) {
        while let Some(c) = self.peek(0) {
            let start_index = self.index;
            let start = self.position;
            let kind = self.token(c, start);
            let text: String = self.chars[start_index..self.index].iter().collect();
            self.tokens.push(Token {
                kind,
                text,
                span: Span {
                    start,
                    end: self.position,
                },
            });
        }
    }

    fn token(&mut self, c: char, start: Position) -> TokenKind {
        match c {
            ' ' | '\t' | '\r' | '\n' => {
                while matches!(self.peek(0), Some(' ' | '\t' | '\r' | '\n')) {
                    self.bump();
                }
                TokenKind::Whitespace
            }
            '/' if self.peek(1) == Some('/') => {
                let doc = self.peek(2) == Some('/');
                while self.peek(0).is_some_and(|c| c != '\n') {
                    self.bump();
                }
                if doc {
                    TokenKind::DocComment
                } else {
                    TokenKind::Comment
                }
            }
            'A'..='Z' => {
                self.word_chars();
                TokenKind::UpperName
            }
            'a'..='z' => self.lower_word(),
            '0'..='9' => self.number(start),
            '"' => {
                self.bump();
                self.text(start, false)
            }
            // The text goes on after the expression in it.
            '}' if self.open.last() == Some(&0) => {
                self.open.pop();
                self.bump();
                self.text(start, true)
            }
            '-' if self.peek(1) == Some('>') => {
                self.bump();
                self.bump();
                TokenKind::Arrow
            }
            '|' if self.peek(1) == Some('>') => {
                self.bump();
                self.bump();
                TokenKind::PipeArrow
            }
            ':' if self.peek(1) == Some('=') => {
                self.bump();
                self.bump();
                TokenKind::ColonEquals
            }
            '=' if self.peek(1) == Some('>') => {
                self.bump();
                self.bump();
                TokenKind::FatArrow
            }
            '=' if self.peek(1) == Some('=') => {
                self.bump();
                self.bump();
                TokenKind::EqualEqual
            }
            '/' if self.peek(1) == Some('=') => {
                self.bump();
                self.bump();
                TokenKind::NotEquals
            }
            '<' if self.peek(1) == Some('=') => {
                self.bump();
                self.bump();
                TokenKind::LessEquals
            }
            '>' if self.peek(1) == Some('=') => {
                self.bump();
                self.bump();
                TokenKind::GreaterEquals
            }
            // `-` is the minus of expressions (SPEC.md §7.17.3), but not
            // between a name character and a letter: names are never
            // hyphenated (SPEC.md §2.3).
            '-' if !(self.index > 0
                && self.chars[self.index - 1].is_ascii_alphanumeric()
                && self.peek(1).is_some_and(|c| c.is_ascii_alphabetic())) =>
            {
                self.bump();
                TokenKind::Minus
            }
            _ => {
                self.bump();
                if let Some(open) = self.open.last_mut() {
                    match c {
                        '{' => *open += 1,
                        '}' => *open -= 1,
                        _ => {}
                    }
                }
                match c {
                    '{' => TokenKind::LeftBrace,
                    '}' => TokenKind::RightBrace,
                    '(' => TokenKind::LeftParen,
                    ')' => TokenKind::RightParen,
                    '[' => TokenKind::LeftBracket,
                    ']' => TokenKind::RightBracket,
                    '<' => TokenKind::LeftAngle,
                    '>' => TokenKind::RightAngle,
                    ',' => TokenKind::Comma,
                    ':' => TokenKind::Colon,
                    '.' => TokenKind::Dot,
                    '|' => TokenKind::Pipe,
                    '=' => TokenKind::Equals,
                    '+' => TokenKind::Plus,
                    '*' => TokenKind::Star,
                    _ => {
                        let message = if c == '-' {
                            "`-` is not allowed in names; join words in camelCase \
                             (`noShippingCancelled`), and write a subtraction with spaces \
                             (`a - b`)"
                                .to_string()
                        } else if c == '_' {
                            "underscores are not allowed in names; use camelCase".to_string()
                        } else {
                            format!("unexpected character `{}`", c.escape_debug())
                        };
                        self.report(Code::UnexpectedCharacter, start, message);
                        TokenKind::Error
                    }
                }
            }
        }
    }

    fn word_chars(&mut self) {
        while self.peek(0).is_some_and(|c| c.is_ascii_alphanumeric()) {
            self.bump();
        }
    }

    /// lowerName or keyword (SPEC.md §2.3).
    fn lower_word(&mut self) -> TokenKind {
        let start_index = self.index;
        self.word_chars();
        let word: String = self.chars[start_index..self.index].iter().collect();
        match Keyword::from_word(&word) {
            Some(keyword) => TokenKind::Keyword(keyword),
            None => TokenKind::LowerName,
        }
    }

    /// Digits with `_` separators only between digits; optional `.digits`.
    fn digits(&mut self) -> bool {
        let mut ok = true;
        while let Some(c) = self.peek(0) {
            if c.is_ascii_digit() {
                self.bump();
            } else if c == '_' {
                let between = self.peek(1).is_some_and(|n| n.is_ascii_digit());
                ok &= between;
                self.bump();
            } else {
                break;
            }
        }
        ok
    }

    fn number(&mut self, start: Position) -> TokenKind {
        let start_index = self.index;
        let leading_zero = self.peek(0) == Some('0')
            && self.peek(1).is_some_and(|c| c.is_ascii_digit() || c == '_');
        let mut ok = self.digits() && !leading_zero;
        let mut kind = TokenKind::Integer;
        if self.peek(0) == Some('.') {
            self.bump();
            kind = TokenKind::Decimal;
            if self.peek(0).is_some_and(|c| c.is_ascii_digit()) {
                ok &= self.digits();
            } else {
                ok = false;
            }
        }
        // A letter glued to a number (`12abc`) is part of the malformed number.
        if self.peek(0).is_some_and(|c| c.is_ascii_alphabetic()) {
            self.word_chars();
            ok = false;
        }
        if ok {
            kind
        } else {
            let text: String = self.chars[start_index..self.index].iter().collect();
            self.report(
                Code::MalformedNumber,
                start,
                format!("malformed number `{text}`"),
            );
            TokenKind::Error
        }
    }

    fn text(&mut self, start: Position, inside: bool) -> TokenKind {
        let mut ok = true;
        loop {
            match self.peek(0) {
                None | Some('\n') => {
                    self.report(
                        Code::UnterminatedString,
                        start,
                        "string is not closed before end of line",
                    );
                    return TokenKind::Error;
                }
                Some('"') => {
                    self.bump();
                    break;
                }
                Some('\\') => {
                    let escape_start = self.position;
                    self.bump();
                    if !self.escape() {
                        ok = false;
                        let span = Span {
                            start: escape_start,
                            end: self.position,
                        };
                        self.diagnostics.push(Diagnostic::new(
                            Code::InvalidEscape,
                            self.file,
                            span,
                            "invalid escape; allowed: \\\\ \\\" \\{ \\n \\t \\u{XXXX}",
                        ));
                    }
                }
                Some('{') => {
                    let brace = self.position;
                    let closes = self.closes(self.index + 1);
                    self.bump();
                    if closes {
                        self.open.push(0);
                        return match (ok, inside) {
                            (false, _) => TokenKind::Error,
                            (true, false) => TokenKind::TextStart,
                            (true, true) => TokenKind::TextMiddle,
                        };
                    }
                    ok = false;
                    self.report(
                        Code::InvalidTextValue,
                        brace,
                        "a `{` in a text starts an expression, which ends with a `}` on the same \
                         line: `{total + 1}`; write `\\{` for the character",
                    );
                }
                Some(_) => {
                    self.bump();
                }
            }
        }
        match (ok, inside) {
            (false, _) => TokenKind::Error,
            (true, false) => TokenKind::String,
            (true, true) => TokenKind::TextEnd,
        }
    }

    /// Whether what starts at `at`, after a `{` in a text, is an expression
    /// with a `}` after it on this line (SPEC.md §7.30.1).
    fn closes(&self, at: usize) -> bool {
        // The braces open since, and whether each is in a text.
        let mut around: Vec<bool> = vec![false];
        let mut quoted = false;
        let mut empty = true;
        let mut i = at;
        while let Some(&c) = self.chars.get(i) {
            match c {
                '\n' => return false,
                '\\' if quoted => i += 1,
                '\\' => return false,
                '"' => quoted = !quoted,
                '{' => {
                    around.push(quoted);
                    quoted = false;
                }
                '}' if !quoted => {
                    quoted = around.pop().expect("the first `{`");
                    if around.is_empty() {
                        return !empty;
                    }
                }
                '/' if !quoted && self.chars.get(i + 1) == Some(&'/') => return false,
                _ => {}
            }
            empty &= c.is_whitespace();
            i += 1;
        }
        false
    }

    /// Consumes an escape after the backslash. Returns whether it is valid.
    fn escape(&mut self) -> bool {
        match self.peek(0) {
            Some('\\' | '"' | '{' | 'n' | 't') => {
                self.bump();
                true
            }
            Some('u') => {
                self.bump();
                if self.peek(0) != Some('{') {
                    return false;
                }
                self.bump();
                let mut hex = String::new();
                while let Some(c) = self.peek(0) {
                    if c == '}' || c == '"' || c == '\n' {
                        break;
                    }
                    hex.push(self.bump());
                }
                if self.peek(0) != Some('}') {
                    return false;
                }
                self.bump();
                (1..=6).contains(&hex.len())
                    && u32::from_str_radix(&hex, 16)
                        .ok()
                        .and_then(char::from_u32)
                        .is_some()
            }
            Some('\n') | None => false,
            Some(_) => {
                self.bump();
                false
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(text: &str) -> Vec<TokenKind> {
        let (tokens, diagnostics) = lex("t.entia", text);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        tokens
            .into_iter()
            .map(|t| t.kind)
            .filter(|k| *k != TokenKind::Whitespace)
            .collect()
    }

    fn codes(text: &str) -> Vec<&'static str> {
        lex("t.entia", text).1.into_iter().map(|d| d.code).collect()
    }

    #[test]
    fn lossless() {
        let text = "aggregate Order {\n  // c\n  number: String,\n}\n";
        let (tokens, _) = lex("t.entia", text);
        let joined: String = tokens.iter().map(|t| t.text.as_str()).collect();
        assert_eq!(joined, text);
    }

    #[test]
    fn names_and_keywords() {
        use TokenKind::*;
        assert_eq!(
            kinds("aggregate Order noShippingCancelled placedAt is"),
            [
                Keyword(self::Keyword::Aggregate),
                UpperName,
                LowerName,
                LowerName,
                Keyword(self::Keyword::Is)
            ]
        );
    }

    #[test]
    fn not_equal_is_slash_equals() {
        assert_eq!(
            kinds("a /= b"),
            [
                TokenKind::LowerName,
                TokenKind::NotEquals,
                TokenKind::LowerName
            ]
        );
        // `<>` is not a token: it is `<` then `>`.
        assert_eq!(kinds("<>"), [TokenKind::LeftAngle, TokenKind::RightAngle]);
    }

    #[test]
    fn hyphen_is_not_part_of_a_name() {
        assert_eq!(codes("a - b"), [] as [&str; 0]);
        assert_eq!(codes("a-b"), ["E0001"]);
        assert_eq!(
            kinds("a - b -1 a-1 /= <= >= + * < >"),
            [
                TokenKind::LowerName,
                TokenKind::Minus,
                TokenKind::LowerName,
                TokenKind::Minus,
                TokenKind::Integer,
                TokenKind::LowerName,
                TokenKind::Minus,
                TokenKind::Integer,
                TokenKind::NotEquals,
                TokenKind::LessEquals,
                TokenKind::GreaterEquals,
                TokenKind::Plus,
                TokenKind::Star,
                TokenKind::LeftAngle,
                TokenKind::RightAngle,
            ]
        );
        assert_eq!(codes("always-true"), ["E0001"]);
        let (tokens, _) = lex("t.entia", "always-true");
        assert_eq!(tokens[0].kind, TokenKind::LowerName);
        assert_eq!(tokens[0].text, "always");
    }

    #[test]
    fn arrow_and_punctuation() {
        use TokenKind::*;
        assert_eq!(
            kinds("a: A | B -> C, List<Int>{}().== b := c=:"),
            [
                LowerName,
                Colon,
                UpperName,
                Pipe,
                UpperName,
                Arrow,
                UpperName,
                Comma,
                UpperName,
                LeftAngle,
                UpperName,
                RightAngle,
                LeftBrace,
                RightBrace,
                LeftParen,
                RightParen,
                Dot,
                EqualEqual,
                LowerName,
                ColonEquals,
                LowerName,
                Equals,
                Colon
            ]
        );
    }

    #[test]
    fn numbers() {
        use TokenKind::*;
        assert_eq!(kinds("0 1_000 12.50"), [Integer, Integer, Decimal]);
        assert_eq!(codes("007"), ["E0003"]);
        assert_eq!(codes("12."), ["E0003"]);
        assert_eq!(codes("1__0"), ["E0003"]);
        assert_eq!(codes("10_"), ["E0003"]);
        assert_eq!(codes("12abc"), ["E0003"]);
    }

    #[test]
    fn strings() {
        assert_eq!(kinds(r#""a\"b\n\t\\ \u{1F600}""#), [TokenKind::String]);
        assert_eq!(codes("\"abc"), ["E0002"]);
        assert_eq!(codes("\"abc\nx"), ["E0002"]);
        assert_eq!(codes(r#""\q""#), ["E0005"]);
        assert_eq!(codes(r#""\u{D800}""#), ["E0005"]);
    }

    #[test]
    fn expressions_in_texts() {
        assert_eq!(
            kinds(r#""It took {attempt} of {max2}, \{x} }""#),
            [
                TokenKind::TextStart,
                TokenKind::LowerName,
                TokenKind::TextMiddle,
                TokenKind::LowerName,
                TokenKind::TextEnd
            ]
        );
        assert_eq!(
            kinds(r#""{f("}{a}", B { })}""#),
            [
                TokenKind::TextStart,
                TokenKind::LowerName,
                TokenKind::LeftParen,
                TokenKind::TextStart,
                TokenKind::LowerName,
                TokenKind::TextEnd,
                TokenKind::Comma,
                TokenKind::UpperName,
                TokenKind::LeftBrace,
                TokenKind::RightBrace,
                TokenKind::RightParen,
                TokenKind::TextEnd
            ]
        );
        assert_eq!(codes(r#""a { b""#), ["E0006"]);
        assert_eq!(codes(r#""{}""#), ["E0006"]);
        assert_eq!(codes(r#""{ }""#), ["E0006"]);
        assert_eq!(codes(r#""{open""#), ["E0006"]);
        assert_eq!(codes(r#""{a // b}""#), ["E0006"]);
        assert_eq!(codes(r#""{\"a\": 1}""#), ["E0006"]);
    }

    #[test]
    fn errors_recover_and_continue() {
        let (tokens, diagnostics) = lex("t.entia", "a_b @ c");
        assert_eq!(diagnostics.len(), 2);
        assert_eq!(diagnostics[0].span.start, Position { line: 1, column: 2 });
        assert_eq!(diagnostics[1].span.start, Position { line: 1, column: 5 });
        assert_eq!(tokens.last().unwrap().kind, TokenKind::LowerName);
    }

    #[test]
    fn columns_count_scalar_values() {
        let (_, diagnostics) = lex("t.entia", "\"å\" @");
        assert_eq!(diagnostics[0].span.start, Position { line: 1, column: 5 });
    }

    #[test]
    fn invalid_utf8() {
        let (_, diagnostics) = lex_bytes("t.entia", b"value A {}\n\xff");
        assert_eq!(diagnostics[0].code, "E0004");
        assert_eq!(diagnostics[0].span.start, Position { line: 2, column: 1 });
    }
}
