//! Lossless lexer for SPEC.md §2. Every byte of the input belongs to exactly
//! one token (trivia included), so a later rowan tree can be built on top.
//! Errors never stop lexing: the offending text becomes an `Error` token and a
//! diagnostic, and lexing continues (SPEC.md §2.7).

use entia_diagnostics::{Code, Diagnostic, Position, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Keyword {
    // Entities track (SPEC.md §2.4).
    Value,
    Entity,
    State,
    Transitions,
    Invariant,
    When,
    Is,
    Not,
    And,
    Or,
    Implies,
    Unique,
    True,
    False,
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
    Audit,
    Requires,
    Where,
    Match,
    Let,
    Return,
    Using,
    May,
    Use,
}

impl Keyword {
    pub fn from_word(word: &str) -> Option<Keyword> {
        use Keyword::*;
        Some(match word {
            "value" => Value,
            "entity" => Entity,
            "state" => State,
            "transitions" => Transitions,
            "invariant" => Invariant,
            "when" => When,
            "is" => Is,
            "not" => Not,
            "and" => And,
            "or" => Or,
            "implies" => Implies,
            "unique" => Unique,
            "true" => True,
            "false" => False,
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
            "audit" => Audit,
            "requires" => Requires,
            "where" => Where,
            "match" => Match,
            "let" => Let,
            "return" => Return,
            "using" => Using,
            "may" => May,
            "use" => Use,
            _ => return None,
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
    KebabName,
    Keyword(Keyword),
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
}

fn is_lower_or_digit(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_digit()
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
            'a'..='z' => self.lower_word(start),
            '0'..='9' => self.number(start),
            '"' => self.string(start),
            '-' if self.peek(1) == Some('>') => {
                self.bump();
                self.bump();
                TokenKind::Arrow
            }
            '=' if self.peek(1) == Some('=') => {
                self.bump();
                self.bump();
                TokenKind::EqualEqual
            }
            _ => {
                self.bump();
                match c {
                    '{' => TokenKind::LeftBrace,
                    '}' => TokenKind::RightBrace,
                    '(' => TokenKind::LeftParen,
                    ')' => TokenKind::RightParen,
                    '<' => TokenKind::LeftAngle,
                    '>' => TokenKind::RightAngle,
                    ',' => TokenKind::Comma,
                    ':' => TokenKind::Colon,
                    '.' => TokenKind::Dot,
                    '|' => TokenKind::Pipe,
                    _ => {
                        let message = if c == '-' {
                            "`-` is not part of a name here: kebab-name segments are lowercase, \
                             and binary minus is written with spaces"
                                .to_string()
                        } else if c == '_' {
                            "underscores are not allowed in names; use camelCase or kebab-case"
                                .to_string()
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

    /// lowerName, keyword, or kebab-name (SPEC.md §2.3): a `-` joins a kebab
    /// name only when preceded by a lowercase letter or digit and followed by
    /// a lowercase letter, with no whitespace.
    fn lower_word(&mut self, start: Position) -> TokenKind {
        let start_index = self.index;
        self.word_chars();
        let mut kebab = false;
        while self.peek(0) == Some('-')
            && self.peek(1).is_some_and(|c| c.is_ascii_lowercase())
            && is_lower_or_digit(self.chars[self.index - 1])
        {
            kebab = true;
            self.bump();
            self.word_chars();
        }
        let word: String = self.chars[start_index..self.index].iter().collect();
        if kebab {
            if word.chars().any(|c| c.is_ascii_uppercase()) {
                self.report(
                    Code::UnexpectedCharacter,
                    start,
                    format!("kebab-name `{word}` must be all lowercase"),
                );
                return TokenKind::Error;
            }
            return TokenKind::KebabName;
        }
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

    fn string(&mut self, start: Position) -> TokenKind {
        self.bump(); // opening quote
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
                            "invalid escape; allowed: \\\\ \\\" \\n \\t \\u{XXXX}",
                        ));
                    }
                }
                Some(_) => {
                    self.bump();
                }
            }
        }
        if ok {
            TokenKind::String
        } else {
            TokenKind::Error
        }
    }

    /// Consumes an escape after the backslash. Returns whether it is valid.
    fn escape(&mut self) -> bool {
        match self.peek(0) {
            Some('\\' | '"' | 'n' | 't') => {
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
        let text = "entity Order {\n  // c\n  number: String unique,\n}\n";
        let (tokens, _) = lex("t.entia", text);
        let joined: String = tokens.iter().map(|t| t.text.as_str()).collect();
        assert_eq!(joined, text);
    }

    #[test]
    fn names_and_keywords() {
        use TokenKind::*;
        assert_eq!(
            kinds("entity Order no-shipping-cancelled placedAt is"),
            [
                Keyword(self::Keyword::Entity),
                UpperName,
                KebabName,
                LowerName,
                Keyword(self::Keyword::Is)
            ]
        );
    }

    #[test]
    fn minus_with_spaces_is_not_kebab() {
        assert_eq!(codes("a - b"), ["E0001"]);
        assert_eq!(codes("always-True"), ["E0001"]);
        assert_eq!(codes("always-tRue"), ["E0001"]);
    }

    #[test]
    fn arrow_and_punctuation() {
        use TokenKind::*;
        assert_eq!(
            kinds("a: A | B -> C, List<Int>{}().=="),
            [
                LowerName, Colon, UpperName, Pipe, UpperName, Arrow, UpperName, Comma, UpperName,
                LeftAngle, UpperName, RightAngle, LeftBrace, RightBrace, LeftParen, RightParen,
                Dot, EqualEqual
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
