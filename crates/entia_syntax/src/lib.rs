//! Entia syntax: lexer (SPEC.md §1.1, §2), error-tolerant parser into a
//! lossless rowan tree (§3), lowering to an owned AST, and the canonical
//! formatter (§8).

pub mod ast;
pub mod format;
pub mod lexer;
pub mod parser;
pub mod syntax_kind;

use entia_diagnostics::Diagnostic;

pub use lexer::{Keyword, Token, TokenKind, lex, lex_bytes};
pub use syntax_kind::{SyntaxKind, SyntaxNode};

/// One source file after lexing and parsing.
#[derive(Debug, Clone)]
pub struct ParsedFile {
    /// The text that was parsed: the whole file, or its valid UTF-8 prefix.
    pub text: String,
    pub parse: parser::Parse,
    /// Lexical diagnostics followed by syntax diagnostics.
    pub diagnostics: Vec<Diagnostic>,
}

impl ParsedFile {
    pub fn syntax(&self) -> SyntaxNode {
        self.parse.syntax()
    }

    pub fn lower(&self) -> ast::SourceFile {
        ast::lower(&self.syntax(), &self.text)
    }

    /// The canonical layout, or `None` when the file has diagnostics.
    pub fn formatted(&self) -> Option<String> {
        self.diagnostics
            .is_empty()
            .then(|| format::format(&self.syntax()))
    }
}

/// Lexes and parses the raw bytes of one file. `file` names it in diagnostics.
pub fn parse_source(file: &str, bytes: &[u8]) -> ParsedFile {
    let (text, truncated) = match std::str::from_utf8(bytes) {
        Ok(text) => (text, false),
        Err(error) => (
            std::str::from_utf8(&bytes[..error.valid_up_to()]).expect("valid prefix"),
            true,
        ),
    };
    let (tokens, mut diagnostics) = lex_bytes(file, bytes);
    let parse = parser::parse(file, &tokens, truncated);
    diagnostics.extend(parse.diagnostics.iter().cloned());
    ParsedFile {
        text: text.to_string(),
        parse,
        diagnostics,
    }
}
