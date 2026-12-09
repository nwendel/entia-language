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
    /// The path the file was parsed under.
    pub file: String,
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
        let name = self.file.rsplit(['/', '\\']).next().unwrap_or(&self.file);
        let stem = name.strip_suffix(".entia").unwrap_or(name);
        ast::lower_named(&self.syntax(), &self.text, stem)
    }

    /// The canonical text of the file (SPEC.md §8), or `None` when it has a
    /// lexical or syntax diagnostic other than `E0103 comma-after-member`,
    /// whose commas the formatter drops, and `E0102 old-invariant-form`,
    /// which the formatter rewrites (§8.1).
    pub fn formatted(&self) -> Option<String> {
        let rewritten = [
            entia_diagnostics::Code::CommaAfterMember.id(),
            entia_diagnostics::Code::OldInvariantForm.id(),
        ];
        self.diagnostics
            .iter()
            .all(|d| rewritten.contains(&d.code))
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
        file: file.to_string(),
        text: text.to_string(),
        parse,
        diagnostics,
    }
}
