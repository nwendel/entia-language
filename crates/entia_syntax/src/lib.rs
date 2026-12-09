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
        self.lower_among(&[])
    }

    /// The name of the file without its folder and `.entia`.
    pub fn stem(&self) -> &str {
        let name = self.file.rsplit(['/', '\\']).next().unwrap_or(&self.file);
        name.strip_suffix(".entia").unwrap_or(name)
    }

    /// `lower` of one file of a program, where `shared` names the
    /// functions that several files declare
    /// ([`ast::shared_function_names`]).
    pub fn lower_among(&self, shared: &[String]) -> ast::SourceFile {
        ast::lower_named(&self.syntax(), &self.text, self.stem(), shared)
    }
}

/// The name a file holding `text` must have, `.entia` included
/// (SPEC.md §1.3): `Money.value.entia` for `value Money { ... }`. `None`
/// when the text holds no declaration whose name parses.
pub fn file_name_for(text: &str) -> Option<String> {
    let parsed = parse_source("", text.as_bytes());
    ast::required_file_name(&parsed.lower()).map(|stem| format!("{stem}.entia"))
}

/// Lowers the files of a program together, so that functions that share
/// a name are told apart (SPEC.md §7.24.5).
pub fn lower_program<'f>(files: impl IntoIterator<Item = &'f ParsedFile>) -> Vec<ast::SourceFile> {
    let files: Vec<&ParsedFile> = files.into_iter().collect();
    let shared = ast::shared_function_names(files.iter().map(|f| f.stem()));
    files.iter().map(|f| f.lower_among(&shared)).collect()
}

impl ParsedFile {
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
