//! Entia syntax: lexer (SPEC.md §1.1, §2), error-tolerant parser into a
//! lossless rowan tree (§3), lowering to an owned AST, and the canonical
//! formatter (§8).

pub mod ast;
mod bodies;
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
    /// lexical or syntax diagnostic.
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
        file: file.to_string(),
        text: text.to_string(),
        parse,
        diagnostics,
    }
}

#[cfg(test)]
mod import_tests {
    use super::parse_source;

    fn imports(file: &str, text: &str) -> (Vec<String>, Vec<&'static str>) {
        let parsed = parse_source(file, text.as_bytes());
        let lowered = parsed.lower();
        let codes = parsed
            .diagnostics
            .iter()
            .map(|d| match d.code {
                "E0100" => "E0100",
                "E0212" => "E0212",
                _ => "other",
            })
            .collect();
        (
            lowered
                .imports
                .iter()
                .map(|u| format!("{}:{}", u.folder_text(), u.entry_text()))
                .collect(),
            codes,
        )
    }

    #[test]
    fn import_lines_before_a_declaration() {
        let (names, codes) = imports(
            "sales/f.function.entia",
            "import standard {\n    value Int\n}\nimport sales.pricing {\n    function discount(Int, Money)\n}\nimport standard {\n    operator \"+\"(Int, Int)\n    value String\n    function total()\n    type List\n}\n\nfunction f(): Int {\n    return 1\n}\n",
        );
        assert!(codes.is_empty(), "{codes:?}");
        assert_eq!(
            names,
            [
                "standard:value Int",
                "sales.pricing:function discount(Int, Money)",
                "standard:operator \"+\"(Int, Int)",
                "standard:value String",
                "standard:function total()",
                "standard:type List"
            ]
        );
    }

    #[test]
    fn imports_files_hold_only_import_lines() {
        let (names, codes) = imports(
            "sales/imports.entia",
            "import standard {\n    value Int\n}\n",
        );
        assert!(codes.is_empty(), "{codes:?}");
        assert_eq!(names, ["standard:value Int"]);
        let (_, codes) = imports("imports.entia", "");
        assert!(codes.is_empty(), "{codes:?}");
        let (_, codes) = imports(
            "imports.entia",
            "import standard {\n    value Int\n}\nvalue A {\n}\n",
        );
        assert_eq!(codes, ["E0212"]);
        let (names, codes) = imports(
            "imports.shared.entia",
            "import standard {\n    value Int\n}\n",
        );
        assert!(codes.is_empty(), "{codes:?}");
        assert_eq!(names, ["standard:value Int"]);
        let (_, codes) = imports(
            "a/imports.shared.entia",
            "import standard {\n    value Int\n}\nvalue A {\n}\n",
        );
        assert_eq!(codes, ["E0212"]);
    }

    #[test]
    fn broken_import_lines() {
        for broken in [
            // No entry.
            "import standard\n",
            // The old form: a name without its concept.
            "import standard.Int\n",
            "import standard {\n    Int\n}\n",
            // A function or an operator without its parameter types.
            "import standard {\n    function length\n}\n",
            "import standard {\n    operator \"+\"\n}\n",
            // Types after a value; a name of the wrong class.
            "import standard {\n    value Int(Int)\n}\n",
            "import standard {\n    value int\n}\n",
            "import standard {\n    operator plus(Int, Int)\n}\n",
            // One entry is a block too.
            "import standard value Int\n",
        ] {
            let text = format!("{broken}function a(): Int {{\n    return 1\n}}\n");
            let (names, codes) = imports("a.function.entia", &text);
            assert_eq!(codes, ["E0100"], "{broken}");
            assert!(names.is_empty(), "{broken}");
        }
        // A broken line is dropped; the next one still counts.
        let (names, codes) = imports(
            "a.function.entia",
            "import standard {\n    value Int,\n    value String\n}\nimport standard {\n    value Bool\n}\nfunction a(): Int {\n    return 1\n}\n",
        );
        assert_eq!(codes, ["E0100"]);
        assert_eq!(names, ["standard:value Bool"]);
    }

    #[test]
    fn format_merges_and_sorts() {
        let parsed = parse_source(
            "f.function.entia",
            "import standard {\n    value String\n}\nimport money { value Money }\n// numbers\nimport standard { operator \"+\"(Int,Int) value Int function length( String ) type List }\nfunction f(): Int {\n    return 1\n}\n"
                .as_bytes(),
        );
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        assert_eq!(
            parsed.formatted().unwrap(),
            "import money {\n    value Money\n}\n\nimport standard {\n    type List\n    value Int\n    value String\n    function length(String)\n    operator \"+\"(Int, Int)\n}\n\n// numbers\nfunction f(): Int {\n    return 1\n}\n"
        );
        let parsed = parse_source(
            "imports.entia",
            "import standard { value Int }\n".as_bytes(),
        );
        assert_eq!(
            parsed.formatted().unwrap(),
            "import standard {\n    value Int\n}\n"
        );
    }
}
