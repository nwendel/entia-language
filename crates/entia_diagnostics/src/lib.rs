//! Diagnostic model and the JSON report format defined in SPEC.md §10.

use serde::Serialize;

/// A 1-based line/column position. Columns count Unicode scalar values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Position {
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Span {
    pub start: Position,
    pub end: Position,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Error,
    Warning,
}

/// Stable diagnostic codes (SPEC.md §10.3). A code never changes meaning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Code {
    UnexpectedCharacter,
    UnterminatedString,
    MalformedNumber,
    InvalidEncoding,
    InvalidEscape,
    NotYetImplemented,
}

impl Code {
    pub fn id(self) -> &'static str {
        match self {
            Code::UnexpectedCharacter => "E0001",
            Code::UnterminatedString => "E0002",
            Code::MalformedNumber => "E0003",
            Code::InvalidEncoding => "E0004",
            Code::InvalidEscape => "E0005",
            Code::NotYetImplemented => "E0999",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Code::UnexpectedCharacter => "unexpected-character",
            Code::UnterminatedString => "unterminated-string",
            Code::MalformedNumber => "malformed-number",
            Code::InvalidEncoding => "invalid-encoding",
            Code::InvalidEscape => "invalid-escape",
            Code::NotYetImplemented => "not-yet-implemented",
        }
    }

    pub fn severity(self) -> Severity {
        Severity::Error
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub code: &'static str,
    pub name: &'static str,
    pub severity: Severity,
    pub message: String,
    pub file: String,
    pub span: Span,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub found: Option<String>,
}

impl Diagnostic {
    pub fn new(
        code: Code,
        file: impl Into<String>,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        Diagnostic {
            code: code.id(),
            name: code.name(),
            severity: code.severity(),
            message: message.into(),
            file: file.into(),
            span,
            expected: None,
            found: None,
        }
    }

    pub fn with_found(mut self, found: impl Into<String>) -> Self {
        self.found = Some(found.into());
        self
    }

    pub fn with_expected(mut self, expected: impl Into<String>) -> Self {
        self.expected = Some(expected.into());
        self
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Verdict {
    Accepted,
    Rejected,
}

/// The whole output of `entia check --format json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Report {
    pub verdict: Verdict,
    pub diagnostics: Vec<Diagnostic>,
}

impl Report {
    /// Sorts diagnostics by file, line, column (SPEC.md §10.1) and derives the verdict.
    pub fn new(mut diagnostics: Vec<Diagnostic>) -> Self {
        diagnostics.sort_by(|a, b| (&a.file, a.span.start).cmp(&(&b.file, b.span.start)));
        let rejected = diagnostics.iter().any(|d| d.severity == Severity::Error);
        Report {
            verdict: if rejected {
                Verdict::Rejected
            } else {
                Verdict::Accepted
            },
            diagnostics,
        }
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).expect("report serializes")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(line: u32, column: u32) -> Span {
        let p = Position { line, column };
        Span { start: p, end: p }
    }

    #[test]
    fn empty_report_is_accepted() {
        assert_eq!(Report::new(vec![]).verdict, Verdict::Accepted);
    }

    #[test]
    fn errors_reject_and_sort_by_file_then_position() {
        let r = Report::new(vec![
            Diagnostic::new(Code::UnexpectedCharacter, "b.entia", at(1, 1), "x"),
            Diagnostic::new(Code::UnexpectedCharacter, "a.entia", at(2, 1), "x"),
            Diagnostic::new(Code::UnexpectedCharacter, "a.entia", at(1, 5), "x"),
        ]);
        assert_eq!(r.verdict, Verdict::Rejected);
        let order: Vec<_> = r
            .diagnostics
            .iter()
            .map(|d| (d.file.as_str(), d.span.start.line))
            .collect();
        assert_eq!(order, [("a.entia", 1), ("a.entia", 2), ("b.entia", 1)]);
    }

    #[test]
    fn json_omits_absent_optional_fields() {
        let r = Report::new(vec![Diagnostic::new(
            Code::UnexpectedCharacter,
            "a.entia",
            at(1, 1),
            "x",
        )]);
        let json = r.to_json();
        assert!(json.contains("\"verdict\": \"rejected\""));
        assert!(!json.contains("\"expected\":"));
    }
}
