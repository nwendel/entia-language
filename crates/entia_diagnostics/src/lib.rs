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
    UnexpectedToken,
    MissingTrailingComma,
    DuplicateDeclaration,
    UnknownType,
    DuplicateField,
    DuplicateState,
    DuplicateDimension,
    UnknownDimension,
    UnknownState,
    GuardMentionsOwnDimension,
    RecursiveValue,
    WrongTypeArity,
    InvalidUnique,
    OneDeclarationPerFile,
    FileNameMismatch,
    ReservedFieldName,
    DuplicateInvariant,
    EmptyDimension,
    UnknownEntity,
    ActionNotBesideEntity,
    TransitionsRemoved,
    DuplicateParameter,
    ConflictingChange,
    MissingField,
    UnknownField,
    UnknownParameter,
    TypeMismatch,
    UnknownOperation,
    UnknownAction,
    CallsPublicAction,
    ArgumentCount,
    RecursiveAction,
    InvariantViolated,
    UnreachableState,
    DeadAction,
    UnusedPrivateAction,
    NotYetSupported,
}

impl Code {
    pub fn id(self) -> &'static str {
        self.entry().0
    }

    pub fn name(self) -> &'static str {
        self.entry().1
    }

    fn entry(self) -> (&'static str, &'static str) {
        use Code::*;
        match self {
            UnexpectedCharacter => ("E0001", "unexpected-character"),
            UnterminatedString => ("E0002", "unterminated-string"),
            MalformedNumber => ("E0003", "malformed-number"),
            InvalidEncoding => ("E0004", "invalid-encoding"),
            InvalidEscape => ("E0005", "invalid-escape"),
            UnexpectedToken => ("E0100", "unexpected-token"),
            MissingTrailingComma => ("E0101", "missing-trailing-comma"),
            DuplicateDeclaration => ("E0200", "duplicate-declaration"),
            UnknownType => ("E0201", "unknown-type"),
            DuplicateField => ("E0202", "duplicate-field"),
            DuplicateState => ("E0203", "duplicate-state"),
            DuplicateDimension => ("E0204", "duplicate-dimension"),
            UnknownDimension => ("E0205", "unknown-dimension"),
            UnknownState => ("E0206", "unknown-state"),
            GuardMentionsOwnDimension => ("E0207", "guard-mentions-moved-dimension"),
            RecursiveValue => ("E0208", "recursive-value"),
            WrongTypeArity => ("E0209", "wrong-type-arity"),
            InvalidUnique => ("E0211", "invalid-unique"),
            OneDeclarationPerFile => ("E0212", "one-declaration-per-file"),
            FileNameMismatch => ("E0213", "file-name-mismatch"),
            ReservedFieldName => ("E0215", "reserved-field-name"),
            DuplicateInvariant => ("E0216", "duplicate-invariant"),
            EmptyDimension => ("E0217", "empty-dimension"),
            UnknownEntity => ("E0218", "unknown-entity"),
            ActionNotBesideEntity => ("E0219", "action-not-beside-entity"),
            TransitionsRemoved => ("E0220", "transitions-removed"),
            DuplicateParameter => ("E0221", "duplicate-parameter"),
            ConflictingChange => ("E0222", "conflicting-change"),
            MissingField => ("E0223", "missing-field"),
            UnknownField => ("E0224", "unknown-field"),
            UnknownParameter => ("E0225", "unknown-parameter"),
            TypeMismatch => ("E0226", "type-mismatch"),
            UnknownOperation => ("E0227", "unknown-operation"),
            UnknownAction => ("E0228", "unknown-action"),
            CallsPublicAction => ("E0229", "calls-public-action"),
            ArgumentCount => ("E0230", "argument-count"),
            RecursiveAction => ("E0231", "recursive-action"),
            InvariantViolated => ("E0300", "invariant-violated"),
            UnreachableState => ("W0301", "unreachable-state"),
            DeadAction => ("W0302", "dead-action"),
            UnusedPrivateAction => ("W0303", "unused-private-action"),
            NotYetSupported => ("E0900", "not-yet-supported"),
        }
    }

    pub fn severity(self) -> Severity {
        match self {
            Code::UnreachableState | Code::DeadAction | Code::UnusedPrivateAction => {
                Severity::Warning
            }
            _ => Severity::Error,
        }
    }
}

/// One text replacement of a suggested fix (SPEC.md §10.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Edit {
    pub span: Span,
    pub text: String,
}

/// A file a fix creates; `file` is relative to the checked directory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NewFile {
    pub file: String,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Fix {
    pub title: String,
    pub edits: Vec<Edit>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub files: Vec<NewFile>,
}

impl Fix {
    /// A fix that replaces one span.
    pub fn replace(span: Span, text: impl Into<String>) -> Self {
        let text = text.into();
        Fix {
            title: format!("replace with `{text}`"),
            edits: vec![Edit { span, text }],
            files: Vec::new(),
        }
    }
}

/// One dimension an action moves: `dimension: from -> to`. `from` is absent
/// for the start states of a creating `new` action (SPEC.md §7.8.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MoveStep {
    pub dimension: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    pub to: String,
    /// The private actions that brought the move in, from the public action
    /// down to the one that wrote it (SPEC.md §7.13.5); absent for a move the
    /// action wrote itself.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<String>,
}

/// One step of an `E0300` counterexample: an action and its moves.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PathStep {
    /// The dotted action name, `Order.confirm`.
    pub action: String,
    pub moves: Vec<MoveStep>,
}

/// Another location that explains a diagnostic (SPEC.md §10.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Related {
    pub file: String,
    pub span: Span,
    pub message: String,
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
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fix: Option<Fix>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub related: Vec<Related>,
    /// The counterexample of an `E0300`; present (possibly empty) only there.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<Vec<PathStep>>,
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
            fix: None,
            related: Vec::new(),
            path: None,
        }
    }

    pub fn with_path(mut self, path: Vec<PathStep>) -> Self {
        self.path = Some(path);
        self
    }

    pub fn with_found(mut self, found: impl Into<String>) -> Self {
        self.found = Some(found.into());
        self
    }

    pub fn with_expected(mut self, expected: impl Into<String>) -> Self {
        self.expected = Some(expected.into());
        self
    }

    pub fn with_fix(mut self, fix: Option<Fix>) -> Self {
        self.fix = fix;
        self
    }

    pub fn with_related(
        mut self,
        file: impl Into<String>,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        self.related.push(Related {
            file: file.into(),
            span,
            message: message.into(),
        });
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
    fn codes_have_stable_ids_and_names() {
        assert_eq!(Code::UnexpectedToken.id(), "E0100");
        assert_eq!(Code::NotYetSupported.name(), "not-yet-supported");
        assert_eq!(Code::EmptyDimension.id(), "E0217");
        assert_eq!(Code::InvariantViolated.id(), "E0300");
        assert_eq!(Code::DeadAction.name(), "dead-action");
        assert_eq!(Code::TransitionsRemoved.id(), "E0220");
        assert_eq!(Code::UnknownOperation.id(), "E0227");
    }

    #[test]
    fn state_warnings_do_not_reject() {
        let r = Report::new(vec![
            Diagnostic::new(Code::UnreachableState, "a.entia", at(1, 1), "x"),
            Diagnostic::new(Code::DeadAction, "a.entia", at(2, 1), "x"),
        ]);
        assert_eq!(r.verdict, Verdict::Accepted);
        let r = Report::new(vec![
            Diagnostic::new(Code::InvariantViolated, "a.entia", at(1, 1), "x").with_path(vec![]),
        ]);
        assert_eq!(r.verdict, Verdict::Rejected);
        assert!(r.to_json().contains("\"path\": []"));
    }

    #[test]
    fn fix_serializes_with_edits() {
        let d = Diagnostic::new(Code::UnknownType, "a.entia", at(1, 1), "x")
            .with_fix(Some(Fix::replace(at(1, 1), "Customer")))
            .with_related("b.entia", at(2, 3), "first here");
        let json = Report::new(vec![d]).to_json();
        assert!(json.contains("\"title\": \"replace with `Customer`\""));
        assert!(json.contains("\"related\""));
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
        assert!(!json.contains("\"related\":"));
    }
}
