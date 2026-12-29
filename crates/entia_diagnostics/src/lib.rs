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
    InvalidTextValue,
    UnexpectedToken,
    NotBeforeTest,
    DuplicateDeclaration,
    UnknownType,
    DuplicateField,
    DuplicateState,
    DuplicateDimension,
    UnknownDimension,
    UnknownState,
    RecursiveValue,
    WrongTypeArity,
    OneDeclarationPerFile,
    FileNameMismatch,
    DuplicateInvariant,
    EmptyDimension,
    UnknownAggregate,
    ActionNotBesideAggregate,
    DuplicateParameter,
    ConflictingChange,
    MissingField,
    UnknownField,
    UnknownParameter,
    TypeMismatch,
    UnknownOperation,
    UnknownAction,
    ArgumentCount,
    RecursiveAction,
    MisplacedEntity,
    InvalidKey,
    NotAllowedInForEach,
    UnknownName,
    DuplicateLet,
    ActionFormMismatch,
    UsedAfterDelete,
    InvalidLiteral,
    UnknownFunction,
    RecursiveFunction,
    TypeNotKnown,
    MisplacedShape,
    RequiresWithoutParameters,
    NotAVar,
    UnknownOperator,
    OperatorParameters,
    OperatorNotDeclared,
    IntrinsicOutsideStandard,
    UnknownLimit,
    TypeParameterNotInParameters,
    InvalidRefinement,
    WithoutTypeParameter,
    NotImported,
    UnusedImport,
    UnknownImport,
    DuplicateImport,
    LibraryProblem,
    ConstructorReturn,
    EntityLiteral,
    RemoveNeedsDeletion,
    EffectNotInUses,
    EffectInFunction,
    DuplicateEffect,
    UnusedEffect,
    /// A choice that is not well declared (SPEC.md §7.29.2).
    InvalidChoice,
    /// `when` on something that is not a choice (SPEC.md §7.29.5).
    WhenNeedsChoice,
    /// `is` in a `when` naming what is not a case, or a case again.
    NotACase,
    /// A `when` that does not name every case.
    MissingCase,
    /// A combination that is not well declared (SPEC.md §7.31).
    InvalidCombination,
    /// `defer` in front of a call of an operation that is not `immediate`
    /// (SPEC.md §7.32.3).
    DeferNotImmediate,
    /// A use of an `Unidentified<...>` that was given to a store's
    /// `insert` before (SPEC.md §7.34.4).
    InsertedAlready,
    /// A state dimension with no `start` state (SPEC.md §7.1).
    NoStartState,
    /// A constructor that starts a dimension in a state without `start`
    /// (SPEC.md §7.12.4).
    NotAStartState,
    /// A `state` used as a type anywhere but as a dimension of an
    /// aggregate or entity (SPEC.md §7.1).
    /// A state declaration without a `transitions` block.
    MissingTransitions,
    /// A move that the transitions of its state do not allow.
    TransitionNotAllowed,
    UnknownConstant,
    ConstantFails,
    /// An enumeration without cases, or two cases with one value (SPEC.md
    /// §7.53.1).
    InvalidEnumeration,
    MisplacedAggregate,
    StoreDeletion,
    InvariantViolated,
    EntityNotNew,
    CannotFail,
    OutOfDate,
    /// What the state checker cannot tell of a program (SPEC.md §7.9).
    TooComplex,
    AlwaysFails,
    RulesContradict,
    RuleBroken,
    CannotProve,
    MayNotEnd,
    /// A proof of the solver that Lean did not re-check (`--certify`).
    NotRechecked,
    UnreachableState,
    DeadAction,
    /// A proof that used more than half of the solver's budget.
    FragileProof,
    NotYetSupported,
    NotRead,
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
            InvalidTextValue => ("E0006", "invalid-text-value"),
            UnexpectedToken => ("E0100", "unexpected-token"),
            NotBeforeTest => ("E0104", "not-before-test"),
            DuplicateDeclaration => ("E0200", "duplicate-declaration"),
            UnknownType => ("E0201", "unknown-type"),
            DuplicateField => ("E0202", "duplicate-field"),
            DuplicateState => ("E0203", "duplicate-state"),
            DuplicateDimension => ("E0204", "duplicate-dimension"),
            UnknownDimension => ("E0205", "unknown-dimension"),
            UnknownState => ("E0206", "unknown-state"),
            RecursiveValue => ("E0208", "recursive-value"),
            WrongTypeArity => ("E0209", "wrong-type-arity"),
            OneDeclarationPerFile => ("E0212", "one-declaration-per-file"),
            FileNameMismatch => ("E0213", "file-name-mismatch"),
            DuplicateInvariant => ("E0216", "duplicate-invariant"),
            EmptyDimension => ("E0217", "empty-dimension"),
            UnknownAggregate => ("E0218", "unknown-aggregate"),
            ActionNotBesideAggregate => ("E0219", "action-not-beside-aggregate"),
            DuplicateParameter => ("E0221", "duplicate-parameter"),
            ConflictingChange => ("E0222", "conflicting-change"),
            MissingField => ("E0223", "missing-field"),
            UnknownField => ("E0224", "unknown-field"),
            UnknownParameter => ("E0225", "unknown-parameter"),
            TypeMismatch => ("E0226", "type-mismatch"),
            UnknownOperation => ("E0227", "unknown-operation"),
            UnknownAction => ("E0228", "unknown-action"),
            ArgumentCount => ("E0230", "argument-count"),
            RecursiveAction => ("E0231", "recursive-action"),
            MisplacedEntity => ("E0232", "misplaced-entity"),
            InvalidKey => ("E0233", "invalid-key"),
            NotAllowedInForEach => ("E0235", "not-allowed-in-for-each"),
            UnknownName => ("E0240", "unknown-name"),
            DuplicateLet => ("E0241", "duplicate-let"),
            ActionFormMismatch => ("E0243", "action-form-mismatch"),
            UsedAfterDelete => ("E0244", "used-after-delete"),
            InvalidLiteral => ("E0245", "invalid-literal"),
            UnknownFunction => ("E0247", "unknown-function"),
            RecursiveFunction => ("E0248", "recursive-function"),
            TypeNotKnown => ("E0249", "type-not-known"),
            MisplacedShape => ("E0250", "misplaced-shape"),
            RequiresWithoutParameters => ("E0251", "requires-without-parameters"),
            NotAVar => ("E0252", "not-a-var"),
            UnknownOperator => ("E0253", "unknown-operator"),
            OperatorParameters => ("E0254", "operator-parameters"),
            OperatorNotDeclared => ("E0255", "operator-not-declared"),
            IntrinsicOutsideStandard => ("E0256", "intrinsic-outside-standard"),
            UnknownLimit => ("E0257", "unknown-limit"),
            TypeParameterNotInParameters => ("E0258", "type-parameter-not-in-parameters"),
            InvalidRefinement => ("E0260", "invalid-refinement"),
            WithoutTypeParameter => ("E0261", "without-type-parameter"),
            NotImported => ("E0262", "not-imported"),
            UnusedImport => ("E0263", "unused-import"),
            UnknownImport => ("E0264", "unknown-import"),
            DuplicateImport => ("E0265", "duplicate-import"),
            LibraryProblem => ("E0266", "library-problem"),
            ConstructorReturn => ("E0267", "constructor-return"),
            EntityLiteral => ("E0268", "entity-literal"),
            RemoveNeedsDeletion => ("E0269", "remove-needs-deletion"),
            EffectNotInUses => ("E0276", "effect-not-in-uses"),
            EffectInFunction => ("E0277", "effect-in-function"),
            DuplicateEffect => ("E0279", "duplicate-effect"),
            UnusedEffect => ("E0280", "unused-effect"),
            InvalidChoice => ("E0281", "invalid-choice"),
            WhenNeedsChoice => ("E0282", "when-needs-a-choice"),
            NotACase => ("E0283", "not-a-case"),
            MissingCase => ("E0284", "missing-case"),
            InvalidCombination => ("E0287", "invalid-combination"),
            DeferNotImmediate => ("E0288", "defer-not-immediate"),
            InsertedAlready => ("E0289", "inserted-already"),
            NoStartState => ("E0290", "no-start-state"),
            NotAStartState => ("E0291", "not-a-start-state"),
            MissingTransitions => ("E0293", "missing-transitions"),
            TransitionNotAllowed => ("E0294", "transition-not-allowed"),
            UnknownConstant => ("E0295", "unknown-constant"),
            ConstantFails => ("E0296", "constant-fails"),
            InvalidEnumeration => ("E0297", "invalid-enumeration"),
            MisplacedAggregate => ("E0298", "misplaced-aggregate"),
            StoreDeletion => ("E0299", "store-deletion"),
            InvariantViolated => ("E0300", "invariant-violated"),
            EntityNotNew => ("E0301", "entity-not-new"),
            CannotFail => ("E0302", "cannot-fail"),
            OutOfDate => ("E0303", "out-of-date"),
            TooComplex => ("E0304", "too-complex"),
            AlwaysFails => ("E0305", "always-fails"),
            RulesContradict => ("E0306", "rules-contradict"),
            RuleBroken => ("E0310", "rule-broken"),
            CannotProve => ("E0311", "cannot-prove"),
            MayNotEnd => ("E0312", "may-not-end"),
            NotRechecked => ("E0314", "not-rechecked"),
            UnreachableState => ("W0301", "unreachable-state"),
            DeadAction => ("W0302", "dead-action"),
            FragileProof => ("W0310", "fragile-proof"),
            NotYetSupported => ("E0900", "not-yet-supported"),
            NotRead => ("E0901", "not-read"),
        }
    }

    pub fn severity(self) -> Severity {
        match self {
            Code::UnreachableState | Code::DeadAction | Code::FragileProof => Severity::Warning,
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Fix {
    pub title: String,
    pub edits: Vec<Edit>,
}

impl Fix {
    /// A fix that replaces one span.
    pub fn replace(span: Span, text: impl Into<String>) -> Self {
        let text = text.into();
        Fix {
            title: format!("replace with `{text}`"),
            edits: vec![Edit { span, text }],
        }
    }
}

/// One change of a step (SPEC.md §7.8.1, §7.14.7). A move of an aggregate
/// dimension is `dimension: from -> to`; `from` is absent for the start
/// states of a creating `new` action. A change of an owned list names the
/// `list` and how many `lines` it touches: a move of line states
/// (`dimension`, `from`, `to`), an `edit` (`append` or `remove`), or, in a
/// creating step, how many lines the list starts with.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct MoveStep {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub list: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dimension: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub to: Option<String>,
    /// For a change of entities `one`, `each` or how many (`2`); `none`, `one`
    /// or `many` in a creating step.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub entities: Option<String>,
    /// `append` or `remove`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub edit: Option<String>,
    /// The actions that brought the change in, from the one that is run
    /// down to the one that wrote it (SPEC.md §7.13.5); absent for a change
    /// the action wrote itself.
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

/// The rule an `E0310` or `E0311` is about (SPEC.md §10.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Rule {
    /// `"invariant"` of a value or `"requires"` of a function.
    pub kind: &'static str,
    pub name: String,
    /// The value or the function that states the rule.
    pub of: String,
}

/// One input of the example that breaks a rule (SPEC.md §10.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExampleValue {
    pub name: String,
    /// The value as Entia writes it.
    pub value: String,
}

/// One call of a run that breaks an invariant (SPEC.md §7.47.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Call {
    /// The dotted name of the constructor or action, `Account.open`.
    pub action: String,
    /// Its arguments, in order (a value without a one-line literal by
    /// its parts).
    pub arguments: Vec<ExampleValue>,
    /// The call as a command writes it: `let account :=
    /// Account.open("a", 1, 0)`, `account.freeze()`.
    pub text: String,
}

impl Call {
    /// The call as a message shows it: as a command writes it, with the parts
    /// of an argument that has no one-line literal.
    pub fn shown(&self) -> String {
        let parts: Vec<String> = (self.arguments.iter())
            .filter(|a| a.name.contains('.') || a.name.starts_with("count("))
            .map(|a| format!("{} = {}", a.name, a.value))
            .collect();
        match parts.is_empty() {
            true => format!("`{}`", self.text),
            false => format!("`{}` with {}", self.text, parts.join(", ")),
        }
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
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fix: Option<Fix>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub related: Vec<Related>,
    /// The counterexample of an `E0300`; present (possibly empty) only there.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<Vec<PathStep>>,
    /// The rule of an `E0300`, `E0306`, `E0310` or `E0311`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rule: Option<Rule>,
    /// The inputs that break the rule of an `E0310`; absent when the
    /// rule is broken whatever the inputs are.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub example: Vec<ExampleValue>,
    /// The run of an `E0300` (SPEC.md §7.8.1), and of an `E0310` of an action
    /// that breaks an invariant of its aggregate: a constructor, then
    /// actions, the last the one that breaks it (SPEC.md §7.47.1).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub calls: Vec<Call>,
    /// Invariants with which an `E0311` would be proved, as Entia writes
    /// them (SPEC.md §7.47.2).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub suggested: Vec<String>,
    /// The rules that this is only an error because of: where one of them is
    /// reported not to hold, nothing is said of what follows from it (SPEC.md
    /// §7.64.4). Never shown.
    #[serde(skip)]
    pub rests_on: Vec<Rule>,
    /// Where the rule is asked, where the error is at the part that breaks it instead
    /// (SPEC.md §10.4). Never shown.
    #[serde(skip)]
    pub asked_at: Option<(String, Span)>,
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
            rule: None,
            example: Vec::new(),
            calls: Vec::new(),
            suggested: Vec::new(),
            rests_on: Vec::new(),
            asked_at: None,
        }
    }

    pub fn with_path(mut self, path: Vec<PathStep>) -> Self {
        self.path = Some(path);
        self
    }

    pub fn with_rule(mut self, rule: Rule, example: Vec<ExampleValue>) -> Self {
        self.rule = Some(rule);
        self.example = example;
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

/// What the compiler writes after the name of a declaration of the program
/// that a library declares too, so that the two are told apart wherever a
/// name is kept (SPEC.md §1.5.3). No name in a source file has it, and nobody
/// sees it: what is shown goes through [`written`] or [`shown`].
pub const OTHER: char = '\u{E000}';

/// One name as it is written in the source.
pub fn written(name: &str) -> &str {
    name.trim_end_matches(OTHER)
}

/// A text with names in it as they are written in the source.
pub fn unmarked(text: &str) -> std::borrow::Cow<'_, str> {
    match text.contains(OTHER) {
        true => text.replace(OTHER, "").into(),
        false => text.into(),
    }
}

/// A text with names in it, as it is shown: a name of the program next to the
/// same name of a library says which it is.
pub fn shown(text: &str) -> String {
    if !text.contains(OTHER) {
        return text.to_string();
    }
    let part = |c: char| c.is_alphanumeric();
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(OTHER) {
        let before = &rest[..at];
        rest = &rest[at + OTHER.len_utf8()..];
        out.push_str(before);
        let start = before.rfind(|c| !part(c)).map_or(0, |i| {
            i + before[i..].chars().next().map_or(0, char::len_utf8)
        });
        let name = &before[start..];
        let both = !name.is_empty()
            && text.match_indices(name).any(|(i, _)| {
                let next = text[i + name.len()..].chars().next();
                let previous = text[..i].chars().next_back();
                !previous.is_some_and(part) && !next.is_some_and(|c| part(c) || c == OTHER)
            });
        // Only right before the closing `` ` ``: a type inside another stays
        // one that can be read as Entia.
        if both && rest.starts_with('`') {
            out.push_str("` of the program");
            rest = &rest[1..];
        }
    }
    out.push_str(rest);
    out
}

impl Diagnostic {
    /// The diagnostic with every text as it is shown ([`shown`]).
    fn into_shown(mut self) -> Self {
        let each = |text: &mut String| {
            if text.contains(OTHER) {
                *text = shown(text);
            }
        };
        let plain = |text: &mut String| text.retain(|c| c != OTHER);
        each(&mut self.message);
        self.expected.iter_mut().for_each(each);
        self.found.iter_mut().for_each(each);
        self.suggested.iter_mut().for_each(plain);
        for related in &mut self.related {
            each(&mut related.message);
        }
        for edit in self.fix.iter_mut().flat_map(|f| &mut f.edits) {
            plain(&mut edit.text);
        }
        self.fix.iter_mut().for_each(|f| each(&mut f.title));
        if let Some(rule) = &mut self.rule {
            plain(&mut rule.name);
            plain(&mut rule.of);
        }
        for step in self.path.iter_mut().flatten() {
            plain(&mut step.action);
            step.moves
                .iter_mut()
                .flat_map(|m| &mut m.via)
                .for_each(plain);
        }
        let value = |given: &mut ExampleValue| {
            plain(&mut given.name);
            plain(&mut given.value);
        };
        for call in &mut self.calls {
            plain(&mut call.action);
            plain(&mut call.text);
            call.arguments.iter_mut().for_each(value);
        }
        self.example.iter_mut().for_each(value);
        self
    }
}

/// The whole output of `entia check --format json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Report {
    pub verdict: Verdict,
    pub diagnostics: Vec<Diagnostic>,
    /// What the proofs of an accepted program rest on that no Lean proof
    /// checked for it (SPEC.md §7.59); empty for a rejected program.
    #[serde(rename = "takenOnFaith", skip_serializing_if = "Vec::is_empty")]
    pub taken_on_faith: Vec<Faith>,
    /// Every command of an accepted program that can fail with declared
    /// values (SPEC.md §7.60.3); empty for a rejected program.
    #[serde(rename = "canFail", skip_serializing_if = "Vec::is_empty")]
    pub can_fail: Vec<CanFail>,
}

/// The declared values one command can fail with (SPEC.md §7.60.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CanFail {
    pub command: String,
    #[serde(rename = "with")]
    pub failures: Vec<String>,
}

/// One link between "the rules are proved" and "the rules hold when the
/// program runs" that no Lean proof checked for this program (SPEC.md
/// §7.59).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Faith {
    pub link: Link,
    /// What is taken on faith, in plain words.
    pub what: String,
    /// The declarations it is about, where it is about some: the
    /// intrinsics the compiled code uses, as an `import` names them; the
    /// constants by name.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub names: Vec<String>,
    /// What would take it off the list.
    pub until: String,
}

/// The links of SPEC.md §7.59.2, in the order a build lists them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Link {
    /// The solver's answers.
    Solver,
    /// A fact the proofs assume about an intrinsic.
    Fact,
    /// The rules of constants, checked by running them.
    Constants,
    /// The compiler: the run form, the proof steps and formulas it makes.
    Compiler,
    /// The compiled code of the program, with the intrinsics it uses.
    Code,
    /// What runs the compiled module.
    Host,
}

impl Report {
    /// Sorts diagnostics by file, line, column (SPEC.md §10.1) and derives the verdict.
    pub fn new(mut diagnostics: Vec<Diagnostic>) -> Self {
        diagnostics.sort_by(|a, b| (&a.file, a.span.start).cmp(&(&b.file, b.span.start)));
        let rejected = diagnostics.iter().any(|d| d.severity == Severity::Error);
        let diagnostics = (diagnostics.into_iter())
            .map(Diagnostic::into_shown)
            .collect();
        Report {
            verdict: if rejected {
                Verdict::Rejected
            } else {
                Verdict::Accepted
            },
            diagnostics,
            taken_on_faith: Vec::new(),
            can_fail: Vec::new(),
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
    fn the_program_s_of_two_names_is_said_to_be_its_own() {
        assert_eq!(shown("found `Done\u{E000}`"), "found `Done`");
        assert_eq!(
            shown("expected `Done`, found `Done\u{E000}`"),
            "expected `Done`, found `Done` of the program"
        );
        assert_eq!(
            shown("expected `Done`, found `List<Done\u{E000}>`"),
            "expected `Done`, found `List<Done>`"
        );
        assert_eq!(
            shown("`Done\u{E000}` is not `NotDone`"),
            "`Done` is not `NotDone`"
        );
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
