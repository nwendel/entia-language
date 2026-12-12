//! Commands, first subset (SPEC.md §7.16): members that create aggregates
//! and call their public actions with literal arguments.

use crate::actions::{directory, in_directory, type_text};
use crate::{Checker, File, file_stem, suggestion};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    Action, ActionKind, Command, CommandMember, Decl, DeclKind, Literal, LiteralKind, Name, Param,
    TypeRef,
};
use std::collections::HashMap;

/// What a let names.
struct Let<'a> {
    span: Span,
    /// `None` when the aggregate did not resolve (reported at the let).
    aggregate: Option<&'a str>,
    /// The member that deleted it.
    deleted: Option<Span>,
}

type Lets<'a> = HashMap<&'a str, Let<'a>>;

/// `YYYY-MM-DD`, a date of the calendar (SPEC.md §7.16.3).
pub fn is_date(text: &str) -> bool {
    let b = text.as_bytes();
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return false;
    }
    let number = |range: std::ops::Range<usize>| -> Option<u32> {
        let digits = &text[range];
        if digits.bytes().all(|c| c.is_ascii_digit()) {
            digits.parse().ok()
        } else {
            None
        }
    };
    let (Some(year), Some(month), Some(day)) = (number(0..4), number(5..7), number(8..10)) else {
        return false;
    };
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return false,
    };
    (1..=days).contains(&day)
}

/// `YYYY-MM-DDThh:mm:ss[.fraction]Z` (SPEC.md §7.16.3).
pub fn is_instant(text: &str) -> bool {
    let Some(rest) = text.strip_suffix('Z') else {
        return false;
    };
    if !rest.is_ascii() || rest.len() < 19 || !is_date(&rest[..10]) || &rest[10..11] != "T" {
        return false;
    }
    let time = &rest.as_bytes()[11..19];
    let two = |i: usize| -> Option<u32> {
        if time[i].is_ascii_digit() && time[i + 1].is_ascii_digit() {
            Some(u32::from(time[i] - b'0') * 10 + u32::from(time[i + 1] - b'0'))
        } else {
            None
        }
    };
    let clock = time[2] == b':'
        && time[5] == b':'
        && matches!((two(0), two(3), two(6)), (Some(h), Some(m), Some(s)) if h < 24 && m < 60 && s < 60);
    let fraction = &rest[19..];
    clock
        && (fraction.is_empty()
            || (fraction.len() > 1
                && fraction.len() <= 10
                && fraction.starts_with('.')
                && fraction[1..].bytes().all(|c| c.is_ascii_digit())))
}

fn describe(literal: &Literal, lets: &Lets<'_>) -> String {
    match &literal.kind {
        LiteralKind::Integer(_) => "an Integer literal".to_string(),
        LiteralKind::Decimal(_) => "a Decimal literal".to_string(),
        LiteralKind::String(_) => "a String literal".to_string(),
        LiteralKind::Bool(b) => format!("`{b}`"),
        LiteralKind::None => "`none`".to_string(),
        LiteralKind::Name(name) => match lets.get(name.as_str()).and_then(|l| l.aggregate) {
            Some(aggregate) => format!("a reference to the aggregate `{aggregate}`"),
            None => format!("`{name}`"),
        },
        LiteralKind::List(_) => "a list".to_string(),
        LiteralKind::Record { name, .. } => format!("`{} {{ }}`", name.text),
        LiteralKind::Construct { ty, name, .. } => format!("`{}.{}(...)`", ty.text, name.text),
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn commands(&mut self, files: &[File<'a>]) {
        let mut first: HashMap<&str, (&str, Span)> = HashMap::new();
        for file in files {
            let Some(command) = &file.syntax.command else {
                continue;
            };
            let name = &command.name;
            let stem = file_stem(file.path);
            let required = format!("{}.command", name.text);
            if required != stem {
                self.report(crate::file_name_mismatch(
                    file.path, name.span, &name.text, stem, &required,
                ));
            }
            match first.get(name.text.as_str()) {
                Some((path, span)) => self.report(
                    Diagnostic::new(
                        Code::DuplicateDeclaration,
                        file.path,
                        name.span,
                        format!("the command `{}` is already declared in {path}", name.text),
                    )
                    .with_found(name.text.clone())
                    .with_related(*path, *span, "first declared here"),
                ),
                None => {
                    first.insert(&name.text, (file.path, name.span));
                }
            }
            self.command(file.path, command);
        }
    }

    fn command(&mut self, path: &str, command: &'a Command) {
        let mut lets: Lets<'a> = HashMap::new();
        for member in &command.members {
            self.command_member(path, command, member, &mut lets);
        }
    }

    /// The action `Aggregate.name`, beside its aggregate (SPEC.md §7.12.9).
    /// `Err(true)` when its file exists but did not give an action.
    pub(crate) fn action_of(
        &self,
        aggregate_path: &str,
        aggregate: &str,
        name: &str,
    ) -> Result<&'a Action, bool> {
        let stem = in_directory(directory(aggregate_path), &format!("{aggregate}.{name}"));
        match self.siblings.get(&stem) {
            Some(action) => Ok(action),
            None => Err(self.stems.contains(&stem)),
        }
    }

    /// The names of an aggregate's actions that `keep` accepts.
    pub(crate) fn action_names(
        &self,
        aggregate_path: &str,
        aggregate: &str,
        keep: impl Fn(&Action) -> bool,
    ) -> Vec<&'a str> {
        let prefix = in_directory(directory(aggregate_path), &format!("{aggregate}."));
        let mut names: Vec<&'a str> = self
            .siblings
            .iter()
            .filter(|(stem, action)| stem.starts_with(&prefix) && keep(action))
            .map(|(_, action)| action.name.text.as_str())
            .collect();
        names.sort_unstable();
        names
    }

    fn command_member(
        &mut self,
        path: &str,
        command: &Command,
        member: &'a CommandMember,
        lets: &mut Lets<'a>,
    ) {
        // The aggregate the member works on.
        let aggregate: Option<&'a str> = match &member.binding {
            Some(binding) => {
                let target = &member.target;
                let found = self
                    .declared
                    .get(target.text.as_str())
                    .filter(|d| d.kind == DeclKind::Aggregate)
                    .map(|d| d.decl.name.as_ref().map_or("", |n| n.text.as_str()));
                if found.is_none() && !self.unknown_ok.contains(&target.text) {
                    let aggregates: Vec<&str> = self
                        .declared
                        .iter()
                        .filter(|(_, d)| d.kind == DeclKind::Aggregate)
                        .map(|(n, _)| *n)
                        .collect();
                    let message = match self.declared.get(target.text.as_str()).map(|d| d.kind) {
                        Some(DeclKind::Entity) => format!(
                            "`{}` is an entity; a command creates aggregates",
                            target.text
                        ),
                        Some(_) => {
                            format!("`{}` is a value; a command creates aggregates", target.text)
                        }
                        None => format!("unknown aggregate `{}`", target.text),
                    };
                    self.report(
                        Diagnostic::new(Code::UnknownAggregate, path, target.span, message)
                            .with_expected("an aggregate of the program")
                            .with_found(target.text.clone())
                            .with_fix(suggestion(target, aggregates)),
                    );
                }
                match lets.get(binding.text.as_str()) {
                    Some(earlier) => {
                        let first = earlier.span;
                        self.report(
                            Diagnostic::new(
                                Code::DuplicateLet,
                                path,
                                binding.span,
                                format!("`{}` is already a let of this command", binding.text),
                            )
                            .with_found(binding.text.clone())
                            .with_related(
                                path,
                                first,
                                "first declared here",
                            ),
                        );
                    }
                    None => {
                        lets.insert(
                            &binding.text,
                            Let {
                                span: binding.span,
                                aggregate: found,
                                deleted: None,
                            },
                        );
                    }
                }
                found
            }
            None => match self.use_of(path, command, &member.target, lets) {
                Some(aggregate) => aggregate,
                None => return,
            },
        };
        let Some(aggregate) = aggregate else {
            return;
        };
        let aggregate_path = self.declared[aggregate].path;
        let creating = member.binding.is_some();
        let action = match self.action_of(aggregate_path, aggregate, &member.action.text) {
            Ok(action) => action,
            Err(true) => return,
            Err(false) => {
                let candidates = self.action_names(aggregate_path, aggregate, |a| {
                    a.private.is_none() && (a.kind == ActionKind::New) == creating
                });
                let expected = if creating {
                    format!("a constructor of `{aggregate}`")
                } else {
                    format!("a public action or a deletion of `{aggregate}`")
                };
                self.report(
                    Diagnostic::new(
                        Code::UnknownAction,
                        path,
                        member.action.span,
                        format!(
                            "`{aggregate}` has no {} `{}`",
                            if creating {
                                "constructor"
                            } else {
                                "action or deletion"
                            },
                            member.action.text
                        ),
                    )
                    .with_expected(expected)
                    .with_found(member.action.text.clone())
                    .with_fix(suggestion(&member.action, candidates)),
                );
                return;
            }
        };
        if action.private.is_some() {
            self.report(
                Diagnostic::new(
                    Code::CallsPrivateAction,
                    path,
                    member.action.span,
                    format!(
                        "`{}` is a private action; a command calls only public actions",
                        action.dotted_name()
                    ),
                )
                .with_found(member.action.text.clone()),
            );
            return;
        }
        // An `Unidentified<...>` gets its identity from a store (SPEC.md
        // §7.34.6).
        if creating && action.wrapper.is_some() {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    member.action.span,
                    format!(
                        "`{}` makes an `Unidentified<{}>`, which a store gives its identity; \
                         a command without effects has no store",
                        action.dotted_name(),
                        action.aggregate.text
                    ),
                )
                .with_found("an unidentified aggregate in a command without effects"),
            );
            return;
        }
        if (action.kind == ActionKind::New) != creating {
            let (message, expected) = if creating {
                (
                    format!(
                        "`{}` is not a constructor; `let` creates an aggregate with a constructor",
                        action.dotted_name()
                    ),
                    "a constructor",
                )
            } else {
                (
                    format!(
                        "`{}` is a constructor; it creates an aggregate: write `let x := {}(...)`",
                        action.dotted_name(),
                        action.dotted_name()
                    ),
                    "an action or a deletion",
                )
            };
            self.report(
                Diagnostic::new(Code::ActionFormMismatch, path, member.action.span, message)
                    .with_expected(expected)
                    .with_found(member.action.text.clone()),
            );
            return;
        }
        if action.params.len() != member.args.len() {
            self.report(
                Diagnostic::new(
                    Code::ArgumentCount,
                    path,
                    member.action.span,
                    format!(
                        "`{}` takes {} argument(s), {} given",
                        action.dotted_name(),
                        action.params.len(),
                        member.args.len()
                    ),
                )
                .with_expected(action.params.len().to_string())
                .with_found(member.args.len().to_string()),
            );
        } else {
            for (param, arg) in action.params.iter().zip(&member.args) {
                self.literal(path, command, arg, &param.ty, lets);
            }
            if action.kind == ActionKind::New {
                self.keys_across_lists(path, &action.params, &member.args);
            }
        }
        if action.kind == ActionKind::Delete
            && let Some(binding) = lets.get_mut(member.target.text.as_str())
        {
            binding.deleted = Some(member.span);
        }
    }

    /// A let used as a receiver or an argument. `None` when it is unknown
    /// or deleted (reported); `Some(None)` when its aggregate is unknown.
    fn use_of(
        &mut self,
        path: &str,
        command: &Command,
        name: &Name,
        lets: &Lets<'a>,
    ) -> Option<Option<&'a str>> {
        self.use_at(path, command, &name.text, name.span, lets)
    }

    fn use_at(
        &mut self,
        path: &str,
        command: &Command,
        name: &str,
        span: Span,
        lets: &Lets<'a>,
    ) -> Option<Option<&'a str>> {
        let Some(binding) = lets.get(name) else {
            if !command.has_broken_members {
                let at = Name {
                    text: name.to_string(),
                    span,
                };
                let mut candidates: Vec<&str> = lets.keys().copied().collect();
                candidates.sort_unstable();
                self.report(
                    Diagnostic::new(
                        Code::UnknownName,
                        path,
                        span,
                        format!("`{name}` is not a let of an earlier member"),
                    )
                    .with_expected("a let of an earlier member")
                    .with_found(name.to_string())
                    .with_fix(suggestion(&at, candidates)),
                );
            }
            return None;
        };
        if let Some(deleted) = binding.deleted {
            self.report(
                Diagnostic::new(
                    Code::UsedAfterDelete,
                    path,
                    span,
                    format!("`{name}` was deleted by an earlier member"),
                )
                .with_found(name.to_string())
                .with_related(path, deleted, "deleted here"),
            );
            return None;
        }
        Some(binding.aggregate)
    }

    fn mismatch(&mut self, path: &str, literal: &Literal, expected: &TypeRef, lets: &Lets<'_>) {
        let found = describe(literal, lets);
        self.report(
            Diagnostic::new(
                Code::TypeMismatch,
                path,
                literal.span,
                format!("expected `{}`, found {found}", type_text(expected)),
            )
            .with_expected(type_text(expected))
            .with_found(found),
        );
    }

    fn invalid(&mut self, path: &str, literal: &Literal, message: String) {
        self.report(Diagnostic::new(
            Code::InvalidLiteral,
            path,
            literal.span,
            message,
        ));
    }

    /// Checks a literal against a parameter's type (SPEC.md §7.16.3).
    fn literal(
        &mut self,
        path: &str,
        command: &Command,
        literal: &Literal,
        expected: &TypeRef,
        lets: &Lets<'a>,
    ) {
        let type_name = expected.name.text.as_str();
        // A refinement's rules are proved, and a command cannot prove yet
        // (SPEC.md §7.23.9).
        if self
            .declared
            .get(type_name)
            .is_some_and(|d| d.decl.refines.is_some())
        {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    literal.span,
                    format!("`{type_name}` is a refinement; a command cannot prove its rules yet"),
                )
                .with_found("refinement in a command"),
            );
            return;
        }
        let argument = || match expected.args.as_deref() {
            Some([one]) => Some(one),
            _ => None,
        };
        // A let name is resolved whatever the type.
        if let LiteralKind::Name(name) = &literal.kind {
            let Some(aggregate) = self.use_at(path, command, name, literal.span, lets) else {
                return;
            };
            if type_name == "Option"
                && let Some(inner) = argument()
            {
                return self.literal(path, command, literal, inner, lets);
            }
            let is_aggregate = self
                .declared
                .get(type_name)
                .is_some_and(|d| d.kind == DeclKind::Aggregate);
            // A reference to an aggregate that declares its identity holds
            // that identity (SPEC.md §7.33.2); a let does not give it here.
            if is_aggregate
                && aggregate == Some(type_name)
                && self.declared_identity(type_name).is_some()
            {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        literal.span,
                        format!(
                            "`{type_name}` declares its identity; a command without effects \
                             does not pass an aggregate as a reference to it yet: write the \
                             identity"
                        ),
                    )
                    .with_found("a let as a reference to an aggregate with an identity"),
                );
                return;
            }
            if (aggregate.is_some() || !is_aggregate)
                && (aggregate != Some(type_name) || expected.args.is_some())
                && self.known_type(expected)
            {
                self.mismatch(path, literal, expected, lets);
            }
            return;
        }
        // `Identity<OrderLine>` is written as a value of the entity's
        // `identity` field (SPEC.md §7.14.3).
        if type_name == "Identity"
            && let Some(entity) = argument().and_then(|e| self.line_decl(&e.name.text))
            && let Some(field) = entity.fields.iter().find(|f| f.identity.is_some())
        {
            let ty = field.ty.clone();
            return self.literal(path, command, literal, &ty, lets);
        }
        // So is the identity of an aggregate that declares one, also where
        // a reference to it is expected (SPEC.md §7.33.2).
        let keyed = match type_name {
            "Identity" => argument().and_then(|a| self.declared_identity(&a.name.text)),
            name if expected.args.is_none() => self.declared_identity(name),
            _ => None,
        };
        if let Some(field) = keyed {
            let ty = field.ty.clone();
            return self.literal(path, command, literal, &ty, lets);
        }
        match (type_name, &literal.kind) {
            ("Option", kind) => {
                let Some(inner) = argument() else { return };
                if !matches!(kind, LiteralKind::None) {
                    self.literal(path, command, literal, inner, lets);
                }
            }
            ("List", LiteralKind::List(items)) => {
                let Some(inner) = argument() else { return };
                for item in items {
                    self.literal(path, command, item, inner, lets);
                }
                if let Some(entity) = self.line_decl(&inner.name.text) {
                    self.duplicate_keys(path, entity, items);
                }
            }
            ("Int", LiteralKind::Integer(digits)) => {
                if digits.parse::<i64>().is_err() {
                    self.invalid(
                        path,
                        literal,
                        format!("`{digits}` is above the largest `Int`, 9223372036854775807"),
                    );
                }
            }
            ("Decimal", LiteralKind::Integer(_) | LiteralKind::Decimal(_))
            | ("String", LiteralKind::String(_))
            | ("Bool", LiteralKind::Bool(_)) => {}
            ("Date", LiteralKind::String(text)) => {
                if !is_date(text) {
                    self.invalid(
                        path,
                        literal,
                        format!("`{text}` is not a date; a `Date` is written `\"YYYY-MM-DD\"`"),
                    );
                }
            }
            ("Instant", LiteralKind::String(text)) => {
                if !is_instant(text) {
                    self.invalid(
                        path,
                        literal,
                        format!(
                            "`{text}` is not an instant; an `Instant` is written \
                             `\"YYYY-MM-DDThh:mm:ssZ\"`"
                        ),
                    );
                }
            }
            // An entity is made only by one of its constructors (SPEC.md
            // §7.25.1).
            (_, LiteralKind::Record { name, .. })
                if self
                    .declared
                    .get(name.text.as_str())
                    .is_some_and(|d| d.kind == DeclKind::Entity) =>
            {
                let candidates = self.constructors_of(&name.text);
                let example = candidates.first().map(String::as_str).unwrap_or("create");
                self.report(
                    Diagnostic::new(
                        Code::EntityLiteral,
                        path,
                        name.span,
                        format!(
                            "an entity is made by one of its constructors, as in `{}.{example}(...)`{}",
                            name.text,
                            if candidates.is_empty() {
                                format!(
                                    "; declare one in `{}.{example}.constructor.entia`",
                                    name.text
                                )
                            } else {
                                String::new()
                            }
                        ),
                    )
                    .with_expected(format!("a constructor of `{}`", name.text))
                    .with_found(format!("`{} {{ }}`", name.text)),
                );
            }
            (_, LiteralKind::Construct { ty, name, args })
                if ty.text == type_name
                    && self
                        .declared
                        .get(type_name)
                        .is_some_and(|d| d.kind == DeclKind::Entity) =>
            {
                let Some(constructor) = self.constructor_of(type_name, &name.text) else {
                    let candidates = self.constructors_of(type_name);
                    self.report(
                        Diagnostic::new(
                            Code::UnknownAction,
                            path,
                            name.span,
                            format!("`{type_name}` has no constructor `{}`", name.text),
                        )
                        .with_expected(format!("a constructor of `{type_name}`"))
                        .with_found(name.text.clone())
                        .with_fix(suggestion(name, candidates.iter().map(String::as_str))),
                    );
                    return;
                };
                if constructor.params.len() != args.len() {
                    self.report(
                        Diagnostic::new(
                            Code::ArgumentCount,
                            path,
                            name.span,
                            format!(
                                "`{}` takes {} argument(s), {} given",
                                constructor.dotted_name(),
                                constructor.params.len(),
                                args.len()
                            ),
                        )
                        .with_expected(constructor.params.len().to_string())
                        .with_found(args.len().to_string()),
                    );
                    return;
                }
                for (param, arg) in constructor.params.iter().zip(args) {
                    self.literal(path, command, arg, &param.ty, lets);
                }
            }
            (_, LiteralKind::Record { name, fields }) if name.text == type_name => {
                let Some(declared) = self.declared.get(type_name) else {
                    return;
                };
                if declared.kind == DeclKind::Aggregate {
                    return self.mismatch(path, literal, expected, lets);
                }
                let decl = declared.decl;
                // A value with invariants is proved where it is built, and
                // a command cannot prove yet (SPEC.md §7.19.5).
                if !decl.value_invariants.is_empty() {
                    self.report(
                        Diagnostic::new(
                            Code::NotYetSupported,
                            path,
                            name.span,
                            format!(
                                "`{}` has invariants; a command cannot build such a value yet",
                                name.text
                            ),
                        )
                        .with_found("value with invariants in a command"),
                    );
                }
                self.record(path, command, name, fields, decl, lets);
            }
            _ => {
                if self.known_type(expected) {
                    self.mismatch(path, literal, expected, lets);
                }
            }
        }
    }

    /// Whether a type resolved, so that a mismatch against it is not a
    /// cascade of an unknown type.
    fn known_type(&self, ty: &TypeRef) -> bool {
        let name = ty.name.text.as_str();
        (self.library.is_type(name) || self.declared.contains_key(name))
            && ty.args.iter().flatten().all(|a| self.known_type(a))
    }

    fn record(
        &mut self,
        path: &str,
        command: &Command,
        name: &Name,
        fields: &[(Name, Literal)],
        decl: &Decl,
        lets: &Lets<'a>,
    ) {
        let mut seen: HashMap<&str, Span> = HashMap::new();
        for (field, value) in fields {
            if let Some(first) = seen.get(field.text.as_str()) {
                self.report(
                    Diagnostic::new(
                        Code::ConflictingChange,
                        path,
                        field.span,
                        format!("the field `{}` is given twice", field.text),
                    )
                    .with_found(field.text.clone())
                    .with_related(path, *first, "first given here"),
                );
                continue;
            }
            seen.insert(&field.text, field.span);
            match decl.fields.iter().find(|f| f.name.text == field.text) {
                Some(declared) => self.literal(path, command, value, &declared.ty, lets),
                None if decl.has_broken_members => {}
                None => self.report(
                    Diagnostic::new(
                        Code::UnknownField,
                        path,
                        field.span,
                        format!("`{}` has no field `{}`", name.text, field.text),
                    )
                    .with_expected(format!("a field of `{}`", name.text))
                    .with_found(field.text.clone())
                    .with_fix(suggestion(
                        field,
                        decl.fields.iter().map(|f| f.name.text.as_str()),
                    )),
                ),
            }
        }
        let missing: Vec<&str> = decl
            .fields
            .iter()
            .map(|f| f.name.text.as_str())
            .filter(|f| !seen.contains_key(f))
            .collect();
        if !missing.is_empty() {
            self.report(
                Diagnostic::new(
                    Code::MissingField,
                    path,
                    name.span,
                    format!(
                        "`{} {{ }}` must give every field; missing: {}",
                        name.text,
                        missing.join(", ")
                    ),
                )
                .with_expected(missing.join(", ")),
            );
        }
        // An entity starts in its first states, which then carry nothing.
        let carrying: Vec<String> = decl
            .dimensions
            .iter()
            .filter_map(|d| {
                let first = d.states.first()?;
                (!first.fields.is_empty()).then(|| format!("{}.{}", d.name.text, first.name.text))
            })
            .collect();
        if !carrying.is_empty() {
            self.report(
                Diagnostic::new(
                    Code::MissingField,
                    path,
                    name.span,
                    format!(
                        "a new `{}` starts in the first state of each dimension, and `{}` \
                         carries fields that a literal cannot give yet",
                        name.text,
                        carrying.join("`, `")
                    ),
                )
                .with_expected(carrying.join(", ")),
            );
        }
    }

    /// Keys are unique within a list (SPEC.md §7.15.1, §7.16.3).
    /// The constructor `name` of the entity `entity`.
    pub(crate) fn constructor_of(&self, entity: &str, name: &str) -> Option<&'a Action> {
        let declared = self.declared.get(entity)?;
        let stem = in_directory(directory(declared.path), &format!("{entity}.{name}"));
        self.siblings
            .get(&stem)
            .copied()
            .filter(|a| a.kind == ActionKind::New)
    }

    /// The names of the constructors of `entity`, sorted.
    fn constructors_of(&self, entity: &str) -> Vec<String> {
        let Some(declared) = self.declared.get(entity) else {
            return Vec::new();
        };
        let prefix = in_directory(directory(declared.path), &format!("{entity}."));
        let mut names: Vec<String> = self
            .siblings
            .iter()
            .filter(|(stem, a)| stem.starts_with(&prefix) && a.kind == ActionKind::New)
            .map(|(_, a)| a.name.text.clone())
            .collect();
        names.sort();
        names
    }

    /// The key an entity literal sets, as text, and where: the argument its
    /// constructor sets the identity from, when that is a literal.
    fn literal_key(&self, entity: &Decl, item: &Literal) -> Option<(String, Span)> {
        let key = entity.fields.iter().find(|f| f.identity.is_some())?;
        let entity_name = entity.name.as_ref().map(|n| n.text.as_str()).unwrap_or("");
        let LiteralKind::Construct { name, args, .. } = &item.kind else {
            return None;
        };
        let c = self.constructor_of(entity_name, &name.text)?;
        let init = c.inits.iter().find(|i| i.field.text == key.name.text)?;
        let index = c
            .params
            .iter()
            .position(|p| p.name.text == init.param.text)?;
        let value = args.get(index)?;
        let text = match &value.kind {
            LiteralKind::Integer(digits) => digits.clone(),
            LiteralKind::String(text) => format!("\"{text}\""),
            _ => return None,
        };
        Some((text, value.span))
    }

    fn duplicate_keys(&mut self, path: &str, entity: &Decl, items: &[Literal]) {
        let mut seen: HashMap<String, Span> = HashMap::new();
        for item in items {
            let Some((text, span)) = self.literal_key(entity, item) else {
                continue;
            };
            match seen.get(&text) {
                Some(first) => self.report(
                    Diagnostic::new(
                        Code::DuplicateKey,
                        path,
                        span,
                        format!(
                            "two entities of this list have the key {text}; keys are unique \
                             within a list"
                        ),
                    )
                    .with_found(text.clone())
                    .with_related(path, *first, "first used here"),
                ),
                None => {
                    seen.insert(text, span);
                }
            }
        }
    }

    /// An identity is unique in its aggregate per entity type (SPEC.md
    /// §7.14.1, 2026-12-12): the list literals a constructor of an aggregate
    /// is given for its owned lists share no key between them. A key
    /// repeated within one list is `duplicate_keys`.
    fn keys_across_lists(&mut self, path: &str, params: &[Param], args: &[Literal]) {
        let mut seen: HashMap<(String, String), (usize, Span)> = HashMap::new();
        for (index, (param, arg)) in params.iter().zip(args).enumerate() {
            if param.ty.name.text != "List" {
                continue;
            }
            let Some(inner) = param.ty.args.as_ref().and_then(|a| a.first()) else {
                continue;
            };
            let Some(entity) = self.line_decl(&inner.name.text) else {
                continue;
            };
            let LiteralKind::List(items) = &arg.kind else {
                continue;
            };
            for item in items {
                let Some((text, span)) = self.literal_key(entity, item) else {
                    continue;
                };
                let slot = (inner.name.text.clone(), text.clone());
                match seen.get(&slot) {
                    Some((first_arg, first)) if *first_arg != index => self.report(
                        Diagnostic::new(
                            Code::DuplicateKey,
                            path,
                            span,
                            format!(
                                "two `{}` entities of this aggregate have the key {text}; an \
                                 identity is unique in its aggregate for each entity type",
                                inner.name.text
                            ),
                        )
                        .with_found(text.clone())
                        .with_related(path, *first, "first used here"),
                    ),
                    Some(_) => {}
                    None => {
                        seen.insert(slot, (index, span));
                    }
                }
            }
        }
    }
}
