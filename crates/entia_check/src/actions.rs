//! Actions (SPEC.md §7.12): the file checks of §7.12.9 and the parameters
//! (§7.12.1). Their bodies are checked as every body is (`functions`).

use crate::{Checker, File, Seen, suggestion};
use entia_diagnostics::{Code, Diagnostic};
use entia_syntax::ast::{Action, ActionKind, Decl, DeclKind, TypeRef, action_concept};

/// The directory part of a `/`-separated path ("" at the top level).
pub(crate) fn directory(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

pub(crate) fn in_directory(dir: &str, file: &str) -> String {
    if dir.is_empty() {
        file.to_string()
    } else {
        format!("{dir}/{file}")
    }
}

fn capitalize(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().map_or_else(String::new, |first| {
        first.to_uppercase().chain(chars).collect()
    })
}

pub(crate) fn type_text(t: &TypeRef) -> String {
    match &t.args {
        None => t.name.text.clone(),
        Some(args) => format!(
            "{}<{}>",
            t.name.text,
            args.iter().map(type_text).collect::<Vec<_>>().join(", ")
        ),
    }
}

impl<'a> Checker<'a> {
    // ---- action files (SPEC.md §7.12.9) --------------------------------

    /// The actions by their file's stem, as `actions` gathers them, without
    /// checking anything: for the typed form of an accepted program.
    pub(crate) fn collect_siblings(&mut self, files: &[File<'a>]) {
        for file in files {
            let stem = file.path.strip_suffix(".entia").unwrap_or(file.path);
            let stem = [".action", ".constructor", ".deletion"]
                .iter()
                .find_map(|c| stem.strip_suffix(c))
                .unwrap_or(stem);
            self.stems.insert(stem.to_string());
            if let Some(action) = &file.syntax.action {
                self.siblings.entry(stem.to_string()).or_insert(action);
            }
        }
    }

    pub(crate) fn actions(&mut self, files: &[File<'a>]) {
        for file in files {
            // Kept without the concept: `sales/Order.confirm` for
            // `Order.confirm.action`, `Order.create.constructor` and
            // `Order.purge.deletion` alike; the three share one set of names
            // per aggregate (SPEC.md §7.25).
            let stem = file.path.strip_suffix(".entia").unwrap_or(file.path);
            let stem = [".action", ".constructor", ".deletion"]
                .iter()
                .find_map(|c| stem.strip_suffix(c))
                .unwrap_or(stem);
            self.stems.insert(stem.to_string());
            if let Some(action) = &file.syntax.action
                && crate::file_stem(file.path)
                    == format!("{}.{}", action.dotted_name(), action_concept(action.kind))
            {
                if let Some(first) = self.siblings.get(stem) {
                    self.report(
                        Diagnostic::new(
                            Code::DuplicateDeclaration,
                            file.path,
                            action.dotted,
                            format!(
                                "`{}` is declared twice: an aggregate's actions, \
                                 constructors and deletions share one set of names",
                                action.dotted_name()
                            ),
                        )
                        .with_found(action.dotted_name())
                        .with_related(
                            format!("{stem}.{}.entia", action_concept(first.kind)),
                            first.dotted,
                            "first declared here",
                        ),
                    );
                    continue;
                }
                self.siblings.insert(stem.to_string(), action);
            }
        }
        for file in files {
            if let Some(action) = &file.syntax.action
                && !self.action(file.path, action)
            {
                self.misplaced.insert(file.path);
            }
        }
    }

    /// Checks an action's file and parameters. Returns `false` when a file
    /// check failed (the body is then not checked).
    fn action(&mut self, path: &str, action: &Action) -> bool {
        let dotted = action.dotted_name();
        let stem = crate::file_stem(path);
        let concept = action_concept(action.kind);
        let required = format!("{dotted}.{concept}");
        if stem != required {
            self.report(crate::file_name_mismatch(
                path,
                action.dotted,
                &dotted,
                stem,
                &required,
            ));
            return false;
        }
        let aggregate = &action.aggregate;
        // An entity has constructors and deletions, but no actions: it
        // changes through its aggregate's (SPEC.md §7.25).
        let declared = self
            .declared
            .get(aggregate.text.as_str())
            .filter(|d| {
                d.kind == DeclKind::Aggregate
                    || d.kind == DeclKind::Entity && action.kind != ActionKind::Change
            })
            .map(|d| (d.path, d.decl));
        let Some((aggregate_path, decl)) = declared else {
            if self.unknown_ok.contains(&aggregate.text) {
                return false;
            }
            let aggregates: Vec<&str> = self
                .declared
                .iter()
                .filter(|(_, d)| d.kind == DeclKind::Aggregate)
                .map(|(n, _)| *n)
                .collect();
            let other = self.declared.get(aggregate.text.as_str()).map(|d| d.kind);
            let message = if let Some(kind) = other {
                format!(
                    "`{}` is {}; only aggregates have actions",
                    aggregate.text,
                    if kind == DeclKind::Entity {
                        "an entity (write the action on its aggregate)"
                    } else {
                        "a value"
                    }
                )
            } else {
                format!("unknown aggregate `{}`", aggregate.text)
            };
            self.report(
                Diagnostic::new(Code::UnknownAggregate, path, aggregate.span, message)
                    .with_expected("an aggregate of the program")
                    .with_found(aggregate.text.clone())
                    .with_fix(suggestion(aggregate, aggregates)),
            );
            return false;
        };
        if directory(aggregate_path) != directory(path) {
            let required = in_directory(
                directory(aggregate_path),
                &format!("{dotted}.{concept}.entia"),
            );
            self.report(
                Diagnostic::new(
                    Code::ActionNotBesideAggregate,
                    path,
                    aggregate.span,
                    format!(
                        "a {concept}'s file sits next to its aggregate's file; move this one to `{required}`"
                    ),
                )
                .with_expected(required)
                .with_found(path.to_string())
                .with_related(
                    aggregate_path,
                    decl.name.as_ref().map(|n| n.span).unwrap_or(aggregate.span),
                    "the aggregate is declared here",
                ),
            );
            return false;
        }
        self.action_params(path, aggregate_path, action, decl);
        // Nothing of the aggregate itself deletes it (SPEC.md §7.25.6).
        if let Some(marker) = action.private
            && action.kind == ActionKind::Delete
        {
            self.report(
                Diagnostic::new(
                    Code::ActionFormMismatch,
                    path,
                    marker,
                    format!(
                        "a deletion is never private: `{dotted}` is called from outside `{}`, \
                         which does not delete itself; a rule that several deletions have is a \
                         function they call",
                        aggregate.text
                    ),
                )
                .with_expected(format!("deletion {dotted}"))
                .with_found("private deletion"),
            );
        }
        true
    }

    fn action_params(&mut self, path: &str, aggregate_path: &str, action: &Action, decl: &Decl) {
        // Parameters (§7.12.1).
        let mut seen = Seen::new();
        for param in &action.params {
            if let Some(first) = seen.add(&param.name) {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateParameter,
                        path,
                        param.name.span,
                        format!("parameter `{}` is declared twice", param.name.text),
                    )
                    .with_found(param.name.text.clone())
                    .with_related(path, first, "first declared here"),
                );
            }
            self.type_ref(path, &param.ty);
            self.line_type_use(path, &param.ty, true, true, false);
            self.aggregate_type_use(path, &param.ty, false);
            self.kept_outside(path, &param.ty, "a parameter of an action or a constructor");
            // An action reads and changes the fields and dimensions of its
            // aggregate by their bare names, so a parameter may not have
            // one of those names (SPEC.md §7.12.1).
            let clash = decl
                .fields
                .iter()
                .map(|f| (&f.name, "field"))
                .chain(decl.dimensions.iter().map(|d| (&d.name, "state dimension")))
                .find(|(name, _)| name.text == param.name.text);
            if action.kind == ActionKind::Change
                && let Some((name, what)) = clash
            {
                self.report(
                    Diagnostic::new(
                        Code::ParameterNamesField,
                        path,
                        param.name.span,
                        format!(
                            "parameter `{}` has the name of a {what} of `{}`; give it another \
                             name, such as `new{}`",
                            param.name.text,
                            action.aggregate.text,
                            capitalize(&param.name.text)
                        ),
                    )
                    .with_found(param.name.text.clone())
                    .with_related(
                        aggregate_path,
                        name.span,
                        format!("the {what} is declared here"),
                    ),
                );
            }
        }
    }
}
