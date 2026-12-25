//! What every command is checked for besides its body (SPEC.md §7.16):
//! its file's name and that no other command has its name; and finding
//! the actions and constructors a command calls.

use crate::actions::{directory, in_directory};
use crate::{Checker, File, file_stem};
use entia_diagnostics::{Code, Diagnostic, Span, written};
use entia_syntax::ast::{Action, ActionKind};
use std::collections::HashMap;

/// What the file of the action `name` of `owner` is called, up to its concept:
/// `Order.confirm`.
pub(crate) fn action_stem(owner: &str, name: &str) -> String {
    format!("{}.{name}", written(owner))
}

impl<'a> Checker<'a> {
    /// Every command's file name, and that its name is its own.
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
        let stem = in_directory(directory(aggregate_path), &action_stem(aggregate, name));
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
        let prefix = in_directory(directory(aggregate_path), &action_stem(aggregate, ""));
        let mut names: Vec<&'a str> = self
            .siblings
            .iter()
            .filter(|(stem, action)| stem.starts_with(&prefix) && keep(action))
            .map(|(_, action)| action.name.text.as_str())
            .collect();
        names.sort_unstable();
        names
    }

    /// The names of the constructors of `entity`, sorted.
    pub(crate) fn constructors_of(&self, entity: &str) -> Vec<String> {
        let Some(declared) = self.declared.get(entity) else {
            return Vec::new();
        };
        let prefix = in_directory(directory(declared.path), &action_stem(entity, ""));
        let mut names: Vec<String> = self
            .siblings
            .iter()
            .filter(|(stem, a)| stem.starts_with(&prefix) && a.kind == ActionKind::New)
            .map(|(_, a)| a.name.text.clone())
            .collect();
        names.sort();
        names
    }
}
