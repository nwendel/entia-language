//! Combinations (SPEC.md §7.31): `value Employee is Person and Contact`
//! and `value Period refines Start and End { invariants { ... } }`. A
//! combination has the fields of all its sides; this module gives each
//! combination of a program those fields before anything else is checked,
//! so that the checker, Core and the run form see an ordinary value with
//! fields. A side without fields (`String`, or a refinement of one)
//! becomes the field `value`.

use crate::File;
use crate::names::{Names, declares, is_library_function};
use crate::standard::IDENTIFY;
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Decl, DeclKind, Dimension, Field, Name, SourceFile, TypeRef};
use std::collections::{HashMap, HashSet};

/// The built-in types without fields that can be a side.
pub(crate) const BUILT_IN: [&str; 6] = ["Bool", "Int", "Decimal", "String", "Date", "Instant"];

/// The name of the field a side without fields becomes (SPEC.md §7.31.2).
pub(crate) const VALUE_FIELD: &str = "value";

/// The files of a program with every combination given its fields and every
/// command a `let` for each of its steps (`steps`): a copy of each file that
/// changes, and what is wrong with the combinations.
pub(crate) struct Expanded {
    syntax: Vec<Option<SourceFile>>,
    pub(crate) out: Vec<Diagnostic>,
}

impl Expanded {
    /// The files, each combination with its fields.
    pub(crate) fn files<'x>(&'x self, files: &[File<'x>]) -> Vec<File<'x>> {
        files
            .iter()
            .zip(&self.syntax)
            .map(|(file, expanded)| File {
                path: file.path,
                syntax: expanded.as_ref().unwrap_or(file.syntax),
            })
            .collect()
    }
}

/// What a side gives a combination.
enum Side {
    /// No fields: it becomes the field `value`.
    Plain,
    /// These fields.
    Fields(Vec<Field>),
    /// It cannot be a side, for this reason.
    Invalid(String),
    /// It is not declared (reported where the checker checks the type), or
    /// it is part of a cycle (reported as `E0208`).
    Unknown,
}

struct Expander<'f> {
    values: HashMap<&'f str, (&'f str, &'f Decl)>,
    /// The fields of each combination, once worked out; `None` while it is
    /// being worked out (a cycle) or when it is broken.
    done: HashMap<&'f str, Option<Vec<Field>>>,
    out: Vec<Diagnostic>,
}

/// Gives every combination of the program its fields (SPEC.md §7.31.2).
/// A file that was expanded already stays as it is.
pub(crate) fn expand(files: &[File<'_>]) -> Expanded {
    let mut values = HashMap::new();
    for file in files {
        if let Some(decl) = &file.syntax.decl
            && let Some(name) = &decl.name
        {
            values
                .entry(name.text.as_str())
                .or_insert((file.path, decl));
        }
    }
    let mut expander = Expander {
        values,
        done: HashMap::new(),
        out: Vec::new(),
    };
    let commands: HashSet<&str> = (files.iter())
        .filter_map(|file| Some(file.syntax.command.as_ref()?.name.text.as_str()))
        .collect();
    // One with the name of a function of a library is meant where the file does
    // not see that function (SPEC.md §7.52.3).
    let names = (declares(files, IDENTIFY)
        || commands.iter().any(|name| is_library_function(name)))
    .then(|| Names::new(files.iter().copied()));
    let syntax = files
        .iter()
        .map(|file| {
            if let Some(command) = &file.syntax.command {
                let command = match &names {
                    Some(names) => {
                        let mut meant = commands.clone();
                        meant.retain(|name| names.is_command(file.path, name));
                        let identifies = names.means_library(file.path, IDENTIFY);
                        crate::steps::named(command, &meant, identifies)?
                    }
                    None => crate::steps::named(command, &commands, true)?,
                };
                let mut syntax = file.syntax.clone();
                syntax.command = Some(command);
                return Some(syntax);
            }
            let decl = file.syntax.decl.as_ref()?;
            let name = decl.name.as_ref()?;
            if let Some(syntax) = dimensions(&expander.values, file) {
                return Some(syntax);
            }
            if decl.kind != DeclKind::Value || decl.sides.is_empty() || decl.expanded {
                return None;
            }
            // The first declaration of a name is the one that counts.
            if expander.values.get(name.text.as_str())?.0 != file.path {
                return None;
            }
            let fields = expander.combination(&name.text, true);
            let mut syntax = file.syntax.clone();
            let expanded = syntax.decl.as_mut().expect("a declaration");
            expanded.expanded = true;
            match fields {
                Some(fields) => expanded.fields = fields,
                None => {
                    expanded.fields = Vec::new();
                    expanded.has_broken_members = true;
                }
            }
            Some(syntax)
        })
        .collect();
    Expanded {
        syntax,
        out: expander.out,
    }
}

/// A copy of `file`, an aggregate or an entity, whose fields typed by a
/// `state` declaration are its state dimensions (SPEC.md §7.1), in the order
/// written; `None` when it has none. Anywhere else such a type is the type of
/// a value (SPEC.md §7.1.3).
fn dimensions(declared: &HashMap<&str, (&str, &Decl)>, file: &File<'_>) -> Option<SourceFile> {
    let decl = file.syntax.decl.as_ref()?;
    if !matches!(decl.kind, DeclKind::Aggregate | DeclKind::Entity) {
        return None;
    }
    let state_of = |f: &Field| {
        f.ty.args
            .is_none()
            .then(|| declared.get(f.ty.name.text.as_str()))
            .flatten()
            .filter(|(_, d)| d.kind == DeclKind::State)
    };
    if !decl.fields.iter().any(|f| state_of(f).is_some()) {
        return None;
    }
    let mut syntax = file.syntax.clone();
    let copy = syntax.decl.as_mut().expect("a declaration");
    let mut dimensions = Vec::new();
    copy.fields.retain(|f| match state_of(f) {
        Some((path, state)) => {
            let mut dimension = state.dimensions.first().cloned().unwrap_or(Dimension {
                name: f.name.clone(),
                states: Vec::new(),
                has_broken_states: true,
                from: None,
                transitions: None,
            });
            dimension.name = f.name.clone();
            dimension.from = Some(path.to_string());
            dimensions.push(dimension);
            false
        }
        None => true,
    });
    dimensions.append(&mut copy.dimensions);
    copy.dimensions = dimensions;
    Some(syntax)
}

impl<'f> Expander<'f> {
    /// The fields of the combination `name`; `None` when it is broken.
    /// `report`: this is the combination's own check, which reports what
    /// is wrong with it (its use as a side does not report it again).
    fn combination(&mut self, name: &'f str, report: bool) -> Option<Vec<Field>> {
        if !report && let Some(done) = self.done.get(name) {
            return done.clone();
        }
        let (path, decl) = *self.values.get(name)?;
        self.done.insert(name, None);
        let mut out = Vec::new();
        let invalid = |span: Span, message: String| {
            Diagnostic::new(Code::InvalidCombination, path, span, message)
                .with_found(name.to_string())
        };
        let mut broken = decl.has_broken_members && !decl.expanded;
        if !decl.sides_refine
            && let Some(body) = decl.body
        {
            let sides = decl
                .sides
                .iter()
                .map(|s| s.name.text.as_str())
                .collect::<Vec<_>>()
                .join(" and ");
            out.push(invalid(
                body,
                format!(
                    "`{name} is {sides}` has no body; to add rules, write `value {name} refines \
                     {sides} {{ invariants {{ ... }} }}`; for more fields, combine one more value"
                ),
            ));
        }
        if !decl.expanded {
            for field in &decl.fields {
                out.push(invalid(
                    field.name.span,
                    format!(
                        "`{name}` has the fields of {} and none of its own; for more fields, \
                         combine one more value",
                        sides_text(&decl.sides)
                    ),
                ));
            }
        }
        let mut fields: Vec<Field> = Vec::new();
        let mut owner: Vec<&str> = Vec::new();
        let mut plain: Option<&Name> = None;
        let mut seen: Vec<&str> = Vec::new();
        for side in &decl.sides {
            let text = side.name.text.as_str();
            if seen.contains(&text) {
                out.push(invalid(
                    side.name.span,
                    format!("`{text}` is a side of `{name}` already"),
                ));
                broken = true;
                continue;
            }
            seen.push(text);
            let given = match self.side(side) {
                Side::Plain => {
                    if let Some(first) = plain {
                        out.push(invalid(
                            side.name.span,
                            format!(
                                "`{name}` has two sides without fields, `{}` and `{text}`; at \
                                 most one side is a type without fields, every other side is a \
                                 value with fields",
                                first.text
                            ),
                        ));
                        broken = true;
                        continue;
                    }
                    plain = Some(&side.name);
                    vec![Field {
                        name: Name {
                            text: VALUE_FIELD.to_string(),
                            span: side.name.span,
                        },
                        ty: side.clone(),
                        identity: None,
                        generated: None,
                    }]
                }
                Side::Fields(given) => given,
                Side::Invalid(reason) => {
                    out.push(
                        invalid(
                            side.name.span,
                            format!(
                                "`{text}` is {reason}; a side of a combination is a value: one \
                                 with fields, or a type without fields such as `String`"
                            ),
                        )
                        .with_expected("a value"),
                    );
                    broken = true;
                    continue;
                }
                Side::Unknown => {
                    broken = true;
                    continue;
                }
            };
            for field in given {
                if let Some(index) = fields.iter().position(|f| f.name.text == field.name.text) {
                    out.push(invalid(
                        side.name.span,
                        format!(
                            "`{}` and `{text}` both have the field `{}`; the sides of a \
                             combination have different fields",
                            owner[index], field.name.text
                        ),
                    ));
                    broken = true;
                    continue;
                }
                fields.push(field);
                owner.push(text);
            }
        }
        if report {
            self.out.extend(out);
        }
        let fields = (!broken).then_some(fields);
        self.done.insert(name, fields.clone());
        fields
    }

    /// What `side` gives a combination.
    fn side(&mut self, side: &TypeRef) -> Side {
        let text = side.name.text.as_str();
        if side.args.is_some() {
            return Side::Invalid("a type that takes types".to_string());
        }
        if BUILT_IN.contains(&text) {
            return Side::Plain;
        }
        if matches!(text, "List" | "Option" | "Identity") {
            return Side::Invalid("a type that takes types".to_string());
        }
        let Some(&(_, decl)) = self.values.get(text) else {
            return Side::Unknown;
        };
        match decl.kind {
            DeclKind::Value => {}
            DeclKind::Shape => return Side::Invalid("a shape".to_string()),
            DeclKind::Entity => return Side::Invalid("an entity".to_string()),
            DeclKind::Aggregate => return Side::Invalid("an aggregate".to_string()),
            DeclKind::State => return Side::Invalid("a state".to_string()),
        }
        if !decl.cases.is_empty() {
            return Side::Invalid("a choice".to_string());
        }
        if !decl.sides.is_empty() {
            let Some(name) = &decl.name else {
                return Side::Unknown;
            };
            return match self.combination(&name.text, false) {
                Some(fields) => Side::Fields(fields),
                None => Side::Unknown,
            };
        }
        if decl.refines.is_some() {
            // A refinement of a built-in type is a side without fields.
            let mut seen = vec![text];
            let mut next = decl;
            while let Some(base) = &next.refines {
                let base = base.name.text.as_str();
                if BUILT_IN.contains(&base) {
                    return Side::Plain;
                }
                if seen.contains(&base) {
                    return Side::Unknown;
                }
                seen.push(base);
                match self.values.get(base) {
                    Some(&(_, decl)) if decl.kind == DeclKind::Value => next = decl,
                    _ => return Side::Unknown,
                }
            }
            return Side::Invalid(
                "a refinement of a value with fields, which cannot be a side yet; combine the \
                 value it refines and state the rules in `refines ... and ... { invariants }`"
                    .to_string(),
            );
        }
        Side::Fields(decl.fields.clone())
    }
}

/// `Person and Contact`.
pub(crate) fn sides_text(sides: &[TypeRef]) -> String {
    sides
        .iter()
        .map(|s| format!("`{}`", s.name.text))
        .collect::<Vec<_>>()
        .join(" and ")
}
