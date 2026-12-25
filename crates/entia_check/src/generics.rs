//! Values with type parameters (SPEC.md §7.49): `value Counted<Key:
//! Value> { key: Key  count: Int }`. Each list of types a program uses
//! such a value with becomes a value of its own, `Counted<String>`,
//! declared as if it had been written with those types, before anything
//! else is checked: the checker, Core, the run form, the proofs and the
//! Lean executor see an ordinary value with fields.
//!
//! Which lists of types are used is only known once the program is typed
//! (a generic function makes `Counted<Key>` a `Counted<String>` in its
//! use with `String`), so the checker is run until it asks for no value
//! that is not declared yet.

use crate::File;
use entia_diagnostics::{Code, Diagnostic};
use entia_syntax::ast::{Decl, DeclKind, Name, SourceFile, TypeRef};
use std::collections::BTreeMap;

/// The most values one program makes from values with type parameters
/// (SPEC.md §7.49.6).
pub(crate) const MOST: usize = 1000;

/// What a report finds of a value with type parameters that would make ever
/// bigger types: too many uses, or itself with other types.
pub(crate) const GROWS: &str = "more than 1000 uses of a generic value";
pub(crate) const GROWS_HERE: &str = "value that holds itself with other types";

/// The most types inside one another in a type a value is made for.
const DEEPEST: usize = 32;

fn depth(t: &TypeRef) -> usize {
    1 + t.args.iter().flatten().map(depth).max().unwrap_or(0)
}

/// `Counted<List<Int>>`: a written type as text, the name of the value
/// made for it.
pub(crate) fn type_text(t: &TypeRef) -> String {
    match t.args.as_deref() {
        None => t.name.text.clone(),
        Some([params @ .., result]) if t.name.text == "function" => format!(
            "function({}): {}",
            params.iter().map(type_text).collect::<Vec<_>>().join(", "),
            type_text(result)
        ),
        Some(args) => instance_name(&t.name.text, args),
    }
}

/// The name of the value made from `generic` for these types.
pub(crate) fn instance_name(generic: &str, args: &[TypeRef]) -> String {
    format!(
        "{generic}<{}>",
        args.iter().map(type_text).collect::<Vec<_>>().join(", ")
    )
}

/// `t` with each type parameter in `bound` replaced by its type, at the
/// place of the type parameter.
pub(crate) fn substitute(t: &TypeRef, bound: &[(&str, &TypeRef)]) -> TypeRef {
    if t.args.is_none()
        && let Some((_, by)) = bound.iter().find(|(name, _)| *name == t.name.text)
    {
        return at(by, t.name.span);
    }
    TypeRef {
        name: t.name.clone(),
        args: t
            .args
            .as_ref()
            .map(|args| args.iter().map(|a| substitute(a, bound)).collect()),
    }
}

/// `t` with every name at `span`.
fn at(t: &TypeRef, span: entia_diagnostics::Span) -> TypeRef {
    TypeRef {
        name: Name {
            text: t.name.text.clone(),
            span,
        },
        args: t
            .args
            .as_ref()
            .map(|args| args.iter().map(|a| at(a, span)).collect()),
    }
}

/// The value `generic` declares, for the types `args` (SPEC.md §7.49.6):
/// named `Counted<String>`, its fields with those types.
pub(crate) fn instantiate(generic: &Decl, args: &[TypeRef]) -> Decl {
    let bound: Vec<(&str, &TypeRef)> = generic
        .type_parameters
        .iter()
        .map(|p| p.name.text.as_str())
        .zip(args)
        .collect();
    let mut decl = generic.clone();
    let name = decl.name.as_mut().expect("a declared value has a name");
    decl.instance_of = Some(name.text.clone());
    decl.instance_args = args.to_vec();
    name.text = instance_name(&name.text, args);
    decl.type_parameters = Vec::new();
    for field in &mut decl.fields {
        field.ty = substitute(&field.ty, &bound);
    }
    decl
}

/// The values the states of a `state` are where one is a value of its own
/// (SPEC.md §7.1.3): `OrderStatus.Held` with the fields of `Held`.
fn of_states(state: &Decl) -> Vec<Decl> {
    let own = state.name.as_ref().expect("a declared state has a name");
    let states = state.dimensions.iter().flat_map(|d| &d.states);
    states
        .map(|s| {
            let mut decl = state.clone();
            decl.kind = DeclKind::Value;
            decl.instance_of = Some(own.text.clone());
            decl.name = Some(Name {
                text: state_value(&own.text, &s.name.text),
                span: own.span,
            });
            decl.dimensions = Vec::new();
            decl.fields = s.fields.clone();
            decl
        })
        .collect()
}

/// The name of the value that `state` of the declared state `of` is.
pub(crate) fn state_value(of: &str, state: &str) -> String {
    format!("{of}.{state}")
}

/// A value the checker asked for and did not find: `generic` for the
/// types `args`, or the values of a `state` (without types). `stand_in` when
/// a type parameter of the function or value being checked for every type is
/// among them (`Counted<Key>`): such a value is known to the checker only.
#[derive(Debug, Clone)]
pub(crate) struct Request {
    pub(crate) generic: String,
    pub(crate) args: Vec<TypeRef>,
    pub(crate) stand_in: bool,
}

/// Whether a file declares a value with type parameters.
pub(crate) fn generic<'f>(file: &File<'f>) -> Option<&'f Decl> {
    file.syntax
        .decl
        .as_ref()
        .filter(|d| d.kind == DeclKind::Value && !d.type_parameters.is_empty())
}

/// The files of a program with a value of its own for each list of types
/// it uses a value with type parameters with, each after the file of that
/// value; and the values made with a type parameter among their types,
/// which only the checker sees.
#[derive(Default)]
pub(crate) struct Expanded {
    /// The made values, by the index of the file they follow.
    made: Vec<(usize, SourceFile)>,
    pub(crate) stand_ins: Vec<(String, Decl)>,
    pub(crate) out: Vec<Diagnostic>,
}

impl Expanded {
    /// Whether any value was made.
    pub(crate) fn made_any(&self) -> bool {
        !self.made.is_empty() || !self.stand_ins.is_empty()
    }

    /// The files, each value with type parameters followed by the values
    /// made from it.
    pub(crate) fn files<'x>(&'x self, files: &[File<'x>]) -> Vec<File<'x>> {
        let mut out = Vec::with_capacity(files.len() + self.made.len());
        for (index, file) in files.iter().enumerate() {
            out.push(File {
                path: file.path,
                syntax: file.syntax,
            });
            out.extend(
                self.made
                    .iter()
                    .filter(|(after, _)| *after == index)
                    .map(|(_, syntax)| File {
                        path: file.path,
                        syntax,
                    }),
            );
        }
        out
    }
}

/// Makes the values the program uses (SPEC.md §7.49.6): `discover` checks
/// the files it is given with these stand-ins and says which values it
/// asked for and did not find.
pub(crate) fn expand(
    files: &[File<'_>],
    discover: impl Fn(&[File<'_>], &[(String, Decl)]) -> Vec<Request>,
) -> Expanded {
    let generics: BTreeMap<&str, (usize, &Decl)> = files
        .iter()
        .enumerate()
        .filter_map(|(index, file)| {
            let state = (file.syntax.decl.as_ref()).filter(|d| d.kind == DeclKind::State);
            if let Some(state) = state {
                return Some((state.name.as_ref()?.text.as_str(), (index, state)));
            }
            let decl = generic(file)?;
            // One that would make ever bigger types of itself is reported
            // where it is declared, and nothing is made from it.
            let own = decl.name.as_ref()?.text.as_str();
            if decl
                .fields
                .iter()
                .any(|f| other_types_of(&f.ty, own, &decl.type_parameters).is_some())
            {
                return None;
            }
            Some((decl.name.as_ref()?.text.as_str(), (index, decl)))
        })
        .collect();
    let mut expanded = Expanded::default();
    if generics.is_empty() {
        return expanded;
    }
    let mut made: BTreeMap<String, ()> = BTreeMap::new();
    loop {
        let requests = {
            let files = expanded.files(files);
            discover(&files, &expanded.stand_ins)
        };
        let mut new = false;
        for request in requests {
            let Some(&(index, generic)) = generics.get(request.generic.as_str()) else {
                continue;
            };
            if request.args.len() != generic.type_parameters.len() {
                continue;
            }
            let name = instance_name(&request.generic, &request.args);
            if made.contains_key(&name) {
                continue;
            }
            let deep = request.args.iter().any(|a| depth(a) > DEEPEST);
            if made.len() >= MOST || deep {
                let span = generic.name.as_ref().expect("named").span;
                let message = match deep {
                    true => format!(
                        "`{}` would be made for a type with more than {DEEPEST} types inside one \
                         another; values with type parameters that hold each other with ever \
                         bigger types do this",
                        request.generic
                    ),
                    false => format!(
                        "the program uses values with type parameters with more than {MOST} \
                         different lists of types"
                    ),
                };
                expanded.out.push(
                    Diagnostic::new(Code::NotYetSupported, files[index].path, span, message)
                        .with_found(GROWS),
                );
                return expanded;
            }
            made.insert(name, ());
            new = true;
            let decls = match generic.kind {
                DeclKind::State => of_states(generic),
                _ => vec![instantiate(generic, &request.args)],
            };
            for decl in decls {
                match request.stand_in {
                    true => expanded
                        .stand_ins
                        .push((files[index].path.to_string(), decl)),
                    false => {
                        let mut syntax: SourceFile = files[index].syntax.clone();
                        syntax.decl = Some(decl);
                        expanded.made.push((index, syntax))
                    }
                }
            }
        }
        if !new {
            return expanded;
        }
    }
}

/// Where `ty` names the value `own` with other types than its type
/// parameters, in order.
pub(crate) fn other_types_of(
    ty: &TypeRef,
    own: &str,
    type_parameters: &[entia_syntax::ast::TypeParameter],
) -> Option<entia_diagnostics::Span> {
    if ty.name.text == own
        && let Some(args) = &ty.args
    {
        let same = args.len() == type_parameters.len()
            && args
                .iter()
                .zip(type_parameters)
                .all(|(a, p)| a.args.is_none() && a.name.text == p.name.text);
        if !same {
            return Some(ty.name.span);
        }
    }
    ty.args
        .iter()
        .flatten()
        .find_map(|a| other_types_of(a, own, type_parameters))
}
