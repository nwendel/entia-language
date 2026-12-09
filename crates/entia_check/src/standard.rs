//! The standard library (SPEC.md §7.21): the files of `standard/`, built
//! into the compiler, and what the compiler provides for each `intrinsic`
//! declaration in them. The two are kept the same: [`load`] reports every
//! difference, and a test fails when there is one.

use crate::core::Ty;
use crate::file_stem;
use entia_syntax::ast::{DeclKind, TypeRef};
use std::sync::OnceLock;

macro_rules! file {
    ($name:literal) => {
        (
            concat!("standard/", $name),
            include_str!(concat!("../../../standard/", $name)),
        )
    };
}

/// Every file of the standard library, in path order: its path and its
/// text.
pub const FILES: [(&str, &str); 31] = [
    file!("Bool.and.Bool.entia"),
    file!("Bool.entia"),
    file!("Bool.implies.Bool.entia"),
    file!("Bool.or.Bool.entia"),
    file!("Date.entia"),
    file!("Decimal.atLeast.Decimal.entia"),
    file!("Decimal.atMost.Decimal.entia"),
    file!("Decimal.entia"),
    file!("Decimal.greater.Decimal.entia"),
    file!("Decimal.less.Decimal.entia"),
    file!("Decimal.minus.Decimal.entia"),
    file!("Decimal.plus.Decimal.entia"),
    file!("Decimal.times.Decimal.entia"),
    file!("Instant.entia"),
    file!("Int.atLeast.Int.entia"),
    file!("Int.atMost.Int.entia"),
    file!("Int.entia"),
    file!("Int.greater.Int.entia"),
    file!("Int.less.Int.entia"),
    file!("Int.minus.Int.entia"),
    file!("Int.plus.Int.entia"),
    file!("Int.times.Int.entia"),
    file!("Item.equal.Item.entia"),
    file!("Item.notEqual.Item.entia"),
    file!("List.entia"),
    file!("Option.entia"),
    file!("String.entia"),
    file!("length.entia"),
    file!("minus.Decimal.entia"),
    file!("minus.Int.entia"),
    file!("not.Bool.entia"),
];

/// The built-in types an `intrinsic value` can declare (SPEC.md §5.1).
/// `List` and `Option` take a type argument and are declared once
/// stand-in types exist.
const TYPES: [(&str, Ty); 6] = [
    ("Bool", Ty::Bool),
    ("Int", Ty::Int),
    ("Decimal", Ty::Decimal),
    ("String", Ty::String),
    ("Date", Ty::Date),
    ("Instant", Ty::Instant),
];

/// A declaration of the standard library.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Declaration {
    pub path: &'static str,
    /// The declared name: that of the file, without `.entia`.
    pub name: String,
    pub kind: Kind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    Type,
    /// A type that takes one type: `List`, `Option`.
    TypeOf,
    Operator {
        symbol: String,
        params: Vec<Ty>,
        result: Ty,
    },
    /// `=` or `<>`: for every value type.
    OperatorOfValues {
        symbol: String,
        /// Written in Entia, not provided by the compiler.
        body: bool,
    },
    Function {
        params: Vec<Ty>,
        result: Ty,
    },
}

/// The standard library as the compiler read it.
#[derive(Debug, Default)]
pub struct Standard {
    pub declarations: Vec<Declaration>,
    /// Where the files and the compiler differ; empty in a build that
    /// passed its tests.
    pub problems: Vec<String>,
}

impl Standard {
    /// The declaration with this name, if the standard library has one.
    pub fn get(&self, name: &str) -> Option<&Declaration> {
        self.declarations.iter().find(|d| d.name == name)
    }
}

/// The operators the compiler provides (SPEC.md §7.17.3, §7.17.5), by the
/// name of their file (§7.20.2), with their parameter and result types.
fn provided_operators() -> Vec<(String, &'static str, Vec<Ty>, Ty)> {
    let mut out = Vec::new();
    for (name, ty) in [("Int", Ty::Int), ("Decimal", Ty::Decimal)] {
        for (word, symbol) in [("plus", "+"), ("minus", "-"), ("times", "*")] {
            out.push((
                format!("{name}.{word}.{name}"),
                symbol,
                vec![ty.clone(), ty.clone()],
                ty.clone(),
            ));
        }
        out.push((format!("minus.{name}"), "-", vec![ty.clone()], ty.clone()));
        for (word, symbol) in [
            ("less", "<"),
            ("atMost", "<="),
            ("greater", ">"),
            ("atLeast", ">="),
        ] {
            out.push((
                format!("{name}.{word}.{name}"),
                symbol,
                vec![ty.clone(), ty.clone()],
                Ty::Bool,
            ));
        }
    }
    out.push(("not.Bool".to_string(), "not", vec![Ty::Bool], Ty::Bool));
    for word in ["and", "or", "implies"] {
        out.push((
            format!("Bool.{word}.Bool"),
            word,
            vec![Ty::Bool, Ty::Bool],
            Ty::Bool,
        ));
    }
    out
}

/// The functions the compiler provides (SPEC.md §7.23.7), with their
/// parameter and result types.
fn provided_functions() -> Vec<(String, Vec<Ty>, Ty)> {
    vec![("length".to_string(), vec![Ty::String], Ty::Int)]
}

fn scalar(ty: &TypeRef) -> Option<Ty> {
    if ty.args.is_some() {
        return None;
    }
    TYPES
        .iter()
        .find(|(name, _)| *name == ty.name.text)
        .map(|(_, ty)| ty.clone())
}

/// The standard library, read once.
pub fn load() -> &'static Standard {
    static STANDARD: OnceLock<Standard> = OnceLock::new();
    STANDARD.get_or_init(read)
}

/// `operator "="<Item: Value>(a: Item, b: Item): Bool`: the header of an
/// operator for every value type, and its stand-in type.
fn of_values(function: &entia_syntax::ast::Function) -> Option<&str> {
    let [stand_in] = function.stand_ins.as_slice() else {
        return None;
    };
    let [a, b] = function.params.as_slice() else {
        return None;
    };
    let is = |ty: &TypeRef, name: &str| ty.args.is_none() && ty.name.text == name;
    (stand_in.limit.text == "Value"
        && is(&a.ty, &stand_in.name.text)
        && is(&b.ty, &stand_in.name.text)
        && is(&function.result, "Bool"))
    .then_some(stand_in.name.text.as_str())
}

fn read() -> Standard {
    let mut standard = Standard::default();
    let provided = provided_operators();
    let sources: Vec<(&str, entia_syntax::ast::SourceFile)> = FILES
        .iter()
        .filter_map(|(path, text)| {
            let parsed = entia_syntax::parse_source(path, text.as_bytes());
            parsed
                .diagnostics
                .is_empty()
                .then(|| (*path, parsed.lower()))
        })
        .collect();
    // The declarations with a body are checked as a program is.
    let with_body: Vec<crate::File<'_>> = sources
        .iter()
        .filter(|(_, syntax)| {
            syntax
                .function
                .as_ref()
                .is_some_and(|f| f.intrinsic.is_none())
        })
        .map(|(path, syntax)| crate::File { path, syntax })
        .collect();
    let (diagnostics, typed) = crate::check_standard(&with_body);
    for diagnostic in diagnostics {
        standard.problems.push(format!(
            "{}: {} {}",
            diagnostic.file, diagnostic.code, diagnostic.message
        ));
    }
    let functions = provided_functions();
    for (path, text) in FILES {
        let parsed = entia_syntax::parse_source(path, text.as_bytes());
        if let Some(first) = parsed.diagnostics.first() {
            standard
                .problems
                .push(format!("{path}: {} {}", first.code, first.message));
            continue;
        }
        if parsed.formatted().as_deref() != Some(text) {
            standard
                .problems
                .push(format!("{path}: not in the canonical layout"));
        }
        let file = parsed.lower();
        let stem = file_stem(path);
        let mut problem = |what: &str| standard.problems.push(format!("{path}: {what}"));
        if let Some(of) = &file.intrinsic_type {
            let one = matches!(of.stand_ins.as_slice(), [s] if s.limit.text == "Type");
            if !matches!(of.name.text.as_str(), "List" | "Option") {
                problem("the compiler provides no such type");
            } else if of.name.text != stem {
                problem("the file is not named after its declaration");
            } else if !one {
                problem("the compiler provides this type for one type, of any kind");
            } else {
                standard.declarations.push(Declaration {
                    path,
                    name: of.name.text.clone(),
                    kind: Kind::TypeOf,
                });
            }
        } else if let Some((function, operator, item)) = file.function.as_ref().and_then(|f| {
            let operator = f.operator.as_ref()?;
            matches!(operator.text.as_str(), "=" | "<>")
                .then(|| Some((f, operator, of_values(f)?)))?
        }) {
            // `=` is provided; `<>` is written with it, and must mean what
            // the compiler makes of `a <> b`: not (a = b).
            let (word, body) = match operator.text.as_str() {
                "=" => ("equal", false),
                _ => ("notEqual", true),
            };
            let name = format!("{item}.{word}.{item}");
            let means_not_equal = || {
                use crate::run::{Expr, FnStmt};
                typed.iter().any(|f| {
                    f.path == path
                        && f.body
                            == [FnStmt::Return(Expr::Not(Box::new(Expr::Equal {
                                ty: Ty::String,
                                left: Box::new(Expr::Param(0)),
                                right: Box::new(Expr::Param(1)),
                            })))]
                })
            };
            if name != stem {
                problem("the file is not named after its declaration");
            } else if body == function.intrinsic.is_some() {
                problem("`=` is intrinsic, and `<>` is written with it");
            } else if !function.requires.is_empty() || function.has_broken_members {
                problem("the declaration is not as the compiler has it");
            } else if body && !means_not_equal() {
                problem("`a <> b` is `not (a = b)` to the compiler; the body says otherwise");
            } else {
                standard.declarations.push(Declaration {
                    path,
                    name,
                    kind: Kind::OperatorOfValues {
                        symbol: operator.text.clone(),
                        body,
                    },
                });
            }
        } else if let Some(decl) = &file.decl {
            let name = decl.name.as_ref().map(|n| n.text.as_str()).unwrap_or("");
            if decl.intrinsic.is_none() || decl.kind != DeclKind::Value {
                problem("only `intrinsic value` and `intrinsic operator` are read so far");
            } else if name != stem {
                problem("the file is not named after its declaration");
            } else if !decl.fields.is_empty()
                || !decl.value_invariants.is_empty()
                || decl.has_broken_members
            {
                problem("an intrinsic value has nothing between its braces");
            } else if !TYPES.iter().any(|(known, _)| *known == name) {
                problem("the compiler provides no such type");
            } else {
                standard.declarations.push(Declaration {
                    path,
                    name: name.to_string(),
                    kind: Kind::Type,
                });
            }
        } else if let Some(function) = &file.function {
            let params: Option<Vec<Ty>> = function.params.iter().map(|p| scalar(&p.ty)).collect();
            let result = scalar(&function.result);
            let known = provided
                .iter()
                .find(|(name, ..)| *name == function.name.text);
            let known_function = functions
                .iter()
                .find(|(name, ..)| *name == function.name.text);
            match (&function.operator, params, result, known) {
                _ if function.intrinsic.is_none() => problem(
                    "only `intrinsic value`, `intrinsic operator` and `intrinsic function` are \
                     read so far",
                ),
                _ if function.name.text != stem => {
                    problem("the file is not named after its declaration")
                }
                _ if !function.requires.is_empty() || function.has_broken_members => {
                    problem("an intrinsic operator has nothing between its braces yet")
                }
                (Some(operator), Some(params), Some(result), Some((_, symbol, of, gives)))
                    if operator.text == *symbol && params == *of && result == *gives =>
                {
                    standard.declarations.push(Declaration {
                        path,
                        name: function.name.text.clone(),
                        kind: Kind::Operator {
                            symbol: operator.text.clone(),
                            params,
                            result,
                        },
                    });
                }
                (None, Some(params), Some(result), _)
                    if known_function
                        .is_some_and(|(_, of, gives)| params == *of && result == *gives) =>
                {
                    standard.declarations.push(Declaration {
                        path,
                        name: function.name.text.clone(),
                        kind: Kind::Function { params, result },
                    });
                }
                (None, ..) => problem("the compiler provides no function with these types"),
                _ => problem("the compiler provides no operator with these types"),
            }
        } else {
            problem("no declaration");
        }
    }
    let mut missing: Vec<String> = TYPES
        .iter()
        .map(|(name, _)| name.to_string())
        .chain(["List".to_string(), "Option".to_string()])
        .chain(provided.into_iter().map(|(name, ..)| name))
        .chain(functions.into_iter().map(|(name, ..)| name))
        .filter(|name| standard.get(name).is_none())
        .collect();
    for symbol in ["=", "<>"] {
        let declared = standard
            .declarations
            .iter()
            .any(|d| matches!(&d.kind, Kind::OperatorOfValues { symbol: s, .. } if s == symbol));
        if !declared {
            missing.push(format!("`{symbol}` for every value"));
        }
    }
    for name in missing {
        standard.problems.push(format!(
            "standard/{name}.entia: the compiler provides `{name}`, and no file declares it"
        ));
    }
    standard
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_files_and_the_compiler_agree() {
        let standard = load();
        assert!(standard.problems.is_empty(), "{:#?}", standard.problems);
        assert_eq!(standard.declarations.len(), FILES.len());
    }

    #[test]
    fn every_file_of_the_folder_is_built_in() {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../standard");
        let mut on_disk: Vec<String> = std::fs::read_dir(folder)
            .expect("the standard folder")
            .map(|entry| {
                entry
                    .expect("an entry")
                    .file_name()
                    .into_string()
                    .expect("a name")
            })
            .filter(|name| name.ends_with(".entia"))
            .map(|name| format!("standard/{name}"))
            .collect();
        on_disk.sort();
        let mut built_in: Vec<&str> = FILES.iter().map(|(path, _)| *path).collect();
        built_in.sort();
        assert_eq!(on_disk, built_in);
    }
}
