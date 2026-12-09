//! Imports (SPEC.md §1.5): which names each file sees, and the `use`
//! lines that are unknown, repeated or unused. Runs after the checker,
//! from the syntax trees of the files and what the checker's uses of
//! operators and functions picked ([`crate::Choices`]).

use crate::{Choices, File, distance};
use entia_diagnostics::{Code, Diagnostic, Edit, Fix, Position, Span};
use entia_syntax::ast::{LineIndex, Use};
use entia_syntax::syntax_kind::SyntaxToken;
use entia_syntax::{SyntaxKind, SyntaxNode};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The name of the standard library's folder in `.entia/libraries/`.
pub const STANDARD: &str = "standard";

/// The file of a folder whose `use` lines count for all its files.
pub const USES_FILE: &str = "uses.entia";

/// What a program's `.entia/libraries/` holds (SPEC.md §1.5.5).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Libraries {
    pub standard: StandardState,
    /// The other folders of `.entia/libraries/`: not supported yet.
    pub others: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum StandardState {
    /// `.entia/libraries/standard` is the tool's copy.
    Present,
    /// There is no `.entia/libraries/standard`.
    #[default]
    Missing,
    /// It differs from the tool's copy: the first file that does.
    Differs(String),
}

impl Libraries {
    /// What `.entia/libraries/` in `root` holds, compared with the
    /// standard library the tool carries.
    pub fn read(root: &std::path::Path) -> Libraries {
        let folder = root.join(".entia").join("libraries");
        let mut libraries = Libraries::default();
        let Ok(entries) = std::fs::read_dir(&folder) else {
            return libraries;
        };
        let mut names: Vec<String> = entries
            .filter_map(|e| e.ok())
            .filter(|e| e.path().is_dir())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        for name in names {
            if name == STANDARD {
                libraries.standard = match standard_difference(&folder.join(STANDARD)) {
                    None => StandardState::Present,
                    Some(file) => StandardState::Differs(file),
                };
            } else {
                libraries.others.push(name);
            }
        }
        libraries
    }
}

/// The first file in which `folder` differs from the standard library the
/// tool carries, line endings aside; `None` when it is the same.
fn standard_difference(folder: &std::path::Path) -> Option<String> {
    let mut found: BTreeMap<String, String> = BTreeMap::new();
    if let Ok(entries) = std::fs::read_dir(folder) {
        for entry in entries.filter_map(|e| e.ok()) {
            let name = entry.file_name().to_string_lossy().into_owned();
            if entry.path().is_dir() {
                return Some(name);
            }
            if name.ends_with(".entia") {
                let text = std::fs::read(entry.path())
                    .map(|b| String::from_utf8_lossy(&b).replace("\r\n", "\n"))
                    .unwrap_or_default();
                found.insert(name, text);
            }
        }
    }
    let mut expected: BTreeMap<&str, &str> = BTreeMap::new();
    for (path, text) in crate::standard::FILES {
        expected.insert(path.strip_prefix("standard/").unwrap_or(path), text);
    }
    for (name, text) in &expected {
        match found.get(*name) {
            Some(have) if have == text => {}
            _ => return Some(name.to_string()),
        }
    }
    found
        .keys()
        .find(|name| !expected.contains_key(name.as_str()))
        .cloned()
}

/// The files of the standard library the tool carries, by their names in
/// its folder: what `entia library add standard` writes.
pub fn standard_files() -> impl Iterator<Item = (&'static str, &'static str)> {
    crate::standard::FILES
        .iter()
        .map(|(path, text)| (path.strip_prefix("standard/").unwrap_or(path), *text))
}

/// One file of the program for the import checks: its path, its lowered
/// syntax, and its tree and text.
pub struct Source<'a> {
    pub file: File<'a>,
    pub tree: SyntaxNode,
    pub text: &'a str,
}

/// The folder of a file, `/`-separated; empty for the root folder.
fn folder_of(path: &str) -> &str {
    path.rsplit_once('/')
        .map(|(folder, _)| folder)
        .unwrap_or("")
}

/// `sales.pricing` for `sales/pricing`.
fn dotted(folder: &str) -> String {
    folder.replace('/', ".")
}

fn is_lower_name(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c.is_ascii_lowercase()) && chars.all(|c| c.is_ascii_alphanumeric())
}

/// Where a declaration comes from: a folder of the program, in its dotted
/// form, or `standard`.
type Origin = String;

/// A use, in a file, of a name declared elsewhere.
struct Reference {
    /// The name as it is imported: an operator without quotes.
    name: String,
    /// It is an operator.
    operator: bool,
    span: Span,
    origin: Origin,
}

/// The names the program declares, per folder, and where each comes from.
struct Declared {
    /// The import names of each folder, by its dotted form; the root
    /// folder is `""`.
    folders: BTreeMap<String, BTreeSet<String>>,
    /// The folder of each type name (value, shape, aggregate, entity).
    types: HashMap<String, String>,
    /// The folders that declare a function of each name.
    functions: HashMap<String, BTreeSet<String>>,
    /// The folder of each function or operator by its key.
    keys: HashMap<String, String>,
    /// The import names of the standard library.
    standard: BTreeSet<String>,
}

impl Declared {
    fn new(sources: &[Source<'_>]) -> Declared {
        let mut declared = Declared {
            folders: BTreeMap::new(),
            types: HashMap::new(),
            functions: HashMap::new(),
            keys: HashMap::new(),
            standard: standard_names(),
        };
        for source in sources {
            let folder = dotted(folder_of(source.file.path));
            let names = declared.folders.entry(folder.clone()).or_default();
            let syntax = source.file.syntax;
            if let Some(name) = syntax.decl.as_ref().and_then(|d| d.name.as_ref()) {
                names.insert(name.text.clone());
                declared.types.insert(name.text.clone(), folder.clone());
            }
            if let Some(function) = &syntax.function {
                let stem = crate::file_stem(source.file.path);
                let plain = stem.split('.').next().unwrap_or(stem).to_string();
                let name = match &function.operator {
                    Some(operator) => operator.text.clone(),
                    None => plain.clone(),
                };
                names.insert(name.clone());
                declared
                    .keys
                    .insert(function.name.text.clone(), folder.clone());
                if function.operator.is_none() {
                    declared
                        .functions
                        .entry(name)
                        .or_default()
                        .insert(folder.clone());
                }
            }
        }
        declared
    }

    /// Whether `origin` declares `name`.
    fn declares(&self, origin: &str, name: &str) -> bool {
        if origin == STANDARD {
            return self.standard.contains(name);
        }
        self.folders.get(origin).is_some_and(|n| n.contains(name))
    }
}

/// The names the standard library declares, as they are imported: types,
/// shapes and functions by name, operators by their symbol.
fn standard_names() -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for (path, text) in crate::standard::FILES {
        let parsed = entia_syntax::parse_source(path, text.as_bytes());
        let file = parsed.lower();
        if let Some(decl) = &file.decl
            && let Some(name) = &decl.name
        {
            names.insert(name.text.clone());
        }
        if let Some(of) = &file.intrinsic_type {
            names.insert(of.name.text.clone());
        }
        if let Some(function) = &file.function {
            match &function.operator {
                Some(operator) => names.insert(operator.text.clone()),
                None => names.insert(function.name.text.clone()),
            };
        }
    }
    names
}

/// The token's span.
fn span_of(index: &LineIndex<'_>, token: &SyntaxToken) -> Span {
    index.span(token.text_range())
}

fn first_token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|e| e.into_token())
        .find(|t| t.kind() == kind)
}

/// The operator of a `BinaryExpr`, a `UnaryExpr` or a condition of states.
fn operator_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|e| e.into_token())
        .find(|t| !t.kind().is_trivia())
}

/// The names a file's syntax uses that are declared somewhere, each with
/// where it comes from (SPEC.md §1.5.3).
fn references(source: &Source<'_>, declared: &Declared, choices: &Choices) -> Vec<Reference> {
    let index = LineIndex::new(source.text);
    let path = source.file.path;
    let syntax = source.file.syntax;
    // A function's type parameters are its own names.
    let own: BTreeSet<String> = source
        .tree
        .descendants()
        .filter(|n| n.kind() == SyntaxKind::TypeParameter)
        .filter_map(|n| first_token(&n, SyntaxKind::UpperName))
        .map(|t| t.text().to_string())
        .collect();
    let own_name = syntax
        .decl
        .as_ref()
        .and_then(|d| d.name.as_ref())
        .map(|n| n.text.clone());
    let mut out = Vec::new();
    let type_name = |token: &SyntaxToken, out: &mut Vec<Reference>| {
        let name = token.text();
        if own.contains(name) || own_name.as_deref() == Some(name) {
            return;
        }
        let origin = match declared.types.get(name) {
            Some(folder) => folder.clone(),
            None if declared.standard.contains(name) => STANDARD.to_string(),
            None => return,
        };
        out.push(Reference {
            name: name.to_string(),
            operator: false,
            span: span_of(&index, token),
            origin,
        });
    };
    let operator = |symbol: &str, token: &SyntaxToken, out: &mut Vec<Reference>| {
        let span = span_of(&index, token);
        let picked = choices
            .get(&(path.to_string(), span))
            .and_then(|list| list.iter().find(|(used, _)| used == symbol));
        let origin = match picked {
            Some((_, key)) if key.is_empty() => return,
            Some((_, key)) => match declared.keys.get(key) {
                Some(folder) => folder.clone(),
                None => return,
            },
            None if declared.standard.contains(symbol) => STANDARD.to_string(),
            None => return,
        };
        out.push(Reference {
            name: symbol.to_string(),
            operator: true,
            span,
            origin,
        });
    };
    for node in source.tree.descendants() {
        match node.kind() {
            SyntaxKind::Type
            | SyntaxKind::RecordLiteral
            | SyntaxKind::RecordExpr
            | SyntaxKind::LetMember => {
                if let Some(token) = first_token(&node, SyntaxKind::UpperName) {
                    type_name(&token, &mut out);
                }
            }
            SyntaxKind::TypeParameter => {
                // The limit: `Ordered` of `Item: Ordered`.
                if let Some(token) = node
                    .children_with_tokens()
                    .filter_map(|e| e.into_token())
                    .filter(|t| t.kind() == SyntaxKind::UpperName)
                    .nth(1)
                {
                    type_name(&token, &mut out);
                }
            }
            SyntaxKind::CallExpr => {
                let Some(token) = first_token(&node, SyntaxKind::LowerName) else {
                    continue;
                };
                let name = token.text();
                let span = span_of(&index, &token);
                let picked = choices
                    .get(&(path.to_string(), span))
                    .and_then(|list| list.iter().find(|(used, _)| used == name));
                let origin = match picked {
                    Some((_, key)) if key.is_empty() => continue,
                    Some((_, key)) => match declared.keys.get(key) {
                        Some(folder) => folder.clone(),
                        None => continue,
                    },
                    None => match declared.functions.get(name) {
                        Some(folders) if folders.len() == 1 => {
                            folders.iter().next().expect("one").clone()
                        }
                        Some(_) => continue,
                        None if declared.standard.contains(name) => STANDARD.to_string(),
                        None => continue,
                    },
                };
                out.push(Reference {
                    name: name.to_string(),
                    operator: false,
                    span,
                    origin,
                });
            }
            SyntaxKind::BinaryExpr => {
                if let Some(token) = node
                    .children_with_tokens()
                    .filter_map(|e| e.into_token())
                    .find(|t| !t.kind().is_trivia())
                {
                    operator(token.text(), &token, &mut out);
                }
            }
            SyntaxKind::UnaryExpr => {
                // `-` before a number is part of the literal.
                let literal = node
                    .children()
                    .next()
                    .is_some_and(|n| n.kind() == SyntaxKind::ValueLiteral);
                if let Some(token) = operator_token(&node) {
                    if token.kind() == SyntaxKind::Minus && literal {
                        continue;
                    }
                    operator(token.text(), &token, &mut out);
                }
            }
            SyntaxKind::AndExpr
            | SyntaxKind::OrExpr
            | SyntaxKind::ImpliesExpr
            | SyntaxKind::NotExpr => {
                for token in node
                    .children_with_tokens()
                    .filter_map(|e| e.into_token())
                    .filter(|t| t.kind() == SyntaxKind::Keyword)
                {
                    operator(token.text(), &token, &mut out);
                }
            }
            _ => {}
        }
    }
    out
}

/// One import with the file that has it.
struct Import<'a> {
    path: &'a str,
    entry: &'a Use,
    used: std::cell::Cell<bool>,
}

/// The import checks of SPEC.md §1.5.4 and §1.5.5. `unused`: also report
/// imports nothing uses (only in a program without other errors).
pub fn check(
    sources: &[Source<'_>],
    choices: &Choices,
    libraries: &Libraries,
    unused: bool,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let declared = Declared::new(sources);
    // The libraries.
    match &libraries.standard {
        StandardState::Differs(file) => out.push(
            Diagnostic::new(
                Code::LibraryProblem,
                format!(".entia/libraries/{STANDARD}/{file}"),
                file_start(),
                format!(
                    "`.entia/libraries/{STANDARD}` is not the standard library of this `entia` \
                     (`{file}` differs); run `entia library update {STANDARD}`"
                ),
            )
            .with_expected("the standard library of this `entia`")
            .with_found(file.clone()),
        ),
        StandardState::Missing | StandardState::Present => {}
    }
    for other in &libraries.others {
        out.push(
            Diagnostic::new(
                Code::LibraryProblem,
                format!(".entia/libraries/{other}"),
                file_start(),
                format!(
                    "`{other}` in `.entia/libraries` is not supported yet; `{STANDARD}` is the one library so far"
                ),
            )
            .with_expected(format!("`{STANDARD}`"))
            .with_found(other.clone()),
        );
    }
    // The imports of each folder's `uses.entia`, and of each file.
    let mut folder_imports: BTreeMap<&str, Vec<Import<'_>>> = BTreeMap::new();
    let mut file_imports: BTreeMap<&str, Vec<Import<'_>>> = BTreeMap::new();
    for source in sources {
        let path = source.file.path;
        let imports: Vec<Import<'_>> = source
            .file
            .syntax
            .uses
            .iter()
            .map(|entry| Import {
                path,
                entry,
                used: std::cell::Cell::new(false),
            })
            .collect();
        if path.rsplit('/').next() == Some(USES_FILE) {
            folder_imports.insert(folder_of(path), imports);
        } else {
            file_imports.insert(path, imports);
        }
    }
    // Unknown and repeated imports.
    let mut missing_standard: BTreeSet<&str> = BTreeSet::new();
    let all = folder_imports.values().chain(file_imports.values());
    for list in all {
        let mut seen: BTreeMap<(String, String), Span> = BTreeMap::new();
        if let Some(first) = list.first()
            && first.path.rsplit('/').next() != Some(USES_FILE)
            && let Some(folder) = folder_imports.get(folder_of(first.path))
        {
            for import in folder {
                seen.entry((import.entry.folder_text(), import.entry.name.text.clone()))
                    .or_insert(import.entry.name.span);
            }
        }
        for import in list {
            let entry = import.entry;
            let folder = entry.folder_text();
            let key = (folder.clone(), entry.name.text.clone());
            if seen.contains_key(&key) {
                out.push(
                    Diagnostic::new(
                        Code::DuplicateImport,
                        import.path,
                        entry.name.span,
                        format!("`{}` of `{folder}` is imported already", entry.name_text()),
                    )
                    .with_expected("each name imported once")
                    .with_found(format!("{folder}.{}", entry.name_text()))
                    .with_fix(Some(Fix {
                        title: "remove this import".to_string(),
                        edits: vec![Edit {
                            span: entry.removal,
                            text: String::new(),
                        }],
                        files: Vec::new(),
                    })),
                );
                import.used.set(true);
                continue;
            }
            seen.insert(key, entry.name.span);
            let folder_span = Span {
                start: entry.folder[0].span.start,
                end: entry.folder[entry.folder.len() - 1].span.end,
            };
            if folder == STANDARD {
                if libraries.standard == StandardState::Missing {
                    if missing_standard.insert(import.path) {
                        out.push(
                            Diagnostic::new(
                                Code::LibraryProblem,
                                import.path,
                                folder_span,
                                format!(
                                    "the program has no `.entia/libraries/{STANDARD}`; run \
                                     `entia library add {STANDARD}`"
                                ),
                            )
                            .with_expected(format!("`.entia/libraries/{STANDARD}`"))
                            .with_found("no library".to_string()),
                        );
                    }
                    import.used.set(true);
                    continue;
                }
            } else if !declared.folders.contains_key(&folder) || folder.is_empty() {
                let candidates = declared
                    .folders
                    .keys()
                    .filter(|f| !f.is_empty())
                    .map(String::as_str)
                    .chain([STANDARD]);
                out.push(
                    Diagnostic::new(
                        Code::UnknownImport,
                        import.path,
                        folder_span,
                        format!("the program has no folder `{}`", folder.replace('.', "/")),
                    )
                    .with_expected("a folder of the program or a library")
                    .with_found(folder.clone())
                    .with_fix(closest(&folder, candidates).map(|c| Fix::replace(folder_span, c))),
                );
                import.used.set(true);
                continue;
            }
            if !declared.declares(&folder, &entry.name.text) {
                let names: Vec<String> = if folder == STANDARD {
                    declared.standard.iter().cloned().collect()
                } else {
                    declared.folders[&folder].iter().cloned().collect()
                };
                let quoted = |n: &str| {
                    if is_lower_name(n) || n.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    {
                        n.to_string()
                    } else {
                        format!("\"{n}\"")
                    }
                };
                let fix = closest(&entry.name.text, names.iter().map(String::as_str))
                    .map(|c| Fix::replace(entry.name.span, quoted(c)));
                out.push(
                    Diagnostic::new(
                        Code::UnknownImport,
                        import.path,
                        entry.name.span,
                        format!("`{folder}` declares no `{}`", entry.name_text()),
                    )
                    .with_expected(format!("a name `{folder}` declares"))
                    .with_found(entry.name_text())
                    .with_fix(fix),
                );
                import.used.set(true);
            }
        }
    }
    // The uses.
    for source in sources {
        let path = source.file.path;
        if path.rsplit('/').next() == Some(USES_FILE) {
            continue;
        }
        let folder = dotted(folder_of(path));
        let own = file_imports.get(path);
        let shared = folder_imports.get(folder_of(path));
        let mut reported: BTreeSet<(String, String)> = BTreeSet::new();
        let mut found = references(source, &declared, choices);
        // Each name is reported at its first use.
        found.sort_by_key(|r| r.span.start);
        for reference in found {
            if reference.origin == folder {
                continue;
            }
            let import = own.into_iter().chain(shared).flatten().find(|i| {
                i.entry.folder_text() == reference.origin && i.entry.name.text == reference.name
            });
            if let Some(import) = import {
                import.used.set(true);
                continue;
            }
            if !reported.insert((reference.origin.clone(), reference.name.clone())) {
                continue;
            }
            let written = if reference.operator {
                format!("\"{}\"", reference.name)
            } else {
                reference.name.clone()
            };
            let mut diagnostic = Diagnostic::new(
                Code::NotImported,
                path,
                reference.span,
                if reference.origin.is_empty() {
                    format!(
                        "`{written}` is declared in the program's root folder, which cannot be \
                         imported from; move it into a folder"
                    )
                } else {
                    format!(
                        "`{written}` of `{}` is not imported; add `use {}.{written}`",
                        reference.origin, reference.origin
                    )
                },
            )
            .with_expected(format!("use {}.{written}", reference.origin))
            .with_found(written.clone());
            if !reference.origin.is_empty() {
                let start = Position { line: 1, column: 1 };
                diagnostic = diagnostic.with_fix(Some(Fix {
                    title: format!("add `use {}.{written}`", reference.origin),
                    edits: vec![Edit {
                        span: Span { start, end: start },
                        text: format!("use {}.{written}\n", reference.origin),
                    }],
                    files: Vec::new(),
                }));
            }
            out.push(diagnostic);
        }
    }
    // Unused imports only in a program without any other error.
    if unused && out.is_empty() {
        for import in folder_imports
            .values()
            .chain(file_imports.values())
            .flatten()
        {
            if import.used.get() {
                continue;
            }
            let entry = import.entry;
            out.push(
                Diagnostic::new(
                    Code::UnusedImport,
                    import.path,
                    entry.name.span,
                    format!(
                        "nothing uses `{}` of `{}`; remove this import",
                        entry.name_text(),
                        entry.folder_text()
                    ),
                )
                .with_expected("an import that is used")
                .with_found(format!("{}.{}", entry.folder_text(), entry.name_text()))
                .with_fix(Some(Fix {
                    title: "remove this import".to_string(),
                    edits: vec![Edit {
                        span: entry.removal,
                        text: String::new(),
                    }],
                    files: Vec::new(),
                })),
            );
        }
    }
    out
}

fn file_start() -> Span {
    let start = Position { line: 1, column: 1 };
    Span { start, end: start }
}

/// The closest candidate within SPEC.md §5.2's threshold.
fn closest<'c>(name: &str, candidates: impl Iterator<Item = &'c str>) -> Option<&'c str> {
    let limit = (name.chars().count() / 3).max(1);
    candidates
        .filter(|c| *c != name)
        .map(|c| (distance(name, c), c))
        .filter(|(d, _)| *d <= limit)
        .min()
        .map(|(_, c)| c)
}
