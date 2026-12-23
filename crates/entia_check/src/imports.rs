//! Imports (SPEC.md §1.5): which names each file sees, and the `import`
//! lines that are unknown, repeated or unused. Runs after the checker,
//! from the syntax trees of the files and what the checker's uses of
//! operators and functions picked ([`crate::Choices`]).

use crate::{Choices, File, distance};
use entia_diagnostics::{Code, Diagnostic, Edit, Fix, Position, Span};
use entia_syntax::ast::{DeclKind, ImportEntry, LineIndex, entry_text};
use entia_syntax::syntax_kind::SyntaxToken;
use entia_syntax::{SyntaxKind, SyntaxNode};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The name of the standard library's folder in `.entia/libraries/`.
pub const STANDARD: &str = "standard";

/// The file of a folder whose `import` lines count for all its files.
pub const IMPORTS_FILE: &str = "imports.entia";

/// The file of a folder whose `import` lines count for all its files and
/// for those of every folder below it.
pub const SHARED_IMPORTS_FILE: &str = "imports.shared.entia";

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
            // A library being written (by `entia`, beside the one it
            // replaces) is not a library yet.
            .filter(|name| !name.starts_with('.'))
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
    difference(folder, crate::standard::FILES.iter().copied())
}

/// The first file in which `folder` differs from `expected` (paths that
/// start with `standard/`), line endings aside on both sides: a tool built
/// from a checkout with `\r\n` line endings carries them in its copy
/// (SPEC.md §1.5.5).
fn difference<'a>(
    folder: &std::path::Path,
    expected: impl Iterator<Item = (&'a str, &'a str)>,
) -> Option<String> {
    let mut found: BTreeMap<String, String> = BTreeMap::new();
    read_entia_files(folder, "", &mut found);
    let expected: BTreeMap<&str, String> = expected
        .map(|(path, text)| (path.strip_prefix("standard/").unwrap_or(path), lf(text)))
        .collect();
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

/// `text` with `\r\n` read as `\n`.
fn lf(text: &str) -> String {
    text.replace("\r\n", "\n")
}

/// The `.entia` files under `folder`, at any depth, by their
/// `/`-separated paths below it (with `prefix` in front), with `\r\n`
/// read as `\n`.
fn read_entia_files(folder: &std::path::Path, prefix: &str, found: &mut BTreeMap<String, String>) {
    let Ok(entries) = std::fs::read_dir(folder) else {
        return;
    };
    for entry in entries.filter_map(|e| e.ok()) {
        let name = format!("{prefix}{}", entry.file_name().to_string_lossy());
        if entry.path().is_dir() {
            read_entia_files(&entry.path(), &format!("{name}/"), found);
        } else if name.ends_with(".entia") {
            let text = std::fs::read(entry.path())
                .map(|b| lf(&String::from_utf8_lossy(&b)))
                .unwrap_or_default();
            found.insert(name, text);
        }
    }
}

/// The files of the standard library the tool carries, by their names in
/// its folder, with `\n` line endings whatever the checkout the tool was
/// built from had: what `entia library add standard` writes.
pub fn standard_files() -> impl Iterator<Item = (&'static str, String)> {
    crate::standard::FILES
        .iter()
        .map(|(path, text)| (path.strip_prefix("standard/").unwrap_or(path), lf(text)))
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

/// Where a declaration comes from: a folder of the program, in its dotted
/// form, or `standard`.
type Origin = String;

/// One declaration as an import names it: where it is, its concept, its
/// name, and for a function or an operator the types of its parameters
/// by their names (SPEC.md §1.5.1).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Target {
    origin: Origin,
    concept: String,
    /// An operator without its quotes.
    name: String,
    params: Option<Vec<String>>,
}

impl Target {
    /// `operator "+"(Int, Int)`.
    fn entry(&self) -> String {
        let params: Option<Vec<&str>> = self
            .params
            .as_ref()
            .map(|p| p.iter().map(String::as_str).collect());
        entry_text(&self.concept, &self.name, params.as_deref())
    }

    /// The `import` block that imports it, as the formatter writes it:
    /// `import standard {` / `    operator "+"(Int, Int)` / `}`.
    fn block(&self) -> String {
        format!("import {} {{\n    {}\n}}", self.origin, self.entry())
    }

    /// `operator "+"(Int, Int) of standard`.
    fn named(&self) -> String {
        format!("{} of {}", self.entry(), self.origin)
    }

    fn of_import(entry: &ImportEntry) -> Target {
        Target {
            origin: entry.folder_text(),
            concept: entry.concept.text.clone(),
            name: entry.name.text.clone(),
            params: entry
                .params
                .as_ref()
                .map(|p| p.iter().map(|n| n.text.clone()).collect()),
        }
    }
}

/// A use, in a file, of a declaration of somewhere.
struct Reference {
    span: Span,
    target: Target,
}

/// The declarations of the program and of the standard library, as
/// imports name them.
struct Declared {
    /// The folders of the program, by their dotted form; the root folder
    /// is `""`.
    folders: BTreeSet<String>,
    /// Every declaration an import can name.
    all: BTreeSet<Target>,
    /// The declaration of each type name (value, shape, aggregate,
    /// entity, type): the program's first, then the standard library's.
    types: HashMap<String, Target>,
    /// The function or operator of each key the checker picks
    /// ([`crate::Choices`]).
    keys: HashMap<String, Target>,
    /// The functions (`false`) and operators (`true`) of each name.
    named: HashMap<(bool, String), Vec<Target>>,
    /// The effects, by name (SPEC.md §7.26.2).
    effects: HashMap<String, Target>,
    /// The constants, by `Int.zero` (SPEC.md §7.42.4).
    constants: HashMap<String, Target>,
}

/// What one file declares, as imports name it, with the keys the checker
/// knows it by.
fn declared_in(
    origin: &str,
    path: &str,
    syntax: &entia_syntax::ast::SourceFile,
) -> Option<(Target, Vec<String>)> {
    let target = |concept: &str, name: &str, params: Option<Vec<String>>| Target {
        origin: origin.to_string(),
        concept: concept.to_string(),
        name: name.to_string(),
        params,
    };
    if let Some(decl) = &syntax.decl
        && let Some(name) = &decl.name
    {
        let concept = match decl.kind {
            // An enumeration brings its cases (SPEC.md §7.53.6).
            DeclKind::Value if decl.enumeration.is_some() => "enumeration",
            DeclKind::Value => "value",
            DeclKind::Shape => "shape",
            DeclKind::Aggregate => "aggregate",
            DeclKind::Entity => "entity",
            DeclKind::State => "state",
        };
        return Some((target(concept, &name.text, None), Vec::new()));
    }
    if let Some(of) = &syntax.intrinsic_type {
        return Some((target("type", &of.name.text, None), Vec::new()));
    }
    // An effect brings its operations, which have no entries of their
    // own (SPEC.md §7.26.2).
    if let Some(effect) = &syntax.effect {
        return Some((target("effect", &effect.name.text, None), Vec::new()));
    }
    // A constant is imported by its own entry, `constant Int.zero`
    // (SPEC.md §7.42.4).
    if let Some(constant) = &syntax.constant {
        return Some((target("constant", &constant.full_name(), None), Vec::new()));
    }
    if let Some(function) = &syntax.function {
        let params: Vec<String> = function
            .params
            .iter()
            .map(|p| p.ty.name.text.clone())
            .collect();
        let stem = crate::file_stem(path);
        let (concept, name) = match &function.operator {
            Some(operator) => ("operator", operator.text.clone()),
            None => ("function", function.name.text.clone()),
        };
        let keys = vec![function.name.text.clone(), stem.to_string()];
        return Some((target(concept, &name, Some(params)), keys));
    }
    None
}

impl Declared {
    fn new(sources: &[Source<'_>]) -> Declared {
        let mut declared = Declared {
            folders: BTreeSet::new(),
            all: BTreeSet::new(),
            types: HashMap::new(),
            keys: HashMap::new(),
            named: HashMap::new(),
            effects: HashMap::new(),
            constants: HashMap::new(),
        };
        for source in sources {
            let folder = dotted(folder_of(source.file.path));
            declared.folders.insert(folder.clone());
            if let Some((target, keys)) = declared_in(&folder, source.file.path, source.file.syntax)
            {
                // The cases of an enumeration are used through its entry.
                if let Some(decl) = &source.file.syntax.decl
                    && let (Some(name), Some(enumeration)) = (&decl.name, &decl.enumeration)
                {
                    for case in &enumeration.cases {
                        declared
                            .constants
                            .entry(format!("{}.{}", name.text, case.name.text))
                            .or_insert_with(|| target.clone());
                    }
                }
                declared.add(target, keys);
            }
        }
        for (path, text) in crate::standard::FILES {
            let parsed = entia_syntax::parse_source(path, text.as_bytes());
            let file = parsed.lower();
            let origin = dotted(folder_of(path));
            declared.folders.insert(origin.clone());
            if let Some((target, keys)) = declared_in(&origin, path, &file) {
                declared.add(target, keys);
            }
        }
        declared
    }

    fn add(&mut self, target: Target, keys: Vec<String>) {
        match target.params {
            None if target.concept == "constant" => {
                self.constants
                    .entry(target.name.clone())
                    .or_insert_with(|| target.clone());
            }
            None if target.concept == "effect" => {
                self.effects
                    .entry(target.name.clone())
                    .or_insert_with(|| target.clone());
            }
            Some(_) => {
                for key in keys {
                    self.keys.entry(key).or_insert_with(|| target.clone());
                }
                self.named
                    .entry((target.concept == "operator", target.name.clone()))
                    .or_default()
                    .push(target.clone());
            }
            None => {
                self.types
                    .entry(target.name.clone())
                    .or_insert_with(|| target.clone());
            }
        }
        self.all.insert(target);
    }

    /// The function or operator a use without a recorded choice names:
    /// the one of that name with `arity` parameters, when there is one.
    fn only(&self, operator: bool, name: &str, arity: Option<usize>) -> Option<Target> {
        let found: Vec<&Target> = self
            .named
            .get(&(operator, name.to_string()))?
            .iter()
            .filter(|t| arity.is_none_or(|n| t.params.as_ref().is_some_and(|p| p.len() == n)))
            .collect();
        match found.as_slice() {
            [one] => Some((*one).clone()),
            _ => None,
        }
    }

    /// The declaration a picked key names: `None` for a key of nothing
    /// to import.
    fn picked(
        &self,
        choices: &Choices,
        path: &str,
        span: Span,
        used: &str,
    ) -> Option<Option<Target>> {
        let (_, key) = choices
            .get(&(path.to_string(), span))?
            .iter()
            .find(|(u, _)| u == used)?;
        if key.is_empty() {
            return Some(None);
        }
        Some(self.keys.get(key).cloned())
    }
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

/// The declarations a file's syntax uses, each with where it comes from
/// (SPEC.md §1.5.3).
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
        if let Some(target) = declared.types.get(name) {
            out.push(Reference {
                span: span_of(&index, token),
                target: target.clone(),
            });
        }
    };
    let operator = |token: &SyntaxToken, arity: usize, out: &mut Vec<Reference>| {
        let symbol = token.text();
        let span = span_of(&index, token);
        let target = match declared.picked(choices, path, span, symbol) {
            Some(picked) => picked,
            None => declared.only(true, symbol, Some(arity)),
        };
        if let Some(target) = target {
            out.push(Reference { span, target });
        }
    };
    for node in source.tree.descendants() {
        match node.kind() {
            SyntaxKind::Type | SyntaxKind::RecordExpr => {
                if let Some(token) = first_token(&node, SyntaxKind::UpperName) {
                    type_name(&token, &mut out);
                }
            }
            // `return Unidentified<Order> { ... }` names the type
            // `Unidentified` (SPEC.md §7.34.2).
            SyntaxKind::ConstructorReturn
                if node
                    .children_with_tokens()
                    .filter_map(|e| e.into_token())
                    .any(|t| t.kind() == SyntaxKind::LeftAngle) =>
            {
                if let Some(token) = first_token(&node, SyntaxKind::UpperName) {
                    type_name(&token, &mut out);
                }
            }
            // `Order.create(...)`, `OrderLine.create(...)`: a constructor
            // of the aggregate or entity named (SPEC.md §7.16.2).
            SyntaxKind::OperationCallExpr => {
                if let Some(token) = first_token(&node, SyntaxKind::UpperName) {
                    type_name(&token, &mut out);
                }
            }
            // An effect named in a `uses` block (SPEC.md §7.26.2).
            SyntaxKind::UsesEntry => {
                if let Some(token) = first_token(&node, SyntaxKind::UpperName)
                    && let Some(target) = declared.effects.get(token.text())
                {
                    out.push(Reference {
                        span: span_of(&index, &token),
                        target: target.clone(),
                    });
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
            // `constant Int.zero ...` names the type `Int` (SPEC.md
            // §7.42.1).
            SyntaxKind::ConstantDecl => {
                if let Some(token) = first_token(&node, SyntaxKind::UpperName) {
                    type_name(&token, &mut out);
                }
            }
            // `Int.zero`, a constant (SPEC.md §7.42.4); `Item.zero` of a
            // type parameter is the shape's.
            SyntaxKind::ConstantExpr => {
                let (Some(owner), Some(name)) = (
                    first_token(&node, SyntaxKind::UpperName),
                    first_token(&node, SyntaxKind::LowerName),
                ) else {
                    continue;
                };
                if own.contains(owner.text()) {
                    continue;
                }
                let full = format!("{}.{}", owner.text(), name.text());
                if let Some(target) = declared.constants.get(&full) {
                    out.push(Reference {
                        span: Span {
                            start: span_of(&index, &owner).start,
                            end: span_of(&index, &name).end,
                        },
                        target: target.clone(),
                    });
                }
            }
            SyntaxKind::CallExpr => {
                let Some(token) = first_token(&node, SyntaxKind::LowerName) else {
                    continue;
                };
                let name = token.text();
                let span = span_of(&index, &token);
                let target = match declared.picked(choices, path, span, name) {
                    Some(picked) => picked,
                    None => declared.only(false, name, None),
                };
                if let Some(target) = target {
                    out.push(Reference { span, target });
                }
            }
            // A function given by its name (SPEC.md §7.39.3, §7.50.2):
            // only where the checker picked one, since a name is mostly a
            // parameter or a let.
            SyntaxKind::NameExpr => {
                let Some(token) = first_token(&node, SyntaxKind::LowerName) else {
                    continue;
                };
                let span = span_of(&index, &token);
                if let Some(Some(target)) = declared.picked(choices, path, span, token.text()) {
                    out.push(Reference { span, target });
                }
            }
            SyntaxKind::BinaryExpr => {
                if let Some(token) = operator_token(&node) {
                    operator(&token, 2, &mut out);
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
                    operator(&token, 1, &mut out);
                }
            }
            SyntaxKind::AndExpr
            | SyntaxKind::OrExpr
            | SyntaxKind::ImpliesExpr
            | SyntaxKind::NotExpr => {
                let arity = if node.kind() == SyntaxKind::NotExpr {
                    1
                } else {
                    2
                };
                for token in node
                    .children_with_tokens()
                    .filter_map(|e| e.into_token())
                    .filter(|t| t.kind() == SyntaxKind::Keyword)
                {
                    operator(&token, arity, &mut out);
                }
            }
            _ => {}
        }
    }
    out
}

/// Where an `import` line is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    /// A folder's `imports.shared.entia`: for it and every folder below.
    Shared,
    /// A folder's `imports.entia`: for its files.
    Folder,
    /// The top of a file: for that file.
    File,
}

/// One import with the file that has it.
struct Import<'a> {
    path: &'a str,
    entry: &'a ImportEntry,
    place: Place,
    used: std::cell::Cell<bool>,
}

/// The folders from `folder` up to the root folder, `folder` first.
fn ancestors(folder: &str) -> Vec<&str> {
    let mut out = vec![folder];
    let mut at = folder;
    while !at.is_empty() {
        at = at.rsplit_once('/').map(|(up, _)| up).unwrap_or("");
        out.push(at);
    }
    out
}

fn remove_fix(entry: &ImportEntry) -> Option<Fix> {
    Some(Fix {
        title: "remove this import".to_string(),
        edits: vec![Edit {
            span: entry.removal,
            text: String::new(),
        }],
    })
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
    // The libraries: `standard` is the tool's copy by now (the `entia` tool
    // writes it before a check, SPEC.md §1.5.5); any other is not supported.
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
    // The imports of each folder's `imports.shared.entia` and `imports.entia`,
    // and of each file.
    let mut shared: BTreeMap<&str, Vec<Import<'_>>> = BTreeMap::new();
    let mut folder_imports: BTreeMap<&str, Vec<Import<'_>>> = BTreeMap::new();
    let mut file_imports: BTreeMap<&str, Vec<Import<'_>>> = BTreeMap::new();
    for source in sources {
        let path = source.file.path;
        let place = match path.rsplit('/').next() {
            Some(SHARED_IMPORTS_FILE) => Place::Shared,
            Some(IMPORTS_FILE) => Place::Folder,
            _ => Place::File,
        };
        let imports: Vec<Import<'_>> = source
            .file
            .syntax
            .imports
            .iter()
            .map(|entry| Import {
                path,
                entry,
                place,
                used: std::cell::Cell::new(false),
            })
            .collect();
        match place {
            Place::Shared => shared.insert(folder_of(path), imports),
            Place::Folder => folder_imports.insert(folder_of(path), imports),
            Place::File => file_imports.insert(path, imports),
        };
    }
    // What each place sees above it: a file its folder's `imports.entia`,
    // and every place the `imports.shared.entia` of its folder and of the
    // folders above (an `imports.shared.entia` only those above it).
    let above = |path: &str, place: Place| -> Vec<&Import<'_>> {
        let folder = folder_of(path);
        let mut seen: Vec<&Import<'_>> = Vec::new();
        if place == Place::File {
            seen.extend(folder_imports.get(folder).into_iter().flatten());
        }
        for (i, up) in ancestors(folder).into_iter().enumerate() {
            if place == Place::Shared && i == 0 {
                continue;
            }
            seen.extend(shared.get(up).into_iter().flatten());
        }
        seen
    };
    // Unknown and repeated imports.
    let all = shared
        .values()
        .chain(folder_imports.values())
        .chain(file_imports.values());
    for list in all {
        let mut seen: BTreeSet<Target> = BTreeSet::new();
        if let Some(first) = list.first() {
            for import in above(first.path, first.place) {
                seen.insert(Target::of_import(import.entry));
            }
        }
        for import in list {
            let entry = import.entry;
            let folder = entry.folder_text();
            let target = Target::of_import(entry);
            if !seen.insert(target.clone()) {
                out.push(
                    Diagnostic::new(
                        Code::DuplicateImport,
                        import.path,
                        entry.span,
                        format!("`{}` of `{folder}` is imported already", target.entry()),
                    )
                    .with_expected("each declaration imported once")
                    .with_found(target.named())
                    .with_fix(remove_fix(entry)),
                );
                import.used.set(true);
                continue;
            }
            let folder_span = Span {
                start: entry.folder[0].span.start,
                end: entry.folder[entry.folder.len() - 1].span.end,
            };
            if !declared.folders.contains(&folder) || folder.is_empty() {
                let candidates = declared
                    .folders
                    .iter()
                    .filter(|f| !f.is_empty())
                    .map(String::as_str);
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
            if !declared.all.contains(&target) {
                out.push(unknown_entry(import.path, entry, &target, &declared));
                import.used.set(true);
            }
        }
    }
    // The uses.
    for source in sources {
        let path = source.file.path;
        if matches!(
            path.rsplit('/').next(),
            Some(IMPORTS_FILE | SHARED_IMPORTS_FILE)
        ) {
            continue;
        }
        let folder = dotted(folder_of(path));
        let mut visible: Vec<&Import<'_>> = file_imports.get(path).into_iter().flatten().collect();
        visible.extend(above(path, Place::File));
        let mut reported: BTreeSet<Target> = BTreeSet::new();
        let mut found = references(source, &declared, choices);
        // Each declaration is reported at its first use.
        found.sort_by_key(|r| r.span.start);
        for reference in found {
            let target = reference.target;
            if target.origin == folder {
                continue;
            }
            if let Some(import) = visible
                .iter()
                .find(|i| Target::of_import(i.entry) == target)
            {
                import.used.set(true);
                continue;
            }
            if !reported.insert(target.clone()) {
                continue;
            }
            let entry = target.entry();
            let block = target.block();
            let mut diagnostic = Diagnostic::new(
                Code::NotImported,
                path,
                reference.span,
                if target.origin.is_empty() {
                    format!(
                        "`{entry}` is declared in the program's root folder, which cannot be \
                         imported from; move it into a folder"
                    )
                } else {
                    format!(
                        "`{entry}` of `{origin}` is not imported; add `{entry}` to an `import {origin} {{ }}` \
                         block (in the folder's imports.entia, or at the top of this file)",
                        origin = target.origin
                    )
                },
            )
            .with_expected(block.clone())
            .with_found(entry.clone());
            if !target.origin.is_empty() {
                let start = Position { line: 1, column: 1 };
                diagnostic = diagnostic.with_fix(Some(Fix {
                    title: format!("add `{entry}` of `{}`", target.origin),
                    edits: vec![Edit {
                        span: Span { start, end: start },
                        text: format!("{block}\n"),
                    }],
                }));
            }
            out.push(diagnostic);
        }
    }
    // Unused imports only in a program without any other error.
    if unused && out.is_empty() {
        for import in shared
            .values()
            .chain(folder_imports.values())
            .chain(file_imports.values())
            .flatten()
        {
            if import.used.get() {
                continue;
            }
            let entry = import.entry;
            let target = Target::of_import(entry);
            let scope = match import.place {
                Place::Shared => "this folder or a folder below it",
                Place::Folder => "this folder",
                Place::File => "this file",
            };
            out.push(
                Diagnostic::new(
                    Code::UnusedImport,
                    import.path,
                    entry.span,
                    format!(
                        "nothing in {scope} uses `{}` of `{}`; remove this import",
                        target.entry(),
                        target.origin
                    ),
                )
                .with_expected("an import that is used")
                .with_found(target.named())
                .with_fix(remove_fix(entry)),
            );
        }
    }
    out
}

/// `E0264` for an entry its folder does not declare, with a fix to the
/// declaration it most likely means: the one of the same name (another
/// concept, other parameter types), else the closest name of its concept.
fn unknown_entry(
    path: &str,
    entry: &ImportEntry,
    target: &Target,
    declared: &Declared,
) -> Diagnostic {
    let of_folder: Vec<&Target> = declared
        .all
        .iter()
        .filter(|t| t.origin == target.origin)
        .collect();
    let same_name: Vec<&Target> = of_folder
        .iter()
        .copied()
        .filter(|t| t.name == target.name)
        .collect();
    // A case of an enumeration comes with its enumeration (SPEC.md
    // §7.53.6).
    let enumeration = declared.constants.get(&target.name).filter(|t| {
        t.concept == "enumeration" && t.origin == target.origin && target.concept == "constant"
    });
    let suggestion: Option<String> = match same_name.as_slice() {
        _ if enumeration.is_some() => enumeration.map(|t| t.entry()),
        [one] => Some(one.entry()),
        [] => {
            let names = of_folder
                .iter()
                .filter(|t| t.concept == target.concept)
                .map(|t| t.name.as_str());
            closest(&target.name, names).and_then(|name| {
                let found: Vec<&Target> = of_folder
                    .iter()
                    .copied()
                    .filter(|t| t.concept == target.concept && t.name == name)
                    .collect();
                match found.as_slice() {
                    [one] => Some(one.entry()),
                    _ => None,
                }
            })
        }
        _ => None,
    };
    let expected = if same_name.len() > 1 {
        let list: Vec<String> = same_name
            .iter()
            .map(|t| format!("`{}`", t.entry()))
            .collect();
        list.join(" or ")
    } else {
        format!("a declaration of `{}`", target.origin)
    };
    let message = match enumeration {
        Some(of) => format!(
            "`{}` is a case of an enumeration and comes with it: import `{}`",
            target.name,
            of.entry()
        ),
        None => match same_name.as_slice() {
            // `value AuditOption` of an enumeration (SPEC.md §7.53.6).
            [one] if one.concept == "enumeration" => format!(
                "`{}` is an enumeration of `{}`: import `{}`",
                target.name,
                target.origin,
                one.entry()
            ),
            _ => format!("`{}` declares no `{}`", target.origin, target.entry()),
        },
    };
    Diagnostic::new(Code::UnknownImport, path, entry.span, message)
        .with_expected(expected)
        .with_found(target.entry())
        .with_fix(suggestion.map(|text| Fix::replace(entry.span, text)))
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

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("entia-imports-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (path, text) in files {
            let path = dir.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    /// Regression (Windows): a tool built from a checkout with `\r\n` line
    /// endings carries them in its copy of `standard`, while the folder it
    /// wrote or a checkout with `\n` has the other kind. Neither is a
    /// difference (SPEC.md §1.5.5).
    #[test]
    fn line_endings_are_no_difference() {
        let carried = [
            ("standard/Int.value.entia", "intrinsic value Int {\r\n}\r\n"),
            ("standard/text/trim.function.String.entia", "a\r\nb\n"),
        ];
        let disk = folder(
            "lf",
            &[
                ("Int.value.entia", "intrinsic value Int {\n}\n"),
                ("text/trim.function.String.entia", "a\nb\n"),
            ],
        );
        assert_eq!(difference(&disk, carried.iter().copied()), None);
        let lf = [
            ("standard/Int.value.entia", "intrinsic value Int {\n}\n"),
            ("standard/text/trim.function.String.entia", "a\nb\n"),
        ];
        let crlf = folder(
            "crlf",
            &[
                ("Int.value.entia", "intrinsic value Int {\r\n}\r\n"),
                ("text/trim.function.String.entia", "a\r\nb\r\n"),
            ],
        );
        assert_eq!(difference(&crlf, lf.iter().copied()), None);
        let _ = std::fs::remove_dir_all(disk);
        let _ = std::fs::remove_dir_all(crlf);
    }

    #[test]
    fn a_changed_missing_or_extra_file_is_a_difference() {
        let carried = [
            ("standard/Int.value.entia", "value\n"),
            ("standard/b.entia", "b\n"),
        ];
        let changed = folder(
            "changed",
            &[("Int.value.entia", "other\n"), ("b.entia", "b\n")],
        );
        assert_eq!(
            difference(&changed, carried.iter().copied()),
            Some("Int.value.entia".to_string())
        );
        let missing = folder("missing", &[("Int.value.entia", "value\n")]);
        assert_eq!(
            difference(&missing, carried.iter().copied()),
            Some("b.entia".to_string())
        );
        let extra = folder(
            "extra",
            &[
                ("Int.value.entia", "value\n"),
                ("b.entia", "b\n"),
                ("c.entia", "c\n"),
            ],
        );
        assert_eq!(
            difference(&extra, carried.iter().copied()),
            Some("c.entia".to_string())
        );
        for dir in [changed, missing, extra] {
            let _ = std::fs::remove_dir_all(dir);
        }
    }

    /// What `entia library add standard` writes has `\n` line endings.
    #[test]
    fn written_standard_has_lf_line_endings() {
        assert!(standard_files().all(|(_, text)| !text.contains('\r')));
        assert!(standard_files().count() > 0);
    }
}
