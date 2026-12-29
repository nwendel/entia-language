//! Which declaration a name means (SPEC.md §1.5.3). A file sees the
//! declarations of its own folder and those it imports, and no others, so a
//! name is taken only where a file sees what has it. A program may therefore
//! declare what a library declares too, in the folders that do not import
//! that.
//!
//! Everything after the syntax keeps declarations by their names. So a
//! declaration of the program whose name a library has too is known by that
//! name and [`OTHER`], from the lowering on ([`lower`]): each use is resolved
//! once, here, by what its file sees.

use crate::File;
use crate::imports::{IMPORTS_FILE, SHARED_IMPORTS_FILE, STANDARD};
use entia_diagnostics::{OTHER, written};
use entia_syntax::ast::{DeclKind, ImportEntry, SourceFile, entry_text};
use entia_syntax::syntax_kind::SyntaxToken;
use entia_syntax::{ParsedFile, SyntaxKind, SyntaxNode, ast};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

/// Where the files of the libraries are in a program.
pub(crate) const LIBRARIES: &str = ".entia/libraries/";

/// What `Name.name(...)` may be a constructor or an operation of.
const OPERATED: [&str; 3] = ["effect", "aggregate", "entity"];

/// The folder of a file, `/`-separated; empty for the root folder.
pub(crate) fn folder_of(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(folder, _)| folder)
}

pub use entia_syntax::ast::operator_of_word;

/// Whether `word` is a word of the language and so no name (SPEC.md §2.4).
pub fn is_keyword(word: &str) -> bool {
    entia_syntax::Keyword::from_word(word).is_some()
}

/// `sales.pricing` for `sales/pricing`.
pub(crate) fn dotted(folder: &str) -> String {
    folder.replace('/', ".")
}

/// The folders from `folder` up to the root folder, `folder` first.
pub(crate) fn ancestors(folder: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(folder), |at| (!at.is_empty()).then(|| folder_of(at)))
}

/// One declaration as an import names it: where it is, its concept, its
/// name, and for a function or an operator the types of its parameters
/// by their names (SPEC.md §1.5.1).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Target {
    /// A folder of the program, in its dotted form, or one of a library.
    pub(crate) origin: String,
    pub(crate) concept: String,
    /// An operator without its quotes.
    pub(crate) name: String,
    pub(crate) params: Option<Vec<String>>,
}

impl Target {
    /// `operator "+"(Int, Int)`.
    pub(crate) fn entry(&self) -> String {
        let params: Option<Vec<&str>> = self
            .params
            .as_ref()
            .map(|p| p.iter().map(String::as_str).collect());
        entry_text(&self.concept, &self.name, params.as_deref())
    }

    /// The `import` block that imports it, as the formatter writes it:
    /// `import standard {` / `    operator "+"(Int, Int)` / `}`.
    pub(crate) fn block(&self) -> String {
        format!("import {} {{\n    {}\n}}", self.origin, self.entry())
    }

    /// `operator "+"(Int, Int) of standard`.
    pub(crate) fn named(&self) -> String {
        format!("{} of {}", self.entry(), self.origin)
    }

    pub(crate) fn of_import(entry: &ImportEntry) -> Target {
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

    /// Whether a library declares it.
    pub(crate) fn of_library(&self) -> bool {
        self.origin.split('.').next() == Some(STANDARD)
    }
}

/// The names that are not told apart by more than themselves: two of one
/// space cannot both be seen (SPEC.md §1.5.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Space {
    /// Every name that begins with an upper case letter: values, shapes,
    /// states, entities, aggregates, enumerations, types and effects.
    Upper,
    /// `Int.zero`.
    Constant,
    /// The functions, which several parameter types tell apart; and the
    /// commands and the constants on their own, which nothing does.
    Function,
    Operator,
}

fn space_of(target: &Target) -> Space {
    match target.concept.as_str() {
        "constant" if !target.name.contains('.') => Space::Function,
        "constant" => Space::Constant,
        "function" | "command" => Space::Function,
        "operator" => Space::Operator,
        _ => Space::Upper,
    }
}

/// A declaration, and what tells it from others of its name.
#[derive(Debug, Clone)]
pub(crate) struct Declaration {
    pub(crate) target: Target,
    pub(crate) path: String,
    /// The place of its name; `None` for one of a library.
    pub(crate) span: Option<entia_diagnostics::Span>,
    /// The type parameters of a function or an operator.
    type_parameters: Vec<String>,
    /// The names the checker knows a function by.
    keys: Vec<String>,
}

/// What one file declares, as imports name it.
fn declared_in(origin: &str, path: &str, syntax: &SourceFile, library: bool) -> Vec<Declaration> {
    let one = |concept: &str, name: &ast::Name| Declaration {
        target: Target {
            origin: origin.to_string(),
            concept: concept.to_string(),
            name: written(&name.text).to_string(),
            params: None,
        },
        path: path.to_string(),
        span: (!library).then_some(name.span),
        type_parameters: Vec::new(),
        keys: Vec::new(),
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
        let found = one(concept, name);
        return vec![found];
    }
    if let Some(of) = &syntax.intrinsic_type {
        return vec![one("type", &of.name)];
    }
    // An effect brings its operations, which have no entries of their
    // own (SPEC.md §7.26.2).
    if let Some(effect) = &syntax.effect {
        return vec![one("effect", &effect.name)];
    }
    // A constant is imported by its own entry, `constant Int.zero`
    // (SPEC.md §7.42.4).
    if let Some(constant) = &syntax.constant {
        let mut found = one("constant", &constant.name);
        if let Some(owner) = &constant.owner {
            found.target.name = format!("{}.{}", written(&owner.text), found.target.name);
        }
        return vec![found];
    }
    if let Some(command) = &syntax.command {
        return vec![one("command", &command.name)];
    }
    if let Some(function) = &syntax.function {
        let (concept, name) = match &function.operator {
            Some(operator) => ("operator", operator.text.clone()),
            None => (
                "function",
                ast::called_name(written(&function.name.text)).to_string(),
            ),
        };
        let mut found = one(concept, &function.name);
        found.target.name = name;
        found.target.params = Some(
            (function.params.iter())
                .map(|p| written(&p.ty.name.text).to_string())
                .collect(),
        );
        found.type_parameters = (function.type_parameters.iter())
            .map(|t| written(&t.name.text).to_string())
            .collect();
        found.keys = vec![function.name.text.clone()];
        // One of the program that a library declares too has no other name.
        if !function.name.text.ends_with(OTHER) {
            found.keys.push(crate::file_stem(path).to_string());
        }
        return vec![found];
    }
    Vec::new()
}

/// What the libraries declare: the same for every program.
fn of_libraries() -> &'static [Declaration] {
    static FOUND: OnceLock<Vec<Declaration>> = OnceLock::new();
    FOUND.get_or_init(|| {
        (crate::standard::FILES.iter())
            .flat_map(|(path, text)| {
                let file = entia_syntax::parse_source(path, text.as_bytes()).lower();
                declared_in(&dotted(folder_of(path)), path, &file, true)
            })
            .collect()
    })
}

/// The names of the libraries, by their space.
fn library_names() -> &'static HashSet<(Space, &'static str)> {
    static FOUND: OnceLock<HashSet<(Space, &'static str)>> = OnceLock::new();
    FOUND.get_or_init(|| {
        (of_libraries().iter())
            .map(|d| (space_of(&d.target), d.target.name.as_str()))
            .collect()
    })
}

/// The names of the files of the libraries' functions and operators.
fn library_stems() -> &'static HashSet<&'static str> {
    static FOUND: OnceLock<HashSet<&'static str>> = OnceLock::new();
    FOUND.get_or_init(|| {
        (of_libraries().iter())
            .filter(|d| d.target.params.is_some())
            .map(|d| crate::file_stem(&d.path))
            .collect()
    })
}

/// Whether the program declares a function or a command called `name`.
pub(crate) fn declares(files: &[File<'_>], name: &str) -> bool {
    (files
        .iter()
        .filter(|file| !file.path.starts_with(LIBRARIES)))
    .any(|file| {
        if file.syntax.constant.is_some() {
            return false;
        }
        let function = file.syntax.function.as_ref().map(|f| &f.name);
        let of = function.or(file.syntax.command.as_ref().map(|c| &c.name));
        of.is_some_and(|of| ast::called_name(&of.text) == name)
    })
}

/// Whether a library has a function of this name.
pub(crate) fn is_library_function(name: &str) -> bool {
    library_names().contains(&(Space::Function, name))
}

/// The declarations of a program and of the libraries, and which of them each
/// file sees.
#[derive(Default)]
pub(crate) struct Names {
    /// The folders of the program and of the libraries, by their dotted
    /// form; the root folder is `""`.
    pub(crate) folders: BTreeSet<String>,
    declared: Vec<Declaration>,
    /// The declarations of each name: those of the program, then those of
    /// the libraries.
    by_name: HashMap<(Space, String), Vec<usize>>,
    /// The function or operator of each key the checker knows one by.
    keys: HashMap<String, usize>,
    /// The cases of enumerations, by `AuditOption.never`: their enumerations.
    cases: HashMap<String, Vec<usize>>,
    /// What each file imports itself, by its path, and what `imports.entia`
    /// and `imports.shared.entia` import, by their folders.
    of_files: HashMap<String, HashSet<Target>>,
    of_folders: HashMap<String, HashSet<Target>>,
    of_shared: HashMap<String, HashSet<Target>>,
}

impl Names {
    pub(crate) fn new<'f>(files: impl IntoIterator<Item = File<'f>>) -> Names {
        let mut names = Names::default();
        for file in files {
            if file.path.starts_with(LIBRARIES) {
                continue;
            }
            let folder = folder_of(file.path);
            let origin = dotted(folder);
            for found in declared_in(&origin, file.path, file.syntax, false) {
                let at = names.add(found);
                // The cases of an enumeration are used through its entry.
                let decl = file.syntax.decl.as_ref();
                if let Some(enumeration) = decl.and_then(|d| d.enumeration.as_ref()) {
                    let own = names.declared[at].target.name.clone();
                    for case in &enumeration.cases {
                        let case = format!("{own}.{}", written(&case.name.text));
                        names.cases.entry(case).or_default().push(at);
                    }
                }
            }
            names.folders.insert(origin);
            if file.syntax.imports.is_empty() {
                continue;
            }
            let targets = file.syntax.imports.iter().map(Target::of_import);
            let place = match file.path.rsplit('/').next() {
                Some(IMPORTS_FILE) => names.of_folders.entry(folder.to_string()),
                Some(SHARED_IMPORTS_FILE) => names.of_shared.entry(folder.to_string()),
                _ => names.of_files.entry(file.path.to_string()),
            };
            place.or_default().extend(targets);
        }
        for found in of_libraries() {
            names.folders.insert(found.target.origin.clone());
            names.add(found.clone());
        }
        names
    }

    fn add(&mut self, found: Declaration) -> usize {
        let at = self.declared.len();
        for key in &found.keys {
            self.keys.entry(key.clone()).or_insert(at);
        }
        let space = space_of(&found.target);
        (self.by_name)
            .entry((space, found.target.name.clone()))
            .or_default()
            .push(at);
        self.declared.push(found);
        at
    }

    /// Every declaration an import can name.
    pub(crate) fn all(&self) -> impl Iterator<Item = &Target> {
        (self.declared.iter())
            .map(|d| &d.target)
            .filter(|t| t.concept != "command")
    }

    pub(crate) fn declares(&self, target: &Target) -> bool {
        self.of(space_of(target), &target.name)
            .any(|d| d.target == *target)
    }

    /// The declarations with this name.
    fn of(&self, space: Space, name: &str) -> impl Iterator<Item = &Declaration> {
        (self.by_name.get(&(space, name.to_string())).into_iter())
            .flatten()
            .map(|at| &self.declared[*at])
    }

    /// Whether a file sees a declaration (SPEC.md §1.5): one of its folder,
    /// or one it imports. A file of a library sees all of the library.
    pub(crate) fn sees(&self, path: &str, target: &Target) -> bool {
        if path.starts_with(LIBRARIES) {
            return target.of_library();
        }
        let folder = folder_of(path);
        let imports = |of: &HashMap<String, HashSet<Target>>, at: &str| {
            of.get(at).is_some_and(|targets| targets.contains(target))
        };
        // Every file calls every command (SPEC.md §7.52.3).
        target.concept == "command"
            || target.origin == dotted(folder)
            || imports(&self.of_files, path)
            || imports(&self.of_folders, folder)
            || !self.of_shared.is_empty()
                && ancestors(folder).any(|at| imports(&self.of_shared, at))
    }

    /// Of several declarations the one a file means: one of its own folder,
    /// or one it imports. Of those it does not see, one that it can import,
    /// the program's first.
    fn meant<'d>(
        &self,
        path: &str,
        of: impl Iterator<Item = &'d Declaration>,
    ) -> Option<&'d Declaration> {
        let own = dotted(folder_of(path));
        let library = path.starts_with(LIBRARIES);
        of.enumerate()
            .min_by_key(|(at, d)| {
                let rank = match &d.target {
                    t if !library && t.origin == own => 0,
                    t if self.sees(path, t) => 1,
                    t if t.origin.is_empty() => 3,
                    _ => 2,
                };
                (rank, *at)
            })
            .map(|(_, d)| d)
    }

    /// What a name with an upper case letter means in a file.
    pub(crate) fn upper(&self, path: &str, name: &str) -> Option<&Declaration> {
        self.meant(path, self.of(Space::Upper, name))
    }

    /// Whether a file sees a type, a shape or an effect of this name.
    pub(crate) fn sees_upper(&self, path: &str, name: &str) -> bool {
        self.of(Space::Upper, written(name))
            .any(|d| self.sees(path, &d.target))
    }

    /// What the name `token`, with an upper case letter, means where it stands. Of
    /// what the file does not see, that is what fits the place: an effect in a
    /// `uses`, a shape as a limit, the type of a constant before its dot.
    pub(crate) fn at(&self, path: &str, token: &SyntaxToken) -> Option<&Declaration> {
        let (name, node) = (token.text(), token.parent());
        let means = self.upper(path, name)?;
        let Some(node) = node.filter(|_| !self.sees(path, &means.target)) else {
            return Some(means);
        };
        let fits: &[&str] = match node.kind() {
            SyntaxKind::ConstantExpr => {
                let constant = first_token(&node, SyntaxKind::LowerName)?;
                return self.owner(path, name, constant.text());
            }
            SyntaxKind::UsesEntry => &["effect"],
            SyntaxKind::OperationCallExpr => &OPERATED,
            SyntaxKind::TypeParameter => &["shape"],
            _ => return Some(means),
        };
        let fitting = (self.of(Space::Upper, name)).filter(|d| fits.contains(&&*d.target.concept));
        self.meant(path, fitting).or(Some(means))
    }

    /// The type that `owner` is in `owner.name`: the one of this name that the
    /// file sees, or else the one of a constant that it sees; and where it sees
    /// neither, one that it can import.
    pub(crate) fn owner(&self, path: &str, owner: &str, name: &str) -> Option<&Declaration> {
        let means = self.upper(path, owner)?;
        if self.sees(path, &means.target) {
            return Some(means);
        }
        let full = format!("{owner}.{name}");
        let seen = self
            .of(Space::Constant, &full)
            .find(|d| self.sees(path, &d.target))
            .and_then(|d| self.upper(&self.home(d), owner));
        seen.or(Some(means))
    }

    /// Whether the type that `owner` is in `owner.name` has no operations or
    /// constructors: a value, a type of the library.
    pub(crate) fn has_only_constants(&self, path: &str, owner: &str, name: &str) -> bool {
        let operated = |d: &Declaration| OPERATED.contains(&&*d.target.concept);
        (self.owner(path, owner, name)).is_some_and(|means| {
            !operated(means)
                && (self.sees(path, &means.target) || !self.of(Space::Upper, owner).any(operated))
        })
    }

    /// What `owner.name` means in a file: a constant, or the enumeration that
    /// it is a case of (SPEC.md §7.42.4, §7.53.6).
    pub(crate) fn constant(&self, path: &str, owner: &str, name: &str) -> Option<&Declaration> {
        let full = format!("{owner}.{name}");
        let owner = &self.owner(path, owner, name)?.target;
        let case = (self.cases.get(&full).into_iter().flatten())
            .map(|at| &self.declared[*at])
            .find(|d| d.target == *owner);
        if case.is_some() {
            return case;
        }
        let of_owner = self.of(Space::Constant, &full).filter(|d| {
            let its = d.target.name.split('.').next().unwrap_or_default();
            (self.upper(&self.home(d), its)).is_some_and(|its| its.target == *owner)
        });
        self.meant(path, of_owner)
    }

    /// What an import could name besides `target` that a file cannot tell from
    /// it.
    pub(crate) fn others_of(&self, target: &Target) -> impl Iterator<Item = &Target> {
        let space = space_of(target);
        let mine = self.of(space, &target.name).find(|d| d.target == *target);
        (self.of(space, &target.name))
            .filter(move |d| {
                !d.target.origin.is_empty()
                    && d.target.concept != "command"
                    && d.target.origin != target.origin
                    && mine.is_some_and(|mine| self.alike(mine, d))
            })
            .map(|d| &d.target)
    }

    /// The path that says what a declaration sees.
    fn home(&self, d: &Declaration) -> String {
        match d.target.of_library() {
            true => format!("{LIBRARIES}{}", d.path),
            false => d.path.clone(),
        }
    }

    /// The enumeration of `origin` that has the case `name`.
    pub(crate) fn enumeration_of(&self, origin: &str, name: &str) -> Option<&Target> {
        (self.cases.get(name).into_iter().flatten())
            .map(|at| &self.declared[*at].target)
            .find(|t| t.origin == origin)
    }

    /// The function or operator the checker knows by `key`.
    pub(crate) fn keyed(&self, key: &str) -> Option<&Target> {
        self.keys.get(key).map(|at| &self.declared[*at].target)
    }

    /// The file of the function or operator the checker knows by `key`.
    pub(crate) fn path_of(&self, key: &str) -> Option<&str> {
        self.keys
            .get(key)
            .map(|at| self.declared[*at].path.as_str())
    }

    /// Whether a file sees the function or operator `key`.
    pub(crate) fn sees_key(&self, path: &str, key: &str) -> bool {
        self.keyed(key).is_some_and(|t| self.sees(path, t))
    }

    /// The function or operator a use without a recorded choice names:
    /// the one of that name with `arity` parameters, when there is one.
    pub(crate) fn only(&self, operator: bool, name: &str, arity: Option<usize>) -> Option<Target> {
        let space = match operator {
            true => Space::Operator,
            false => Space::Function,
        };
        let mut found = self.of(space, name).filter(|d| {
            let params = d.target.params.as_ref();
            params.is_some_and(|p| arity.is_none_or(|n| p.len() == n))
        });
        let one = found.next()?;
        found.next().is_none().then(|| one.target.clone())
    }

    /// Whether `path` sees a function of a library of this name.
    fn sees_library_function(&self, path: &str, name: &str) -> bool {
        self.of(Space::Function, name)
            .any(|d| d.target.of_library() && self.sees(path, &d.target))
    }

    /// Whether a call of `name` in `path` is of a library's function: the file
    /// sees that one, or the program has none.
    pub(crate) fn means_library(&self, path: &str, name: &str) -> bool {
        self.sees_library_function(path, name)
            || !(self.of(Space::Function, name))
                .any(|d| !d.target.of_library() && d.target.concept != "constant")
    }

    /// The constant on its own that `name` means in a file, where nothing in
    /// the body has that name (SPEC.md §7.42.3). In `name(a)`, which is
    /// `called`, a function goes first, and of what the file does not see any.
    pub(crate) fn constant_alone(
        &self,
        path: &str,
        name: &str,
        called: bool,
    ) -> Option<&Declaration> {
        let is_constant = |d: &Declaration| d.target.concept == "constant";
        self.meant(path, self.of(Space::Function, name))
            .filter(|d| is_constant(d))
            .filter(|d| {
                let seen = self.sees(path, &d.target);
                let other = |d: &Declaration| !seen || self.sees(path, &d.target);
                let mut functions = self.of(Space::Function, name).filter(|d| !is_constant(d));
                !called || !functions.any(other)
            })
    }

    /// The constants on their own that a file sees.
    pub(crate) fn constants_alone(&self, path: &str) -> impl Iterator<Item = &str> {
        (self.declared.iter())
            .map(|d| &d.target)
            .filter(|t| t.concept == "constant" && space_of(t) == Space::Function)
            .filter(move |t| self.sees(path, t))
            .map(|t| t.name.as_str())
    }

    /// The commands of the program that a call in `path` can name: those with
    /// the name of a function of a library only where the file does not see
    /// that function (SPEC.md §1.5.3).
    pub(crate) fn is_command(&self, path: &str, name: &str) -> bool {
        self.of(Space::Function, name)
            .any(|d| d.target.concept == "command")
            && !(is_library_function(name) && self.sees_library_function(path, name))
    }

    /// The type a parameter's type is: what tells two functions of a name apart.
    fn param_type(&self, d: &Declaration, name: &str) -> Option<&Target> {
        if d.type_parameters.iter().any(|t| t == name) {
            return None;
        }
        Some(&self.upper(&self.home(d), name)?.target)
    }

    /// Whether a file that sees both `a` and `b` could not tell them apart.
    fn alike(&self, a: &Declaration, b: &Declaration) -> bool {
        let space = space_of(&a.target);
        if space != space_of(&b.target) || a.target.name != b.target.name {
            return false;
        }
        match (space, &a.target.params, &b.target.params) {
            (Space::Upper, ..) => true,
            (Space::Constant, ..) => {
                let owner = |d: &Declaration| {
                    let own = d.target.name.split('.').next()?;
                    Some(self.upper(&self.home(d), own)?.target.clone())
                };
                owner(a) == owner(b)
            }
            (Space::Operator, Some(p), Some(q)) => {
                p.len() == q.len()
                    && (p == q || a.type_parameters.is_empty() && b.type_parameters.is_empty())
                    && (p.iter().zip(q))
                        .all(|(x, y)| self.param_type(a, x) == self.param_type(b, y))
            }
            // One without parameters shares its name with no other (SPEC.md
            // §7.24.5).
            (_, Some(p), Some(q)) => {
                p.is_empty()
                    || q.is_empty()
                    || p == q
                        && (p.iter().zip(q))
                            .all(|(x, y)| self.param_type(a, x) == self.param_type(b, y))
            }
            // A command or a constant, and a function.
            _ => true,
        }
    }

    /// What a file sees besides `import` that it cannot be told from: a
    /// declaration of its folder, or one of the other imports it sees.
    pub(crate) fn clash<'n>(
        &'n self,
        path: &str,
        import: &Target,
        others: &[&Target],
    ) -> Option<&'n Declaration> {
        let space = space_of(import);
        let mine = (self.of(space, &import.name)).find(|d| d.target == *import)?;
        let own = dotted(folder_of(path));
        (self.of(space, &import.name)).find(|d| {
            d.target != *import
                && (d.target.origin == own || others.contains(&&d.target))
                && self.alike(mine, d)
        })
    }
}

/// The files of a program lowered together (SPEC.md §7.24.5): functions that
/// share a name are told apart, and so are the declarations of the program
/// from those of a library with the same name; and the names that mean a
/// constant on its own are uses of it (SPEC.md §7.42.3).
pub fn lower(files: &[&ParsedFile]) -> Vec<SourceFile> {
    let mut out = told_apart(files);
    crate::alone::resolve(files, &mut out);
    out
}

fn told_apart(files: &[&ParsedFile]) -> Vec<SourceFile> {
    let of_program = |f: &ParsedFile| !f.file.starts_with(LIBRARIES);
    let mut shared = ast::shared_function_names(files.iter().map(|f| f.stem()));
    // One beside others of a library, also where nothing uses those, is one of
    // several too.
    for file in files {
        let called = ast::called_name(file.stem());
        let mut others = (library_stems().iter())
            .filter(|stem| ast::called_name(stem) == called)
            .filter(|stem| of_program(file) || **stem != file.stem());
        if !shared.iter().any(|s| s == called) && others.next().is_some() {
            shared.push(called.to_string());
        }
    }
    let none = HashMap::new();
    let mut out: Vec<SourceFile> = (files.iter())
        .map(|f| f.lower_among(&shared, &none))
        .collect();
    // Whether a library has the name too.
    let taken = |f: &ParsedFile, syntax: &SourceFile| {
        declared_in("", &f.file, syntax, false).iter().any(|d| {
            let space = space_of(&d.target);
            match d.target.params {
                Some(_) => library_stems().contains(f.stem()),
                None => {
                    space != Space::Function
                        && library_names().contains(&(space, d.target.name.as_str()))
                }
            }
        })
    };
    let any = (files.iter().zip(&out)).any(|(f, s)| of_program(f) && taken(f, s));
    // A type parameter may have a name that its file does not see.
    let of_types: HashSet<&str> = (out.iter())
        .filter_map(|syntax| Some(syntax.decl.as_ref()?.name.as_ref()?.text.as_str()))
        .collect();
    let hides = |syntax: &SourceFile| {
        let of_decl = syntax.decl.iter().flat_map(|d| &d.type_parameters);
        let of_function = syntax.function.iter().flat_map(|f| &f.type_parameters);
        let mut names = of_decl.chain(of_function).map(|t| t.name.text.as_str());
        names.any(|t| of_types.contains(t) || library_names().contains(&(Space::Upper, t)))
    };
    if !any && !(files.iter().zip(&out)).any(|(f, syntax)| of_program(f) && hides(syntax)) {
        return out;
    }
    let names = Names::new((files.iter().zip(&out)).map(|(f, syntax)| File {
        path: &f.file,
        syntax,
    }));
    let marks: Vec<HashMap<usize, usize>> = (files.iter())
        .map(|f| match of_program(f) {
            true => others(f, &names),
            false => HashMap::new(),
        })
        .collect();
    for ((file, marks), out) in files.iter().zip(&marks).zip(&mut out) {
        if !marks.is_empty() {
            *out = file.lower_among(&shared, marks);
        }
        if let Some(function) = &mut out.function
            && out.constant.is_none()
            && of_program(file)
            && library_stems().contains(file.stem())
        {
            function.name.text = format!("{}{OTHER}", file.stem());
        }
    }
    out
}

/// The names of the type parameters that a file declares, where they are.
fn type_parameters(tree: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    tree.descendants()
        .filter(|n| n.kind() == SyntaxKind::TypeParameter)
        .filter_map(|n| first_token(&n, SyntaxKind::UpperName))
}

pub(crate) fn first_token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|e| e.into_token())
        .find(|t| t.kind() == kind)
}

/// Where a file names a declaration of the program that a library has the
/// name of; or, with one mark more, a type parameter of its own with the name
/// of what it does not see.
fn others(file: &ParsedFile, names: &Names) -> HashMap<usize, usize> {
    let tree = file.syntax();
    let path = file.file.as_str();
    let own: HashSet<String> = type_parameters(&tree)
        .map(|t| t.text().to_string())
        .collect();
    let mut out = HashMap::new();
    for node in tree.descendants() {
        let states = matches!(
            node.kind(),
            SyntaxKind::ImportDecl
                | SyntaxKind::ImportEntry
                | SyntaxKind::StateCase
                | SyntaxKind::StateSet
                | SyntaxKind::Transition
        );
        if states {
            continue;
        }
        let tokens = node.children_with_tokens().filter_map(|e| e.into_token());
        for token in tokens.filter(|t| t.kind() == SyntaxKind::UpperName) {
            let name = token.text();
            let marks = match own.contains(name) && !names.sees_upper(path, name) {
                true if names.of(Space::Upper, name).next().is_some() => 2,
                true => 0,
                false => {
                    let other = library_names().contains(&(Space::Upper, name))
                        && (names.at(path, &token)).is_some_and(|d| !d.target.of_library());
                    usize::from(other)
                }
            };
            if marks > 0 {
                out.insert(usize::from(token.text_range().start()), marks);
            }
        }
        if !matches!(
            node.kind(),
            SyntaxKind::ConstantExpr | SyntaxKind::OperationCallExpr | SyntaxKind::ConstantDecl
        ) {
            continue;
        }
        let Some(owner) = first_token(&node, SyntaxKind::UpperName) else {
            continue;
        };
        let name = (node.children_with_tokens().filter_map(|e| e.into_token()))
            .skip_while(|t| t.kind() != SyntaxKind::UpperName)
            .find(|t| t.kind() == SyntaxKind::LowerName);
        let Some(name) = name else { continue };
        let full = format!("{}.{}", owner.text(), name.text());
        // Of a type of the library: one of the program has its own name.
        if !library_names().contains(&(Space::Constant, full.as_str()))
            || own.contains(owner.text())
            || (names.at(path, &owner)).is_none_or(|d| !d.target.of_library())
        {
            continue;
        }
        let other = node.kind() == SyntaxKind::ConstantDecl
            || (names.constant(path, owner.text(), name.text()))
                .is_some_and(|d| !d.target.of_library());
        if other {
            out.insert(usize::from(name.text_range().start()), 1);
        }
    }
    out
}
