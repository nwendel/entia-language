//! Name resolution and type checking for values and aggregates (SPEC.md §1.3,
//! §4–§7.3). Runs on the lowered AST of every file; syntax-broken pieces were
//! already dropped there, and the checker skips diagnostics that would only
//! repeat an earlier error (cascade collapsing, SPEC.md §10.1).

mod actions;
mod combination;
mod commands;
pub mod core;
mod dates;
mod enumeration;
mod expansion;
mod functions;
mod generics;
pub mod imports;
pub mod intrinsics;
pub mod levels;
pub mod lower;
pub mod model;
pub mod run;
pub mod standard;
pub mod steps;

use entia_diagnostics::{Code, Diagnostic, Fix, Span};
use entia_syntax::ast::{
    Decl, DeclKind, Dimension, Expr, Field, Name, SourceFile, TypeRef, tests_states,
};
use std::collections::{BTreeMap, HashMap, HashSet};

/// One file of the program: its path relative to the checked directory
/// (`/`-separated) and its lowered syntax. Files are given in path order.
pub struct File<'a> {
    pub path: &'a str,
    pub syntax: &'a SourceFile,
}

/// The files of a program as the checker reads them: each file, and after
/// an enumeration's file one file per case, with the same path, that holds
/// the case's constant (SPEC.md §7.53.3).
pub fn program_files<'a>(
    lowered: impl IntoIterator<Item = (&'a str, &'a SourceFile)>,
) -> Vec<File<'a>> {
    let mut out = Vec::new();
    for (path, syntax) in lowered {
        out.push(File { path, syntax });
        out.extend(syntax.cases.iter().map(|syntax| File { path, syntax }));
    }
    out
}

struct Declared<'a> {
    kind: DeclKind,
    path: &'a str,
    decl: &'a Decl,
}

fn checker<'a>() -> Checker<'a> {
    checker_with(standard::load())
}

fn checker_with<'a>(library: &'static standard::Library) -> Checker<'a> {
    Checker {
        library,
        declared: BTreeMap::new(),
        unknown_ok: HashSet::new(),
        siblings: HashMap::new(),
        stems: HashSet::new(),
        value_order: Vec::new(),
        choice_order: Vec::new(),
        shape_order: Vec::new(),
        refinement_order: Vec::new(),
        sites: Vec::new(),
        refine_sites: Vec::new(),
        carried: Vec::new(),
        each: Vec::new(),
        state_owner: None,
        state_pairs: Vec::new(),
        read_params: usize::MAX,
        invariants: Vec::new(),
        limits: HashMap::new(),
        type_parameters: HashMap::new(),
        witnessing: None,
        agreements: Vec::new(),
        shape_limits: HashMap::new(),
        unusable: HashSet::new(),
        instances: Vec::new(),
        instance_base: 0,
        given: Vec::new(),
        run_name: None,
        checking: None,
        lambdas: Vec::new(),
        kept_types: Vec::new(),
        kept_cases: Vec::new(),
        hidden: Vec::new(),
        standard: false,
        choices: Choices::new(),
        effects: None,
        typed_commands: Vec::new(),
        commands: HashMap::new(),
        command_calls: Vec::new(),
        unreadable_params: Vec::new(),
        calling: None,
        action_data: Vec::new(),
        aggregate_rules: Vec::new(),
        actions: Vec::new(),
        bodies: Vec::new(),
        deletion_rules: Vec::new(),
        loop_slots: HashSet::new(),
        inserted_slots: HashSet::new(),
        made_slots: HashSet::new(),
        held_on_some_paths: HashSet::new(),
        deleted_lets: HashMap::new(),
        arm_paths: Vec::new(),
        loop_floor: 0,
        requests: std::cell::RefCell::new(BTreeMap::new()),
        stand_in_names: HashSet::new(),
        out: Vec::new(),
    }
}

/// The functions of an accepted program in their typed form
/// (SPEC.md §11.3), in path order.
/// The files have their combinations and the values made from values
/// with type parameters already (`expand`); `stand_ins` are those made
/// with a type parameter among their types.
pub(crate) fn typed_functions(files: &[File<'_>], stand_ins: &[(String, Decl)]) -> TypedProgram {
    let mut checker = checker();
    checker.declare(files);
    checker.declare_stand_ins(stand_ins);
    // What a command calls (SPEC.md §7.28.2).
    checker.collect_siblings(files);
    let functions = checker.functions(files);
    let refinements = checker
        .refinement_order
        .iter()
        .map(|name| core::Refinement {
            name: name.to_string(),
            base: checker
                .refined_base(name)
                .expect("an accepted program's refinements resolve"),
        })
        .collect();
    let value_fields = checker
        .value_order
        .iter()
        .chain(&checker.shape_order)
        .map(|name| {
            checker.declared[name]
                .decl
                .fields
                .iter()
                .map(|f| {
                    // A field that keeps a function is the choice of the
                    // run form (SPEC.md §7.50.5).
                    checker
                        .resolve(&f.ty)
                        .expect("an accepted program's types resolve")
                        .kept()
                })
                .collect()
        })
        .collect();
    let aggregate_fields = checker
        .declared
        .iter()
        .filter(|(_, d)| d.decl.kind == DeclKind::Aggregate)
        .map(|(name, d)| {
            let types = d
                .decl
                .fields
                .iter()
                .map(|f| checker.resolve(&f.ty).unwrap_or(core::Ty::Bool))
                .collect();
            (name.to_string(), types)
        })
        .collect();
    // The fields of every aggregate and entity and of each of its states,
    // with their refinements: what checking a value given by an operation
    // reads (SPEC.md §7.37).
    let resolve_all = |fields: &[entia_syntax::ast::Field]| -> Vec<Option<core::Ty>> {
        fields.iter().map(|f| checker.resolve(&f.ty)).collect()
    };
    let refined_shapes = checker
        .declared
        .iter()
        .filter(|(_, d)| matches!(d.decl.kind, DeclKind::Aggregate | DeclKind::Entity))
        .map(|(name, d)| {
            let shape = run::RefinedShape {
                fields: resolve_all(&d.decl.fields),
                states: d
                    .decl
                    .dimensions
                    .iter()
                    .map(|dim| dim.states.iter().map(|s| resolve_all(&s.fields)).collect())
                    .collect(),
            };
            (name.to_string(), shape)
        })
        .collect();
    let param_types = files
        .iter()
        .filter_map(|f| f.syntax.action.as_ref())
        .map(|a| {
            let types = a
                .params
                .iter()
                .map(|p| checker.resolve(&p.ty).unwrap_or(core::Ty::Bool))
                .collect();
            ((a.aggregate.text.clone(), a.name.text.clone()), types)
        })
        .collect();
    TypedProgram {
        refined_shapes,
        aggregate_fields,
        functions,
        commands: std::mem::take(&mut checker.typed_commands),
        action_data: std::mem::take(&mut checker.action_data),
        invariants: std::mem::take(&mut checker.invariants),
        aggregate_rules: std::mem::take(&mut checker.aggregate_rules),
        bodies: std::mem::take(&mut checker.bodies),
        param_types,
        agreements: std::mem::take(&mut checker.agreements),
        refinements,
        value_fields,
        kept: checker.kept_run(),
    }
}

/// What the checker gives the run form (SPEC.md §11.3).
pub(crate) struct TypedProgram {
    pub(crate) functions: Vec<run::Function>,
    pub(crate) commands: Vec<run::Function>,
    pub(crate) action_data: Vec<run::ActionData>,
    pub(crate) invariants: Vec<run::Invariant>,
    pub(crate) aggregate_rules: Vec<functions::rules::TypedRule>,
    pub(crate) bodies: Vec<run::Bodies>,
    /// The types, with their refinements, of the parameters of every
    /// constructor and action, by the name of its aggregate or entity and
    /// its own.
    pub(crate) param_types: HashMap<(String, String), Vec<core::Ty>>,
    pub(crate) agreements: Vec<run::Agreement>,
    pub(crate) refinements: Vec<core::Refinement>,
    pub(crate) value_fields: Vec<Vec<core::Ty>>,
    /// The functions kept in fields of values (SPEC.md §7.50.5).
    pub(crate) kept: functions::KeptRun,
    /// The field types of the aggregates, by name, with their refinements.
    pub(crate) aggregate_fields: HashMap<String, Vec<core::Ty>>,
    /// The aggregates and entities, by name, with their refinements.
    pub(crate) refined_shapes: HashMap<String, run::RefinedShape>,
}

/// The diagnostics and typed functions of a program checked with another
/// standard library than the one built in.
#[cfg(test)]
pub(crate) fn check_functions_with(
    files: &[File<'_>],
    library: &'static standard::Library,
) -> (Vec<Diagnostic>, Vec<run::Function>) {
    let expanded = expand(files, library, false);
    let files = &expanded.files(files)[..];
    let mut checker = checker_with(library);
    checker.declare(files);
    checker.declare_stand_ins(&expanded.stand_ins);
    let functions = checker.functions(files);
    (checker.out, functions)
}

/// The declarations with a body of the standard library, checked as a
/// program is, and their functions in their typed form.
pub(crate) fn check_standard(
    files: &[File<'_>],
    library: &'static standard::Library,
) -> (Vec<Diagnostic>, Vec<run::Function>) {
    let expanded = combination::expand(files);
    let files = &expanded.files(files)[..];
    let instances = expand(files, library, true);
    let files = &instances.files(files)[..];
    let mut checker = checker_with(library);
    checker.standard = true;
    checker.out.extend(expanded.out.iter().cloned());
    checker.out.extend(instances.out.iter().cloned());
    checker.declare(files);
    checker.declare_stand_ins(&instances.stand_ins);
    let functions = checker.functions(files);
    (checker.out, functions)
}

/// A program of nothing but the rules that the operators of the standard
/// library for its own types give what it writes once for a shape those
/// types fit (SPEC.md §7.24.4); a test proves them.
pub fn standard_agreements() -> run::Program {
    let mut checker = checker();
    checker.standard_agreements();
    assert!(checker.out.is_empty(), "{:#?}", checker.out);
    run::Program {
        agreements: std::mem::take(&mut checker.agreements),
        ..Default::default()
    }
}

pub fn check(files: &[File<'_>]) -> Vec<Diagnostic> {
    check_with(files, standard::load())
}

/// Which declaration each use of an operator or a function of a program
/// picked, by its file and the span of the operator or the name: the
/// operator or name used and the key of the declaration (its name, or its
/// file's name when several share it); an empty key when the type
/// parameter's limit gave it (SPEC.md §1.5.3).
pub type Choices = BTreeMap<(String, Span), Vec<(String, String)>>;

/// `check`, and the declarations its uses picked.
pub fn check_with_choices(files: &[File<'_>]) -> (Vec<Diagnostic>, Choices) {
    let expanded = combination::expand(files);
    let files = &expanded.files(files)[..];
    let instances = expand(files, standard::load(), false);
    let files = &instances.files(files)[..];
    let mut checker = checker_with(standard::load());
    checker.out.extend(expanded.out.iter().cloned());
    checker.out.extend(instances.out.iter().cloned());
    checker.intrinsics(files);
    checker.declare(files);
    checker.declare_stand_ins(&instances.stand_ins);
    for file in files {
        if let Some(decl) = &file.syntax.decl {
            checker.decl(file.path, decl);
        }
    }
    checker.recursive_values(files);
    checker.actions(files);
    checker.commands(files);
    checker.functions(files);
    (deduplicated(checker.out, &instances), checker.choices)
}

/// `check` with another standard library than the one built in.
pub(crate) fn check_with(
    files: &[File<'_>],
    library: &'static standard::Library,
) -> Vec<Diagnostic> {
    let expanded = combination::expand(files);
    let files = &expanded.files(files)[..];
    let instances = expand(files, library, false);
    let files = &instances.files(files)[..];
    let mut checker = checker_with(library);
    checker.out.extend(expanded.out.iter().cloned());
    checker.out.extend(instances.out.iter().cloned());
    checker.intrinsics(files);
    checker.declare(files);
    checker.declare_stand_ins(&instances.stand_ins);
    for file in files {
        if let Some(decl) = &file.syntax.decl {
            checker.decl(file.path, decl);
        }
    }
    checker.recursive_values(files);
    checker.actions(files);
    checker.commands(files);
    checker.functions(files);
    deduplicated(checker.out, &instances)
}

/// The values a program makes from its values with type parameters
/// (SPEC.md §7.49.6): the checker is run until it asks for none that is
/// not made yet.
pub(crate) fn expand(
    files: &[File<'_>],
    library: &'static standard::Library,
    standard: bool,
) -> generics::Expanded {
    generics::expand(files, |files, stand_ins| {
        let mut checker = checker_with(library);
        checker.standard = standard;
        checker.declare(files);
        checker.declare_stand_ins(stand_ins);
        for file in files {
            if let Some(decl) = &file.syntax.decl {
                checker.decl(file.path, decl);
            }
        }
        if !standard {
            checker.actions(files);
            checker.commands(files);
        }
        checker.functions(files);
        checker.requests.into_inner().into_values().collect()
    })
}

/// The diagnostics without repeats: a value made from a value with type
/// parameters is checked where that value is written (SPEC.md §7.49.6),
/// so what is wrong with it is reported there once.
fn deduplicated(diagnostics: Vec<Diagnostic>, instances: &generics::Expanded) -> Vec<Diagnostic> {
    if !instances.made_any() {
        return diagnostics;
    }
    let mut out: Vec<Diagnostic> = Vec::with_capacity(diagnostics.len());
    for diagnostic in diagnostics {
        if !out.contains(&diagnostic) {
            out.push(diagnostic);
        }
    }
    out
}

/// What one path of a command knows at a point: the lets deleted on it,
/// with where, and the aggregates made on it that no store holds.
type PathState = (HashMap<usize, Span>, HashSet<usize>);

struct Checker<'a> {
    /// The standard library: the types and operators that are built in
    /// (SPEC.md §7.21).
    library: &'static standard::Library,
    declared: BTreeMap<&'a str, Declared<'a>>,
    /// Names whose declaration failed to parse or is of a reserved kind:
    /// uses of them are not reported as unknown (SPEC.md §3.4, §9).
    unknown_ok: HashSet<String>,
    /// The actions whose file is named after them, by the path of the file
    /// without `.entia` (`sales/Order.confirm`): what a call can name
    /// (SPEC.md §7.13.2).
    siblings: HashMap<String, &'a entia_syntax::ast::Action>,
    /// Every file path without `.entia`.
    stems: HashSet<String>,
    /// The declared values, in path order: their indices in Core.
    value_order: Vec<&'a str>,
    /// The declared choices, in path order (SPEC.md §7.29.8): their
    /// indices in the run form.
    choice_order: Vec<&'a str>,
    /// The declared shapes, in path order: in the run form they follow
    /// the values.
    shape_order: Vec<&'a str>,
    /// The declared refinements, in path order (SPEC.md §7.23): the
    /// run form lists them on their own.
    refinement_order: Vec<&'a str>,
    /// The places of the `At` expressions of the function or invariant
    /// being checked (SPEC.md §7.19.3).
    sites: Vec<Span>,
    /// The sites among `sites` where a refinement is proved, with the
    /// refinement (SPEC.md §7.23.3).
    refine_sites: Vec<(usize, usize)>,
    /// The let slots of the action being checked that hold the fallback of
    /// `field := field else fallback` in a move (SPEC.md §7.12.3.2).
    carried: Vec<usize>,
    /// The let slots of the action being checked that a loop works out for
    /// each of its entities, at any depth (SPEC.md §7.12.13): the let
    /// slot, the parameter that is that entity, and per loop it is nested
    /// in below the outermost, from the outermost in, the parameter that
    /// is that loop's entity and the field of the entity around it that
    /// holds its list (empty for a loop over an owned list).
    each: Vec<run::LoopValue>,
    /// The aggregate or entity whose own states a test `d is S` reads by
    /// the dimension's name where values are checked, and the tests of
    /// its states those values make, one per dimension and state: test
    /// `k` is the `Bool` parameter `functions::state_tests::name(k)`
    /// (SPEC.md §7.7).
    state_owner: Option<&'a entia_syntax::ast::Decl>,
    state_pairs: Vec<(usize, usize)>,
    /// In an action's data: the first parameter that is a field of a state
    /// read by name (SPEC.md §7.12.12).
    read_params: usize,
    /// The typed invariants of the values (SPEC.md §7.19.1).
    invariants: Vec<run::Invariant>,
    /// The typed invariants of aggregates that read data (SPEC.md §7.44).
    aggregate_rules: Vec<functions::rules::TypedRule>,
    /// Every action, constructor and deletion, with its file.
    actions: Vec<(&'a str, &'a entia_syntax::ast::Action)>,
    /// The aggregates' actions as bodies (SPEC.md §7.12.11).
    bodies: Vec<run::Bodies>,
    /// The typed rules of entities' deletions that read data (SPEC.md
    /// §7.25.2).
    deletion_rules: Vec<functions::rules::DeletionRule>,
    /// The type parameters of the function whose header or body is being
    /// checked for every type they can stand for (SPEC.md §7.22.3): they
    /// are declared as shapes without fields meanwhile. `true` for the
    /// limit `Value`.
    limits: HashMap<String, bool>,
    /// The type parameters among `limits` whose limit is a shape, with the
    /// shape (SPEC.md §7.24.3).
    shape_limits: HashMap<String, &'a Decl>,
    /// What the type parameters stand for in the use of a function that is
    /// being typed (SPEC.md §7.22.5).
    type_parameters: HashMap<String, core::Ty>,
    /// The generic function whose body is being checked for
    /// every type.
    witnessing: Option<String>,
    /// The operators of the program that are proved to agree with what
    /// the standard library writes once for a shape (SPEC.md §7.24.4).
    agreements: Vec<run::Agreement>,
    /// The generic functions that have a diagnostic: their
    /// uses are not typed.
    unusable: HashSet<String>,
    /// The uses of generic functions, each with one list of
    /// types: in the run form they follow the other functions, from
    /// `instance_base`.
    instances: Vec<functions::Instance>,
    instance_base: usize,
    /// What the parameters that take a function were given in the use of
    /// a function that is being typed (SPEC.md §7.39.5).
    given: Vec<functions::Given>,
    /// The name in the run form of the function being typed: its lambdas
    /// are named after it (SPEC.md §7.39.5).
    run_name: Option<String>,
    /// The function being checked, by the name a call uses: its lambdas
    /// must not call it (SPEC.md §7.39.7).
    checking: Option<String>,
    /// The lambdas made so far (SPEC.md §7.39.5): the run-form name of
    /// what each is written in, its file and place, and its index in the
    /// run form.
    lambdas: Vec<(String, String, Span, usize)>,
    /// The function types kept in fields of values, and the functions
    /// kept so (SPEC.md §7.50.5).
    kept_types: Vec<functions::KeptType>,
    kept_cases: Vec<functions::KeptCase>,
    /// The types of the program that the type parameters of a function
    /// of the standard library hide while it is checked.
    hidden: Vec<(&'a str, Declared<'a>)>,
    /// The files are those of the standard library (SPEC.md §7.21):
    /// `intrinsic`, `=` and `/=`, and generic operators are
    /// theirs to declare.
    standard: bool,
    /// What the uses of operators and functions picked (SPEC.md §1.5.3).
    choices: Choices,
    /// The effects that the body being checked may use: `None` in a
    /// function, an operator or a rule (SPEC.md §7.26.4).
    effects: Option<functions::EffectScope>,
    /// The commands in their typed form (SPEC.md §7.26).
    typed_commands: Vec<run::Function>,
    /// What a call of each command needs and gives, by name
    /// (SPEC.md §7.52).
    commands: HashMap<String, functions::CommandSig>,
    /// The calls of commands met so far: caller, callee, file and place
    /// (SPEC.md §7.52.4).
    command_calls: Vec<(String, String, String, Span)>,
    /// Parameters of commands that cannot be read from outside, each with
    /// its diagnostic: reported unless another command calls the command
    /// (SPEC.md §7.52.1).
    unreadable_params: Vec<(String, entia_diagnostics::Diagnostic)>,
    /// The command whose body is being checked, and its file.
    calling: Option<(String, String)>,
    /// The data of change actions (SPEC.md §7.12.11).
    action_data: Vec<run::ActionData>,
    /// The let slots of `for each` loops over a list in the command being
    /// checked: their names cannot be given to an action (SPEC.md §7.28.2).
    loop_slots: HashSet<usize>,
    /// The let slots of an `Unidentified<...>` that were given to a
    /// store's `insert` before this point (SPEC.md §7.34.4).
    inserted_slots: HashSet<usize>,
    /// The let slots of aggregates made in the command being checked by a
    /// constructor or `withIdentity`, which no store holds: only those can
    /// be deleted so far (SPEC.md §7.16.3).
    made_slots: HashSet<usize>,
    /// The let slots of aggregates a store holds on some paths to this
    /// point and no store on others (an `insert` inside an `if`): neither
    /// way of deleting fits every path (SPEC.md §7.28.3).
    held_on_some_paths: HashSet<usize>,
    /// The let slots deleted before this point, with where (SPEC.md
    /// §7.16.3): a deleted let is not used again.
    deleted_lets: HashMap<usize, Span>,
    /// For each `when` being checked, inside out: where each case starts
    /// from (the lets deleted before it, and those no store holds), and
    /// where each case so far that reaches what follows ends.
    arm_paths: Vec<(PathState, Vec<PathState>)>,
    /// The number of lets there were where the body of the innermost loop
    /// around this point began; 0 outside a loop.
    loop_floor: usize,
    /// The values made from values with type parameters that the checker
    /// asked for and did not find, by name (SPEC.md §7.49.6).
    requests: std::cell::RefCell<BTreeMap<String, generics::Request>>,
    /// The names of the values made with a type parameter among their
    /// types (SPEC.md §7.49.5).
    stand_in_names: HashSet<String>,
    out: Vec<Diagnostic>,
}

fn file_stem(path: &str) -> &str {
    let name = path.rsplit('/').next().unwrap_or(path);
    name.strip_suffix(".entia").unwrap_or(name)
}

/// The name of the declaration a file is named after: `Money` for
/// `Money.value.entia` (SPEC.md §1.3).
fn file_name(path: &str) -> &str {
    let stem = file_stem(path);
    stem.split('.').next().unwrap_or(stem)
}

/// `E0213 file-name-mismatch` (SPEC.md §1.3): `name`, at `span`, is
/// declared in `stem.entia` and must be in `required.entia`.
fn file_name_mismatch(
    path: &str,
    span: Span,
    name: &str,
    stem: &str,
    required: &str,
) -> Diagnostic {
    Diagnostic::new(
        Code::FileNameMismatch,
        path,
        span,
        format!(
            "`{name}` is declared in `{stem}.entia`; the file must be named `{required}.entia`"
        ),
    )
    .with_expected(format!("{required}.entia"))
    .with_found(format!("{stem}.entia"))
}

/// Optimal string alignment distance (edits plus adjacent transpositions).
fn distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut d = vec![vec![0usize; b.len() + 1]; a.len() + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in d[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=a.len() {
        for j in 1..=b.len() {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            let mut best = (d[i - 1][j] + 1)
                .min(d[i][j - 1] + 1)
                .min(d[i - 1][j - 1] + cost);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(d[i - 2][j - 2] + 1);
            }
            d[i][j] = best;
        }
    }
    d[a.len()][b.len()]
}

/// The closest candidate within SPEC.md §5.2's threshold; ties go to the
/// alphabetically first.
fn closest<'c>(name: &str, candidates: impl IntoIterator<Item = &'c str>) -> Option<&'c str> {
    let limit = (name.chars().count() / 3).max(1);
    candidates
        .into_iter()
        .filter(|c| *c != name)
        .map(|c| (distance(name, c), c))
        .filter(|(d, _)| *d <= limit)
        .min()
        .map(|(_, c)| c)
}

fn suggestion<'c>(name: &Name, candidates: impl IntoIterator<Item = &'c str>) -> Option<Fix> {
    closest(&name.text, candidates).map(|c| Fix::replace(name.span, c))
}

/// The most entity tags the owned lists of one aggregate may have together
/// (SPEC.md §7.14.7).
const MAX_ENTITY_TAGS: usize = 8;

/// Reports a name that repeats an earlier one in the same scope.
struct Seen<'n> {
    names: HashMap<&'n str, Span>,
}

impl<'n> Seen<'n> {
    fn new() -> Self {
        Seen {
            names: HashMap::new(),
        }
    }

    /// Returns the first occurrence when `name` was already seen.
    fn add(&mut self, name: &'n Name) -> Option<Span> {
        match self.names.get(name.text.as_str()) {
            Some(first) => Some(*first),
            None => {
                self.names.insert(&name.text, name.span);
                None
            }
        }
    }
}

impl<'a> Checker<'a> {
    fn report(&mut self, diagnostic: Diagnostic) {
        self.out.push(diagnostic);
    }

    /// A use at `span` of `path` of the operator or function `used` picked
    /// the declaration `key` (SPEC.md §1.5.3).
    fn chose(&mut self, path: &str, span: Span, used: &str, key: &str) {
        let list = self.choices.entry((path.to_string(), span)).or_default();
        let entry = (used.to_string(), key.to_string());
        if !list.contains(&entry) {
            list.push(entry);
        }
    }

    /// A use of a function that the compiler provides (SPEC.md §7.21.3).
    fn chose_provided(&mut self, path: &str, name: &entia_syntax::ast::Name) {
        if let Some(stem) = self.library.provided_stem(&name.text).map(str::to_string) {
            self.chose(path, name.span, &name.text, &stem);
        }
    }

    /// A use at `span` of `path` of the standard library's operator
    /// `symbol` for operands of these types (SPEC.md §1.5.3).
    fn chose_standard(&mut self, path: &str, span: Span, symbol: &str, operands: &[core::Ty]) {
        if self.standard {
            return;
        }
        if let Some(name) = self.library.operator_name(symbol, operands) {
            self.chose(path, span, symbol, name);
        }
    }

    /// A use at `span` of `path` of the operator `symbol` whose body the
    /// standard library writes: `template`.
    fn chose_template(
        &mut self,
        path: &str,
        span: Span,
        symbol: &str,
        template: &standard::Template,
    ) {
        if self.standard {
            return;
        }
        if let Some(name) = self.library.template_name(template) {
            self.chose(path, span, symbol, name);
        }
    }

    fn duplicate(&mut self, code: Code, path: &str, name: &Name, first: Span, what: &str) {
        self.report(
            Diagnostic::new(
                code,
                path,
                name.span,
                format!("{what} `{}` is declared twice", name.text),
            )
            .with_found(name.text.clone())
            .with_related(path, first, "first declared here"),
        );
    }

    // ---- intrinsic (SPEC.md §7.21.2) -------------------------------------

    /// `intrinsic` is for the standard library: a program has no way to
    /// say what the compiler provides.
    fn intrinsics(&mut self, files: &[File<'a>]) {
        for file in files {
            let span = match (&file.syntax.decl, &file.syntax.function) {
                (Some(decl), _) => decl.intrinsic,
                (None, Some(function)) => function.intrinsic,
                _ => file.syntax.intrinsic_type.as_ref().map(|t| t.intrinsic),
            };
            let span = span
                .or_else(|| file.syntax.effect.as_ref().and_then(|e| e.intrinsic))
                .or_else(|| file.syntax.operation.as_ref().map(|o| o.intrinsic));
            // Effects are the standard library's (SPEC.md §7.26.1).
            if let Some(effect) = &file.syntax.effect {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        file.path,
                        effect.word,
                        "a program cannot declare an effect yet; the standard library declares \
                         them",
                    )
                    .with_found("effect declared by a program"),
                );
            }
            if let Some(span) = span {
                self.report(
                    Diagnostic::new(
                        Code::IntrinsicOutsideStandard,
                        file.path,
                        span,
                        "`intrinsic` marks what the compiler itself provides, and only the \
                         standard library can use it; remove the word and write the \
                         declaration in full",
                    )
                    .with_found("intrinsic"),
                );
            }
        }
    }

    // ---- declarations (SPEC.md §1.3, §6.1) ------------------------------

    fn declare(&mut self, files: &[File<'a>]) {
        for file in files {
            if let Some(name) = &file.syntax.unsupported_name {
                self.unknown_ok.insert(name.clone());
            }
            let Some(decl) = &file.syntax.decl else {
                if file.syntax.action.is_none()
                    && file.syntax.command.is_none()
                    && file.syntax.function.is_none()
                    && !file.syntax.broken_function
                {
                    self.unknown_ok.insert(file_name(file.path).to_string());
                }
                continue;
            };
            let Some(name) = &decl.name else {
                self.unknown_ok.insert(file_name(file.path).to_string());
                continue;
            };
            if self.library.is_type(&name.text)
                || (!self.standard && self.library.shape(&name.text).is_some())
            {
                self.report(
                    Diagnostic::new(
                        Code::DuplicateDeclaration,
                        file.path,
                        name.span,
                        match self.library.is_type(&name.text) {
                            true => {
                                format!("`{}` is a built-in type and cannot be declared", name.text)
                            }
                            false => format!(
                                "`{}` is a shape of the standard library and cannot be \
                                 declared again",
                                name.text
                            ),
                        },
                    )
                    .with_found(name.text.clone()),
                );
            } else if let Some(first) = self.declared.get(name.text.as_str()) {
                let diagnostic = Diagnostic::new(
                    Code::DuplicateDeclaration,
                    file.path,
                    name.span,
                    match first.path.strip_prefix(".entia/libraries/") {
                        // A value of the standard library written in
                        // Entia (SPEC.md §7.21.5).
                        Some(standard) => format!(
                            "`{}` is declared in the standard library ({standard}) and \
                             cannot be declared again",
                            name.text
                        ),
                        None => format!("`{}` is already declared in {}", name.text, first.path),
                    },
                )
                .with_found(name.text.clone())
                .with_related(
                    first.path,
                    first
                        .decl
                        .name
                        .as_ref()
                        .map(|n| n.span)
                        .unwrap_or(name.span),
                    "first declared here",
                );
                self.report(diagnostic);
            } else {
                self.declared.insert(
                    &name.text,
                    Declared {
                        kind: decl.kind,
                        path: file.path,
                        decl,
                    },
                );
                match decl.kind {
                    // A value with type parameters is not a value of the
                    // run form; those made from it are (SPEC.md §7.49.6).
                    DeclKind::Value if !decl.type_parameters.is_empty() => {}
                    DeclKind::Value if decl.refines.is_some() => {
                        self.refinement_order.push(&name.text)
                    }
                    DeclKind::Value if !decl.cases.is_empty() => self.choice_order.push(&name.text),
                    DeclKind::Value => self.value_order.push(&name.text),
                    DeclKind::Shape => self.shape_order.push(&name.text),
                    _ => {}
                }
            }
            let stem = file_stem(file.path);
            let required = format!(
                "{}.{}",
                name.text,
                entia_syntax::ast::decl_concept_word(decl)
            );
            if required != stem && decl.instance_of.is_none() {
                let mut diagnostic =
                    file_name_mismatch(file.path, name.span, &name.text, stem, &required);
                // `Money.value.entia` holding `value Mony`: the fix renames
                // the declaration after its file.
                if let Some(named) =
                    stem.strip_suffix(&format!(".{}", entia_syntax::ast::decl_concept_word(decl)))
                    && !named.contains('.')
                {
                    diagnostic = diagnostic.with_fix(Some(Fix::replace(name.span, named)));
                }
                self.report(diagnostic);
            }
        }
    }

    /// The values made from values with type parameters with a type
    /// parameter among their types (`Counted<Key>`, SPEC.md §7.49.5):
    /// known while a function or value is checked for every type.
    fn declare_stand_ins(&mut self, stand_ins: &'a [(String, Decl)]) {
        for (path, decl) in stand_ins {
            let name = decl.name.as_ref().expect("a made value has a name");
            self.stand_in_names.insert(name.text.clone());
            self.declared.entry(&name.text).or_insert(Declared {
                kind: DeclKind::Value,
                path,
                decl,
            });
        }
    }

    /// The declaration of an entity
    /// (SPEC.md §7.14.1).
    pub(crate) fn line_decl(&self, name: &str) -> Option<&'a Decl> {
        self.declared
            .get(name)
            .filter(|d| d.kind == DeclKind::Entity)
            .map(|d| d.decl)
    }

    /// Every entity of the program with its own owned lists.
    pub(crate) fn entity_lists(&self) -> HashMap<String, Vec<(String, &'a Decl)>> {
        self.declared
            .iter()
            .filter(|(_, d)| d.kind == DeclKind::Entity)
            .map(|(name, d)| (name.to_string(), self.owned_lists(d.decl)))
            .collect()
    }

    /// The owned lists of an aggregate or an entity: its top-level
    /// `List<L>` fields with an entity `L`, in field order (SPEC.md
    /// §7.14.10).
    pub(crate) fn owned_lists(&self, decl: &Decl) -> Vec<(String, &'a Decl)> {
        if !matches!(decl.kind, DeclKind::Aggregate | DeclKind::Entity) {
            return Vec::new();
        }
        decl.fields
            .iter()
            .filter_map(|f| {
                let lookup = |n: &str| self.declared.get(n).map(|d| (d.path, d.decl));
                let (_, line) = core::line_type(f, lookup)?;
                Some((f.name.text.clone(), line))
            })
            .collect()
    }

    /// An entity that owns itself, directly or through other entities, is
    /// reserved (SPEC.md §7.14.10): reported at the owned list that leads
    /// back to it.
    fn owns_itself(&mut self, path: &str, decl: &Decl, name: &str) {
        for field in &decl.fields {
            let lookup = |n: &str| self.declared.get(n).map(|d| (d.path, d.decl));
            let Some((_, child)) = core::line_type(field, lookup) else {
                continue;
            };
            let mut seen: Vec<&str> = Vec::new();
            let mut stack = vec![child];
            let mut back = false;
            while let Some(d) = stack.pop() {
                let Some(n) = &d.name else { continue };
                if n.text == name {
                    back = true;
                    break;
                }
                if seen.contains(&n.text.as_str()) {
                    continue;
                }
                seen.push(&n.text);
                stack.extend(self.owned_lists(d).into_iter().map(|(_, e)| e));
            }
            if back && let Some(args) = &field.ty.args {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        args[0].name.span,
                        format!(
                            "`{name}` would own entities of its own type through `{}`; an \
                             entity that owns itself is not supported yet",
                            field.name.text
                        ),
                    )
                    .with_found("entity that owns itself"),
                );
            }
        }
    }

    /// An entity may be named only as the element of an owned list or in
    /// an action parameter (SPEC.md §7.14.1). `direct`: it may be named
    /// here; `in_list`: a `List` of it may be; `identities`: an
    /// `Identity<Entity>` may be, at any depth (a function or a command,
    /// SPEC.md §7.14.9).
    pub(crate) fn line_type_use(
        &mut self,
        path: &str,
        ty: &TypeRef,
        direct: bool,
        in_list: bool,
        identities: bool,
    ) {
        if !direct && ty.args.is_none() && self.line_decl(&ty.name.text).is_some() {
            self.report(
                Diagnostic::new(
                    Code::MisplacedEntity,
                    path,
                    ty.name.span,
                    format!(
                        "`{}` is an entity; it lives only inside its aggregate: as the element \
                         type of a `List` field declared directly in an aggregate, as the type \
                         of a parameter of an action, or of a parameter or the result of a \
                         function (also inside `List` or `Option`)",
                        ty.name.text
                    ),
                )
                .with_found(ty.name.text.clone()),
            );
        }
        for arg in ty.args.iter().flatten() {
            // `Identity<OrderLine>` names an entity where the entity itself
            // may be named (SPEC.md §7.14.1).
            let identity = ty.name.text == "Identity" && (direct || identities);
            self.line_type_use(
                path,
                arg,
                identity || in_list && ty.name.text == "List",
                false,
                identities,
            );
        }
    }

    /// The name of an aggregate means the whole aggregate (SPEC.md §7.58).
    /// A whole one stands only where a whole entity may: as a parameter
    /// of a function, inside any nesting of `List` and `Option` (`whole`,
    /// for the type inside them), and in a command (checked there). Anywhere else, in a field, a parameter
    /// of an action or a constructor, inside `Option` or another type, it
    /// is `E0298`, with a fix to the reference `Identity<Order>`.
    pub(crate) fn aggregate_type_use(&mut self, path: &str, ty: &TypeRef, whole: bool) {
        let name = &ty.name.text;
        if ty.args.is_none() && !whole && self.is_aggregate(name) {
            self.report(
                Diagnostic::new(
                    Code::MisplacedAggregate,
                    path,
                    ty.name.span,
                    format!(
                        "`{name}` is an aggregate: its name means the whole aggregate, which \
                         only a command holds and a function reads (its parameters and result, \
                         also inside `List` or `Option`); a reference to it is written \
                         `Identity<{name}>`"
                    ),
                )
                .with_expected(format!("Identity<{name}>"))
                .with_found(name.clone())
                .with_fix(Some(Fix::replace(
                    ty.name.span,
                    format!("Identity<{name}>"),
                ))),
            );
        }
        // `Identity<Order>` is the reference itself.
        if name == "Identity" {
            return;
        }
        for arg in ty.args.iter().flatten() {
            self.aggregate_type_use(path, arg, false);
        }
    }

    pub(crate) fn is_shape(&self, name: &str) -> bool {
        self.declared
            .get(name)
            .is_some_and(|d| d.kind == DeclKind::Shape)
    }

    /// `identity` marks the one identity field of an entity, which must
    /// have one (SPEC.md §7.14.1), or of an aggregate, which may (SPEC.md
    /// §7.33.1).
    /// Whether an identity may be of this type (SPEC.md §7.14.1, §7.35.1):
    /// `String`, `Int` or `Date`, or a value whose fields are each one of
    /// those.
    fn fits_identity(&self, ty: &entia_syntax::ast::TypeRef) -> bool {
        let simple = |ty: &entia_syntax::ast::TypeRef| {
            ty.args.is_none() && matches!(ty.name.text.as_str(), "String" | "Int" | "Date")
        };
        if simple(ty) {
            return true;
        }
        ty.args.is_none()
            && self.declared.get(ty.name.text.as_str()).is_some_and(|d| {
                d.kind == DeclKind::Value
                    && d.decl.intrinsic.is_none()
                    && d.decl.refines.is_none()
                    && d.decl.sides.is_empty()
                    && d.decl.cases.is_empty()
                    && d.decl.dimensions.is_empty()
                    && !d.decl.fields.is_empty()
                    && d.decl.fields.iter().all(|f| simple(&f.ty))
            })
    }

    fn keys(&mut self, path: &str, decl: &Decl) {
        let line = decl.kind == DeclKind::Entity;
        let keyed = line || decl.kind == DeclKind::Aggregate;
        // A `state` declaration's fields are checked in its own file.
        let state_fields = decl
            .dimensions
            .iter()
            .filter(|d| d.from.is_none())
            .flat_map(|d| &d.states)
            .flat_map(|s| &s.fields);
        let mut misplaced: Vec<Span> = state_fields.filter_map(|f| f.identity).collect();
        let keys: Vec<&Field> = decl
            .fields
            .iter()
            .filter(|f| f.identity.is_some())
            .collect();
        if !keyed {
            misplaced.extend(keys.iter().filter_map(|f| f.identity));
        }
        for at in misplaced {
            self.report(Diagnostic::new(
                Code::InvalidKey,
                path,
                at,
                "`identity` marks the identity of an entity or an aggregate: a field declared \
                 directly in an `entity` or an `aggregate`",
            ));
        }
        if !keyed {
            return;
        }
        // `generated` leaves the identity to a store (SPEC.md §7.34.1): of
        // an aggregate, and a number.
        for field in keys.iter().filter(|f| f.generated.is_some()) {
            let at = field.generated.expect("filtered");
            if line {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        at,
                        "a `generated` identity of an entity is not supported yet",
                    )
                    .with_found("generated identity of an entity"),
                );
            } else if field.ty.args.is_some() || field.ty.name.text != "Int" {
                self.report(
                    Diagnostic::new(
                        Code::InvalidKey,
                        path,
                        at,
                        "a `generated` identity is an `Int`: the store gives the next number",
                    )
                    .with_expected("`Int`")
                    .with_found(actions::type_text(&field.ty)),
                );
            }
        }
        let what = if line { "entity" } else { "aggregate" };
        let Some(first) = keys.first() else {
            if let (Some(name), false) = (&decl.name, decl.has_broken_members) {
                self.report(Diagnostic::new(
                    Code::InvalidKey,
                    path,
                    name.span,
                    format!(
                        "{what} `{}` needs exactly one field marked `identity` \
                         (`identity {}: String`)",
                        name.text,
                        if line { "lineId" } else { "number" }
                    ),
                ));
            }
            return;
        };
        for field in &keys {
            let at = field.identity.expect("filtered");
            if !std::ptr::eq(*field, *first) {
                self.report(
                    Diagnostic::new(
                        Code::InvalidKey,
                        path,
                        at,
                        format!("an {what} has exactly one identity"),
                    )
                    .with_related(
                        path,
                        first.name.span,
                        "the identity is declared here",
                    ),
                );
            } else if !self.fits_identity(&field.ty) {
                self.report(
                    Diagnostic::new(
                        Code::InvalidKey,
                        path,
                        at,
                        "an identity is a `String`, an `Int`, a `Date`, or a value whose fields \
                         are each one of those",
                    )
                    .with_expected("`String`, `Int`, `Date`, or a value of those")
                    .with_found(actions::type_text(&field.ty)),
                );
            }
        }
    }

    fn decl(&mut self, path: &'a str, decl: &'a Decl) {
        // A value with type parameters is checked once for every type
        // (SPEC.md §7.49.2); those made from it are checked here.
        if decl.kind == DeclKind::Value && !decl.type_parameters.is_empty() {
            if self.value_type_parameters(path, decl, true) {
                self.enter_value_type_parameters(path, decl);
                self.decl_members(path, decl);
                self.leave_value_type_parameters(decl);
            }
            return;
        }
        self.decl_members(path, decl);
    }

    fn decl_members(&mut self, path: &str, decl: &Decl) {
        let aggregate = decl.kind == DeclKind::Aggregate;
        self.keys(path, decl);
        if decl.kind == DeclKind::Shape {
            self.shape_signatures(path, decl);
            self.shape_constants(path, decl);
            for dimension in &decl.dimensions {
                self.report(Diagnostic::new(
                    Code::StateInValue,
                    path,
                    dimension.name.span,
                    format!(
                        "a shape lists fields only; `{}` cannot be a state dimension",
                        dimension.name.text
                    ),
                ));
            }
        }
        if decl.kind == DeclKind::Value {
            for dimension in &decl.dimensions {
                self.report(Diagnostic::new(
                    Code::StateInValue,
                    path,
                    dimension.name.span,
                    format!(
                        "a value is immutable and has no states; declare `{}` as an `entity` \
                         (a keyed part of an aggregate) to give it state dimension `{}`",
                        decl.name.as_ref().map_or("it", |n| n.text.as_str()),
                        dimension.name.text
                    ),
                ));
            }
        }

        // A combination has the fields of its sides, which are checked
        // where the sides are declared (SPEC.md §7.31.2); a side that is
        // not declared is reported here.
        if decl.expanded {
            for side in &decl.sides {
                if !self.declared.contains_key(side.name.text.as_str())
                    && !combination::BUILT_IN.contains(&side.name.text.as_str())
                {
                    self.type_ref(path, side);
                }
            }
        }
        let own_fields: &[Field] = match decl.expanded {
            true => &[],
            false => &decl.fields,
        };
        // Fields and dimensions share one namespace (§6.1); in source order.
        let mut members: Vec<(&Name, bool)> = own_fields
            .iter()
            .map(|f| (&f.name, false))
            .chain(decl.dimensions.iter().map(|d| (&d.name, true)))
            .collect();
        members.sort_by_key(|(name, _)| name.span.start);
        let mut seen: HashMap<&str, bool> = HashMap::new();
        let mut first: HashMap<&str, Span> = HashMap::new();
        for (name, is_dimension) in members {
            match seen.get(name.text.as_str()) {
                Some(&earlier_dimension) => {
                    let code = if is_dimension || earlier_dimension {
                        Code::DuplicateDimension
                    } else {
                        Code::DuplicateField
                    };
                    let what = if is_dimension { "dimension" } else { "field" };
                    self.duplicate(code, path, name, first[name.text.as_str()], what);
                }
                None => {
                    seen.insert(&name.text, is_dimension);
                    first.insert(&name.text, name.span);
                }
            }
        }

        for field in own_fields {
            // A value keeps a function in a field (SPEC.md §7.50.1).
            if decl.kind == DeclKind::Value && field.ty.name.text == "function" {
                self.kept_field_type(path, &field.ty);
                continue;
            }
            // An entity owns lists as an aggregate does (SPEC.md §7.14.10).
            self.field(
                path,
                field,
                aggregate || decl.kind == DeclKind::Entity,
                true,
            );
        }
        if let Some(base) = &decl.refines {
            self.refinement(path, decl, base);
        }
        if decl.enumeration.is_some() {
            self.enumeration(path, decl);
        }
        if decl.kind == DeclKind::Value && !decl.cases.is_empty() {
            self.choice(path, decl);
        }
        for dimension in &decl.dimensions {
            // A `state` declaration's states are checked in its own file
            // (SPEC.md §7.1).
            if dimension.from.is_none() {
                self.dimension(path, dimension, aggregate);
                self.start_states(path, dimension);
                if decl.kind == DeclKind::State {
                    self.transitions(path, dimension);
                }
            }
        }

        let dimensions: HashMap<&str, &Dimension> = decl
            .dimensions
            .iter()
            .rev() // the first of duplicate dimensions wins
            .map(|d| (d.name.text.as_str(), d))
            .collect();
        let lists = self.owned_lists(decl);
        // The checker counts entities per tag (SPEC.md §7.14.7); the counts
        // of one aggregate are capped so that checking stays fast.
        let mut tags = 0usize;
        for field in &decl.fields {
            let Some((_, entity)) = lists.iter().find(|(name, _)| *name == field.name.text) else {
                continue;
            };
            let own: usize = entity
                .dimensions
                .iter()
                .map(|d| d.states.len().max(1))
                .product();
            let before = tags;
            tags = tags.saturating_add(own);
            if before <= MAX_ENTITY_TAGS && tags > MAX_ENTITY_TAGS {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        field.name.span,
                        format!(
                            "the owned lists of `{}` have {tags} entity tags (combinations of \
                             entity states) up to `{}`; more than {MAX_ENTITY_TAGS} is not \
                             supported yet. Use fewer states or dimensions in the entity",
                            decl.name.as_ref().map_or("", |n| n.text.as_str()),
                            field.name.text
                        ),
                    )
                    .with_found("more than 8 entity tags"),
                );
            }
        }
        if decl.kind == DeclKind::Entity
            && let Some(name) = &decl.name
        {
            self.owns_itself(path, decl, &name.text);
        }
        let entity_lists = self.entity_lists();
        let resolver = Resolver {
            path,
            dimensions: &dimensions,
            names: decl
                .dimensions
                .iter()
                .map(|d| d.name.text.as_str())
                .collect(),
            // A dimension may have been dropped for a syntax error (§3.3).
            dimensions_complete: !decl.has_broken_members,
            values: decl.fields.iter().map(|f| f.name.text.as_str()).collect(),
            lists: &lists,
            entity_lists: &entity_lists,
        };

        // The invariants on states and those that read data (SPEC.md
        // §7.44) share their names; in the order written.
        let mut seen = Seen::new();
        for name in decl.invariants.iter().map(|i| &i.name) {
            if let Some(first) = seen.add(name) {
                self.duplicate(Code::DuplicateInvariant, path, name, first, "invariant");
            }
        }
        // One that reads data is checked with its data (SPEC.md §7.7).
        for invariant in decl.invariants.iter().filter(|i| !i.reads_data()) {
            resolver.expr(self, &invariant.reading, &[], None);
        }
    }

    /// Every dimension marks the states it may start in with `start`
    /// (SPEC.md §7.1), entities as aggregates.
    fn start_states(&mut self, path: &str, dimension: &Dimension) {
        if dimension.states.is_empty() || dimension.has_broken_states {
            return;
        }
        if dimension.states.iter().all(|s| s.start.is_none()) {
            let first = &dimension.states[0].name.text;
            self.report(
                Diagnostic::new(
                    Code::NoStartState,
                    path,
                    dimension.name.span,
                    format!(
                        "state dimension `{}` has no `start` state; mark the states it may \
                         start in, for example `start {first} {{ }}`",
                        dimension.name.text
                    ),
                )
                .with_expected(format!("start {first}")),
            );
        }
    }

    /// A state declaration lists its transitions (`E0293`), between its
    /// own states (`E0206`) (SPEC.md §7.1.1).
    fn transitions(&mut self, path: &str, dimension: &Dimension) {
        if dimension.has_broken_states {
            return;
        }
        let Some(transitions) = &dimension.transitions else {
            self.report(
                Diagnostic::new(
                    Code::MissingTransitions,
                    path,
                    dimension.name.span,
                    format!(
                        "state `{}` has no `transitions` block; list the transitions its \
                         actions may make, for example `transitions {{ A to B }}`, or write \
                         `transitions {{ }}` for none",
                        dimension.name.text
                    ),
                )
                .with_expected("transitions { }"),
            );
            return;
        };
        for state in transitions
            .iter()
            .flat_map(|t| t.sources.iter().chain([&t.target]))
        {
            if dimension.states.iter().any(|s| s.name.text == state.text) {
                continue;
            }
            self.report(
                Diagnostic::new(
                    Code::UnknownState,
                    path,
                    state.span,
                    format!(
                        "`{}` is not a state of `{}`",
                        state.text, dimension.name.text
                    ),
                )
                .with_expected(format!("a state of `{}`", dimension.name.text))
                .with_found(state.text.clone())
                .with_fix(suggestion(
                    state,
                    dimension.states.iter().map(|s| s.name.text.as_str()),
                )),
            );
        }
    }

    fn dimension(&mut self, path: &str, dimension: &Dimension, aggregate: bool) {
        if dimension.states.is_empty() && !dimension.has_broken_states {
            self.report(Diagnostic::new(
                Code::EmptyDimension,
                path,
                dimension.name.span,
                format!(
                    "state dimension `{}` has no states; list at least one",
                    dimension.name.text
                ),
            ));
        }
        let mut seen = Seen::new();
        for state in &dimension.states {
            if let Some(first) = seen.add(&state.name) {
                self.duplicate(Code::DuplicateState, path, &state.name, first, "state");
            }
            let mut fields = Seen::new();
            for field in &state.fields {
                if let Some(first) = fields.add(&field.name) {
                    self.duplicate(Code::DuplicateField, path, &field.name, first, "field");
                }
                self.field(path, field, aggregate, false);
            }
        }
    }

    /// Checks one field. `aggregate`: the field belongs to an aggregate (directly or
    /// in a state); `top_level`: declared directly in the declaration.
    fn field(&mut self, path: &str, field: &Field, aggregate: bool, top_level: bool) {
        self.type_ref(path, &field.ty);
        self.line_type_use(path, &field.ty, false, aggregate && top_level, false);
        self.aggregate_type_use(path, &field.ty, false);
        // A function is kept only in values, which stay inside the program
        // (SPEC.md §7.50.4).
        if aggregate {
            self.kept_outside(path, &field.ty, "a field of an aggregate or an entity");
        }
    }

    /// A refinement (SPEC.md §7.23.1): no fields of its own, and a base
    /// that is a value.
    fn refinement(&mut self, path: &str, decl: &Decl, base: &TypeRef) {
        let name = decl.name.as_ref().map_or("it", |n| n.text.as_str());
        if let Some(field) = decl.fields.first() {
            self.report(
                Diagnostic::new(
                    Code::InvalidRefinement,
                    path,
                    field.name.span,
                    format!(
                        "`{name}` refines `{}` and has no fields of its own; state its rules \
                         in `invariants`",
                        base.name.text
                    ),
                )
                .with_found(field.name.text.clone()),
            );
        }
        let kind = self.declared.get(base.name.text.as_str()).map(|d| d.kind);
        if kind != Some(DeclKind::Shape) {
            self.type_ref(path, base);
        }
        let reason = match (base.name.text.as_str(), kind) {
            ("List" | "Option", _) => Some("a `List` or an `Option`"),
            (_, Some(DeclKind::Shape)) => Some("a shape"),
            (_, Some(DeclKind::Entity)) => Some("an entity"),
            (_, Some(DeclKind::Aggregate)) => Some("an aggregate"),
            _ => None,
        };
        if let Some(reason) = reason {
            self.report(
                Diagnostic::new(
                    Code::InvalidRefinement,
                    path,
                    base.name.span,
                    format!(
                        "`{name}` cannot refine `{}`, which is {reason}; a refinement refines \
                         a value: a built-in one such as `Int`, one of the program, or \
                         another refinement",
                        base.name.text
                    ),
                )
                .with_expected("a value")
                .with_found(base.name.text.clone()),
            );
        }
    }

    /// `value Name is A or B or ...` (SPEC.md §7.29.2).
    fn choice(&mut self, path: &str, decl: &Decl) {
        let Some(name) = &decl.name else {
            return;
        };
        let invalid = |span: Span, message: String| {
            Diagnostic::new(Code::InvalidChoice, path, span, message).with_found(name.text.clone())
        };
        if let Some(body) = decl.body {
            self.report(invalid(
                body,
                format!(
                    "`{}` is a choice and has no body: no fields, no invariants; the data \
                     lives in its cases",
                    name.text
                ),
            ));
        }
        if decl.refines.is_some() {
            self.report(invalid(
                name.span,
                format!("`{}` cannot be both a refinement and a choice", name.text),
            ));
        }
        if decl.cases.len() < 2 {
            self.report(invalid(
                name.span,
                format!(
                    "a choice has at least two cases: `value {} is A or B`",
                    name.text
                ),
            ));
        }
        let mut seen: Vec<&str> = Vec::new();
        for case in &decl.cases {
            let text = case.name.text.as_str();
            if seen.contains(&text) {
                self.report(invalid(
                    case.name.span,
                    format!("`{text}` is a case of `{}` already", name.text),
                ));
                continue;
            }
            seen.push(text);
            if text == name.text {
                self.report(invalid(
                    case.name.span,
                    format!("`{}` cannot be a case of itself", name.text),
                ));
                continue;
            }
            self.type_ref(path, case);
            let builtin = matches!(
                text,
                "Bool" | "Int" | "Decimal" | "String" | "Date" | "Instant"
            );
            let reason = match self.declared.get(text) {
                _ if builtin && case.args.is_none() => None,
                Some(d) if d.kind == DeclKind::Value && d.decl.refines.is_some() => {
                    Some("a refinement")
                }
                Some(d) if d.kind == DeclKind::Value && !d.decl.cases.is_empty() => {
                    Some("a choice")
                }
                Some(d) if d.kind == DeclKind::Value && case.args.is_none() => None,
                Some(d) if d.kind == DeclKind::Shape => Some("a shape"),
                Some(d) if d.kind == DeclKind::Entity => Some("an entity"),
                Some(d) if d.kind == DeclKind::Aggregate => Some("an aggregate"),
                Some(_) => Some("a type that takes types"),
                None if self.library.is_type(text) => Some("a type that takes types"),
                // Not declared: reported by `type_ref`.
                None => None,
            };
            if let Some(reason) = reason {
                self.report(
                    invalid(
                        case.name.span,
                        format!(
                            "`{text}` is {reason}; a case of a choice is a value of the \
                             program or one of `Bool`, `Int`, `Decimal`, `String`, `Date` and \
                             `Instant`"
                        ),
                    )
                    .with_expected("a value"),
                );
            }
        }
    }

    fn type_ref(&mut self, path: &str, ty: &TypeRef) {
        let name = &ty.name;
        // `function(Item): Bool` is the type of a function's parameter
        // only (SPEC.md §7.39.1); there it is not checked here.
        if name.text == "function" {
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    name.span,
                    "a function type is only the type of a parameter of a function",
                )
                .with_found("function type"),
            );
            return;
        }
        let arity = self
            .library
            .types()
            .find(|(b, _)| *b == name.text)
            .map(|(_, a)| a)
            .or_else(|| {
                self.declared.get(name.text.as_str()).map(|d| match d.kind {
                    // `Counted<String>` (SPEC.md §7.49.3).
                    DeclKind::Value => d.decl.type_parameters.len(),
                    _ => 0,
                })
            });
        match arity {
            None if self.unknown_ok.contains(&name.text) => {}
            // In a use of a generic function: a type parameter, which
            // was checked with the function (SPEC.md §7.22.5).
            None if ty.args.is_none() && self.type_parameters.contains_key(&name.text) => {}
            None => {
                let candidates: Vec<&str> = self
                    .library
                    .types()
                    .map(|(b, _)| b)
                    .chain(self.declared.keys().copied())
                    .collect();
                let fix = suggestion(name, candidates);
                self.report(
                    Diagnostic::new(
                        Code::UnknownType,
                        path,
                        name.span,
                        format!("unknown type `{}`", name.text),
                    )
                    .with_expected("a built-in type, value, entity, or aggregate")
                    .with_found(name.text.clone())
                    .with_fix(fix),
                );
            }
            // A `state` is the type of a dimension only (SPEC.md §7.1).
            Some(_)
                if self
                    .declared
                    .get(name.text.as_str())
                    .is_some_and(|d| d.kind == DeclKind::State) =>
            {
                self.report(
                    Diagnostic::new(
                        Code::MisplacedState,
                        path,
                        name.span,
                        format!(
                            "`{}` is a `state`: only a dimension of an aggregate or an entity \
                             has it as its type",
                            name.text
                        ),
                    )
                    .with_found(name.text.clone()),
                );
            }
            // A deletion's call is given to a store's `delete` in the same
            // statement; no value holds what it gives yet (SPEC.md §7.28.3).
            Some(_) if name.text == "Deleted" => {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        name.span,
                        "`Deleted<...>` is not written as a type yet; a deletion's call is \
                         given to its store's `delete`: `FileDb.delete(order.purge())`",
                    )
                    .with_found("Deleted as a written type"),
                );
                return;
            }
            // Only a constructor's `return` writes it so far (SPEC.md
            // §7.34.6).
            Some(_) if name.text == "Unidentified" => {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        name.span,
                        "`Unidentified<...>` is written only after `return` in a constructor \
                         for now; a `let` gets the type from the constructor",
                    )
                    .with_found("Unidentified as a written type"),
                );
                return;
            }
            Some(expected) => {
                if self.is_shape(&name.text) && !self.limits.contains_key(&name.text) {
                    self.report(
                        Diagnostic::new(
                            Code::MisplacedShape,
                            path,
                            name.span,
                            format!(
                                "`{}` is a shape; a shape can only be the type of a function \
                                 parameter",
                                name.text
                            ),
                        )
                        .with_found(name.text.clone()),
                    );
                }
                let given = ty.args.as_ref().map_or(0, Vec::len);
                if given != expected {
                    let message = match expected {
                        0 => format!("`{}` takes no type arguments", name.text),
                        1 => format!("`{}` takes exactly one type argument", name.text),
                        n => format!("`{}` takes exactly {n} type arguments", name.text),
                    };
                    self.report(
                        Diagnostic::new(Code::WrongTypeArity, path, name.span, message)
                            .with_expected(expected.to_string())
                            .with_found(given.to_string()),
                    );
                }
            }
        }
        for arg in ty.args.iter().flatten() {
            self.type_ref(path, arg);
        }
        if let Some(generic) = self.generic_value(&name.text)
            && let Some(args) = &ty.args
            && args.len() == generic.type_parameters.len()
        {
            self.instance_limits(path, generic, args);
        }
    }

    /// Each type given to a value with type parameters fits the limit of
    /// its type parameter (SPEC.md §7.49.3); then the value made for
    /// them is asked for.
    fn instance_limits(&mut self, path: &str, generic: &Decl, args: &[TypeRef]) {
        for (arg, type_parameter) in args.iter().zip(&generic.type_parameters) {
            let Some(found) = self.resolve(arg) else {
                return;
            };
            if !self.fits_limit(&found, &type_parameter.limit.text) {
                self.report(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        path,
                        arg.name.span,
                        format!(
                            "`{}` stands for a `Value` in `{}`, and `{}` is not compared with \
                             `=`",
                            type_parameter.name.text,
                            generic.name.as_ref().map_or("", |n| n.text.as_str()),
                            functions::ty_text(&found)
                        ),
                    )
                    .with_expected("Value")
                    .with_found(functions::ty_text(&found)),
                );
                return;
            }
        }
        let whole = TypeRef {
            name: generic.name.clone().expect("a declared value has a name"),
            args: Some(args.to_vec()),
        };
        let _ = self.resolve(&whole);
    }

    // ---- recursive values (SPEC.md §5.3) --------------------------------

    fn recursive_values(&mut self, files: &[File<'a>]) {
        let names = |cycle: &[&str]| {
            cycle
                .iter()
                .map(|n| format!("`{n}`"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        // Values in path order, with edges to values they embed directly.
        let declared = &self.declared;
        let values: Vec<&Declared<'a>> = files
            .iter()
            .filter_map(|f| {
                let name = f.syntax.decl.as_ref()?.name.as_ref()?;
                let declared = declared.get(name.text.as_str())?;
                (declared.path == f.path && declared.kind == DeclKind::Value).then_some(declared)
            })
            .collect();
        let generic_values: HashSet<&str> = values
            .iter()
            .filter(|v| !v.decl.type_parameters.is_empty())
            .filter_map(|v| Some(v.decl.name.as_ref()?.text.as_str()))
            .collect();
        let index: HashMap<&str, usize> = values
            .iter()
            .enumerate()
            .filter_map(|(i, v)| Some((v.decl.name.as_ref()?.text.as_str(), i)))
            .collect();
        let edges: Vec<Vec<usize>> = values
            .iter()
            .map(|v| {
                // A refinement is its base (SPEC.md §7.23.1).
                // A combination contains its sides (SPEC.md §7.31.2).
                v.decl
                    .fields
                    .iter()
                    .map(|f| &f.ty)
                    .chain(&v.decl.refines)
                    .chain(&v.decl.sides)
                    .filter_map(|t| match &t.args {
                        None => index.get(t.name.text.as_str()).copied(),
                        // A value with type parameters contains what the
                        // value made from it does (SPEC.md §7.49.7).
                        Some(_) if generic_values.contains(t.name.text.as_str()) => index
                            .get(generics::type_text(t).as_str())
                            .or_else(|| index.get(t.name.text.as_str()))
                            .copied(),
                        Some(_) => None,
                    })
                    .collect()
            })
            .collect();
        for component in strongly_connected(&edges) {
            let cyclic = component.len() > 1 || edges[component[0]].contains(&component[0]);
            // Values made from one with type parameters contain each other
            // as it does, which is reported there.
            let made = component
                .iter()
                .all(|&i| values[i].decl.instance_of.is_some());
            if !cyclic || made {
                continue;
            }
            // Reported at a value as written, not at one made from it.
            let first = *component
                .iter()
                .filter(|&&i| values[i].decl.instance_of.is_none())
                .min()
                .expect("a value as written");
            let value = values[first];
            let name = value
                .decl
                .name
                .as_ref()
                .expect("declared values have names");
            let mut members: Vec<usize> = component.clone();
            members.sort();
            let cycle: Vec<&str> = members
                .iter()
                .filter_map(|&i| Some(values[i].decl.name.as_ref()?.text.as_str()))
                .collect();
            self.out.push(Diagnostic::new(
                Code::RecursiveValue,
                value.path,
                name.span,
                match members.iter().any(|&i| values[i].decl.refines.is_some()) {
                    // A refinement is its base (SPEC.md §7.23.1).
                    true => format!(
                        "values {} are each other's base and would have no end; a refinement \
                         refines a value that does not lead back to it",
                        names(&cycle)
                    ),
                    false => format!(
                        "values {} contain each other by embedding and would have infinite \
                         size; wrap one field in `Option` or `List`, or make one of them an \
                         aggregate",
                        names(&cycle)
                    ),
                },
            ));
        }
    }
}

/// Tarjan's algorithm; returns the strongly connected components.
fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct State<'e> {
        edges: &'e [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(s: &mut State<'_>, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on_stack[v] = true;
        for &w in &s.edges[v] {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(iw) if s.on_stack[w] => s.low[v] = s.low[v].min(iw),
                Some(_) => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            let mut component = Vec::new();
            while let Some(w) = s.stack.pop() {
                s.on_stack[w] = false;
                component.push(w);
                if w == v {
                    break;
                }
            }
            s.out.push(component);
        }
    }
    let n = edges.len();
    let mut s = State {
        edges,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.out
}

/// Resolves dimension and state names inside one aggregate (SPEC.md §7.3).
struct Resolver<'r> {
    path: &'r str,
    dimensions: &'r HashMap<&'r str, &'r Dimension>,
    names: Vec<&'r str>,
    dimensions_complete: bool,
    /// The names that are values, not dimensions: the fields, and an
    /// action's parameters; `name is S` on one is `E0226` (SPEC.md §7.7).
    values: Vec<&'r str>,
    /// The aggregate's owned lists with their entities (SPEC.md §7.14.1).
    lists: &'r [(String, &'r Decl)],
    /// Per entity of the program, its own owned lists, for conditions on
    /// them inside `for each` (SPEC.md §7.14.10).
    entity_lists: &'r HashMap<String, Vec<(String, &'r Decl)>>,
}

impl Resolver<'_> {
    fn dimension<'d>(&'d self, checker: &mut Checker<'_>, name: &Name) -> Option<&'d Dimension> {
        if let Some(d) = self.dimensions.get(name.text.as_str()) {
            return Some(d);
        }
        if self.values.contains(&name.text.as_str()) {
            checker.report(
                Diagnostic::new(
                    Code::TypeMismatch,
                    self.path,
                    name.span,
                    format!(
                        "`is` with states tests a state dimension; `{}` is a value, not a \
                         dimension",
                        name.text
                    ),
                )
                .with_expected("a state dimension")
                .with_found(name.text.clone()),
            );
            return None;
        }
        if self.dimensions_complete {
            checker.report(
                Diagnostic::new(
                    Code::UnknownDimension,
                    self.path,
                    name.span,
                    format!("unknown state dimension `{}`", name.text),
                )
                .with_expected("a state dimension of this aggregate")
                .with_found(name.text.clone())
                .with_fix(suggestion(name, self.names.iter().copied())),
            );
        }
        None
    }

    fn state(&self, checker: &mut Checker<'_>, dimension: &Dimension, state: &Name) {
        if dimension.states.iter().any(|s| s.name.text == state.text) || dimension.has_broken_states
        {
            return;
        }
        checker.report(
            Diagnostic::new(
                Code::UnknownState,
                self.path,
                state.span,
                format!(
                    "`{}` is not a state of dimension `{}`",
                    state.text, dimension.name.text
                ),
            )
            .with_expected(format!("a state of `{}`", dimension.name.text))
            .with_found(state.text.clone())
            .with_fix(suggestion(
                state,
                dimension.states.iter().map(|s| s.name.text.as_str()),
            )),
        );
    }

    /// An owned list of the aggregate, or `E0224`.
    fn list<'d>(&'d self, checker: &mut Checker<'_>, name: &Name) -> Option<&'d Decl> {
        if let Some((_, line)) = self.lists.iter().find(|(l, _)| *l == name.text) {
            return Some(line);
        }
        if self.dimensions_complete {
            checker.report(
                Diagnostic::new(
                    Code::UnknownField,
                    self.path,
                    name.span,
                    format!(
                        "`{}` is not an owned list of the aggregate (a `List` field whose \
                         element is an entity)",
                        name.text
                    ),
                )
                .with_expected("an owned list of the aggregate")
                .with_found(name.text.clone())
                .with_fix(suggestion(name, self.lists.iter().map(|(l, _)| l.as_str()))),
            );
        }
        None
    }

    /// A state dimension of an entity, or `E0205`.
    fn line_dimension<'d>(
        &self,
        checker: &mut Checker<'_>,
        line: &'d Decl,
        name: &Name,
    ) -> Option<&'d Dimension> {
        if let Some(d) = line.dimensions.iter().find(|d| d.name.text == name.text) {
            return Some(d);
        }
        if !line.has_broken_members {
            let of = line.name.as_ref().map_or("", |n| n.text.as_str());
            checker.report(
                Diagnostic::new(
                    Code::UnknownDimension,
                    self.path,
                    name.span,
                    format!("unknown state dimension `{}` of entity `{of}`", name.text),
                )
                .with_expected(format!("a state dimension of `{of}`"))
                .with_found(name.text.clone())
                .with_fix(suggestion(
                    name,
                    line.dimensions.iter().map(|d| d.name.text.as_str()),
                )),
            );
        }
        None
    }

    /// Checks the atoms of a tag expression. `moved` are the dimensions the
    /// action moves, which its guard must not mention (E0207). `line` is
    /// the loop line of the enclosing `for each` and its entity.
    fn expr(
        &self,
        checker: &mut Checker<'_>,
        expr: &Expr,
        moved: &[&str],
        line: Option<(&str, &Decl)>,
    ) {
        for leaf in expr.leaves() {
            match leaf {
                Expr::Is { dimension, states } => {
                    if moved.contains(&dimension.text.as_str()) {
                        checker.report(Diagnostic::new(
                            Code::GuardMentionsOwnDimension,
                            self.path,
                            dimension.span,
                            format!(
                                "a `requires` rule must not mention `{}`, which the action \
                                 moves; list the allowed states before `->` instead",
                                dimension.text
                            ),
                        ));
                        continue;
                    }
                    if let Some(d) = self.dimension(checker, dimension) {
                        for state in states {
                            self.state(checker, d, state);
                        }
                    }
                }
                Expr::Quant {
                    owner: Some(owner),
                    list,
                    dimension,
                    states,
                    ..
                } => {
                    // Quantifiers read one level down (SPEC.md §7.14.10):
                    // in `for each`, the loop entity's own lists.
                    if let Some((current, entity)) = line
                        && current == owner.text
                    {
                        let of = entity.name.as_ref().map_or("", |n| n.text.as_str());
                        let own = self.entity_lists.get(of).map_or(&[][..], |l| &l[..]);
                        match own.iter().find(|(l, _)| *l == list.text) {
                            Some((_, child)) => {
                                if let Some(d) = self.line_dimension(checker, child, dimension) {
                                    for state in states {
                                        self.state(checker, d, state);
                                    }
                                }
                            }
                            None => checker.report(
                                Diagnostic::new(
                                    Code::UnknownField,
                                    self.path,
                                    list.span,
                                    format!(
                                        "`{}` is not an owned list of entity `{of}` (a `List` field \
                                         whose element is an entity)",
                                        list.text
                                    ),
                                )
                                .with_expected(format!("an owned list of `{of}`"))
                                .with_found(list.text.clone())
                                .with_fix(suggestion(list, own.iter().map(|(l, _)| l.as_str()))),
                            ),
                        }
                    } else if let Some((_, entity)) =
                        self.lists.iter().find(|(l, _)| *l == owner.text)
                    {
                        let of = entity.name.as_ref().map_or("", |n| n.text.as_str());
                        checker.report(
                            Diagnostic::new(
                                Code::UnknownField,
                                self.path,
                                list.span,
                                format!(
                                    "`all` and `any` read one level down: `{}` is a list \
                                     of `{of}`. Write an invariant in `{of}` over `{}` and \
                                     quantify over `{}` here",
                                    list.text, list.text, owner.text
                                ),
                            )
                            .with_expected("a dimension of the entities of the list")
                            .with_found(format!("{}.{}", owner.text, list.text)),
                        );
                    } else {
                        checker.report(not_a_loop_line(self.path, owner, line.map(|l| l.0)));
                    }
                }
                Expr::Quant {
                    list,
                    dimension,
                    states,
                    ..
                } => {
                    let Some(decl) = self.list(checker, list) else {
                        continue;
                    };
                    if let Some(d) = self.line_dimension(checker, decl, dimension) {
                        for state in states {
                            self.state(checker, d, state);
                        }
                    }
                }
                Expr::LineIs {
                    line: name,
                    dimension,
                    states,
                } => match line {
                    Some((current, decl)) if current == name.text => {
                        if let Some(d) = self.line_dimension(checker, decl, dimension) {
                            for state in states {
                                self.state(checker, d, state);
                            }
                        }
                    }
                    _ => checker.report(not_a_loop_line(self.path, name, line.map(|l| l.0))),
                },
                // A part the state checker cannot read (SPEC.md §7.7).
                Expr::Data(v) => {
                    let (message, found) = if matches!(expr, Expr::Data(v) if !tests_states(v)) {
                        (
                            "a rule on data is not supported here yet; this rule may read states only \
                             (an invariant of an aggregate may read data)",
                            "rule on data",
                        )
                    } else {
                        (
                            "a rule here may read states only, and a test of states must be one the \
                             state checker reads (one test in a lambda); rules that mix states \
                             and data are supported in an action's `requires` and `if`, and in \
                             an invariant of an aggregate that tests only the aggregate's own \
                             states",
                            "rule mixing states and data",
                        )
                    };
                    checker.report(
                        Diagnostic::new(Code::NotYetSupported, self.path, v.span, message)
                            .with_found(found),
                    );
                }
                _ => {}
            }
        }
    }
}

/// `E0225` for `name.something` where `name` is not the loop's line.
fn not_a_loop_line(path: &str, name: &Name, current: Option<&str>) -> Diagnostic {
    let message = match current {
        Some(line) => format!(
            "`{}` is not the entity of this `for each`; that is `{line}`",
            name.text
        ),
        None => format!(
            "`{}` is not the entity of a `for each`; outside a loop, read entities with \
             `lines |> all(lambda line => line.dimension is State)` and change one with \
             `list[key]`",
            name.text
        ),
    };
    let diagnostic = Diagnostic::new(Code::UnknownParameter, path, name.span, message)
        .with_expected("the entity of an enclosing `for each`")
        .with_found(name.text.clone());
    match current {
        Some(line) => diagnostic.with_fix(suggestion(name, [line])),
        None => diagnostic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use entia_syntax::parse_source;

    fn check_files(sources: &[(&str, &str)]) -> Vec<(&'static str, String, u32, u32)> {
        let lowered: Vec<(String, SourceFile)> = sources
            .iter()
            .map(|(path, text)| {
                let parsed = parse_source(path, text.as_bytes());
                let mut syntax = parsed.lower();
                // These tests are about other rules: an aggregate that
                // declares no identity gets one (SPEC.md §7.33.1).
                if let Some(decl) = &mut syntax.decl
                    && decl.kind == DeclKind::Aggregate
                    && decl.fields.iter().all(|f| f.identity.is_none())
                {
                    let with = parse_source(
                        "Z.aggregate.entia",
                        b"aggregate Z {\n    identity key0: String\n}\n",
                    )
                    .lower();
                    let field = with.decl.expect("an aggregate").fields.remove(0);
                    decl.fields.insert(0, field);
                }
                (path.to_string(), syntax)
            })
            .collect();
        let files: Vec<File<'_>> = program_files(lowered.iter().map(|(p, s)| (p.as_str(), s)))
            .into_iter()
            .collect();
        let mut out: Vec<_> = check(&files)
            .into_iter()
            .map(|d| (d.code, d.file, d.span.start.line, d.span.start.column))
            .collect();
        out.sort();
        out
    }

    fn codes(sources: &[(&str, &str)]) -> Vec<&'static str> {
        check_files(sources).into_iter().map(|d| d.0).collect()
    }

    #[test]
    fn distance_counts_transpositions() {
        assert_eq!(distance("lifecycel", "lifecycle"), 1);
        assert_eq!(distance("Custmer", "Customer"), 1);
        assert_eq!(distance("", "abc"), 3);
        assert_eq!(closest("Strin", ["String", "Int"]), Some("String"));
        assert_eq!(closest("Closed", ["Open", "Done"]), None);
    }

    #[test]
    fn builtin_names_cannot_be_declared() {
        assert_eq!(
            codes(&[("String.value.entia", "value String { a: Int }")]),
            ["E0200"]
        );
    }

    #[test]
    fn field_dimension_clash_in_either_order() {
        assert_eq!(
            codes(&[(
                "T.aggregate.entia",
                "aggregate T { p: state { start A {} }, p: Int }"
            )]),
            ["E0204"]
        );
    }

    #[test]
    fn self_recursive_value_and_aggregate_cycles() {
        assert_eq!(codes(&[("V.value.entia", "value V { v: V }")]), ["E0208"]);
        // Aggregate references break cycles; aggregates may reference
        // themselves. A reference is written `Identity<A>` (SPEC.md §7.58).
        assert_eq!(
            codes(&[
                ("A.aggregate.entia", "aggregate A { identity k: Int, b: B }"),
                ("B.value.entia", "value B { a: Identity<A> }"),
                (
                    "N.aggregate.entia",
                    "aggregate N { identity k: Int, parent: Option<Identity<N>>, next: Identity<N> }"
                ),
            ]),
            Vec::<&str>::new()
        );
        // The bare name is the whole aggregate, which no field holds.
        assert_eq!(
            codes(&[
                ("A.aggregate.entia", "aggregate A { identity k: Int, b: B }"),
                ("B.value.entia", "value B { a: A }"),
            ]),
            ["E0298"]
        );
    }

    #[test]
    fn one_report_per_cycle_at_first_file() {
        assert_eq!(
            check_files(&[
                ("A.value.entia", "value A { b: B }"),
                ("B.value.entia", "value B { c: C }"),
                ("C.value.entia", "value C { a: A }"),
            ]),
            [("E0208", "A.value.entia".to_string(), 1, 7)]
        );
    }

    #[test]
    fn invariant_atoms_are_resolved() {
        assert_eq!(
            codes(&[(
                "T.aggregate.entia",
                "aggregate T { s: state { start A {} }, invariants { i: s is A or t is A or s is B } }"
            )]),
            ["E0205", "E0206"]
        );
    }

    #[test]
    fn unknown_dimension_skips_its_states() {
        assert_eq!(
            codes(&[
                (
                    "T.aggregate.entia",
                    "aggregate T { s: state { start A {} } }"
                ),
                ("T.go.action.entia", "action T.go() { x: Q to R }"),
            ]),
            ["E0205"]
        );
    }

    #[test]
    fn cascades_from_broken_syntax_are_collapsed() {
        // The broken state `b {}` might have been the missing one.
        assert_eq!(
            codes(&[
                ("T.aggregate.entia", "aggregate T { s: state { b {} } }"),
                ("T.go.action.entia", "action T.go() { s: A to B }"),
            ]),
            Vec::<&str>::new()
        );
        // A declaration with a broken name is not declared, and not unknown.
        assert_eq!(
            codes(&[
                ("Money.value.entia", "value money { a: Int }"),
                ("T.value.entia", "value T { m: Money }"),
            ]),
            Vec::<&str>::new()
        );
        // Reserved-kind declarations are not unknown either.
        assert_eq!(
            codes(&[
                ("OrderPlaced.entia", "event OrderPlaced { }"),
                ("T.value.entia", "value T { e: OrderPlaced }"),
            ]),
            Vec::<&str>::new()
        );
    }

    const ORDER: &str = "aggregate Order {
        number: String
        note: Option<String>
        lines: List<Int>
        lifecycle: state { start Draft {}, start Placed { at: Date }, Confirmed { at: Date, by: String } }
        payment: state { start Unpaid {}, start Paid {} }
    }";

    fn with_order(path: &str, text: &str) -> Vec<(&'static str, String, u32, u32)> {
        let path: &'static str = Box::leak(path.to_string().into_boxed_str());
        let text: &'static str = Box::leak(text.to_string().into_boxed_str());
        check_files(&[("sales/Order.aggregate.entia", ORDER), (path, text)])
    }

    fn order_codes(path: &str, text: &str) -> Vec<&'static str> {
        with_order(path, text).into_iter().map(|d| d.0).collect()
    }

    #[test]
    fn action_files_sit_beside_their_aggregate() {
        assert_eq!(
            order_codes("sales/Order.go.action.entia", "action Order.go() {}"),
            Vec::<&str>::new()
        );
        assert_eq!(
            order_codes("sales/Order.gone.action.entia", "action Order.go() {}"),
            ["E0213"]
        );
        assert_eq!(
            order_codes("sales/order.go.action.entia", "action Order.go() {}"),
            ["E0213"]
        );
        assert_eq!(
            order_codes("sales/Ordr.go.action.entia", "action Ordr.go() {}"),
            ["E0218"]
        );
        assert_eq!(
            order_codes("other/Order.go.action.entia", "action Order.go() {}"),
            ["E0219"]
        );
        assert_eq!(
            order_codes("Order.go.action.entia", "action Order.go() {}"),
            ["E0219"]
        );
        // A dotted file holding anything but an action.
        assert_eq!(
            order_codes("sales/Order.go.action.entia", "value Go { a: Int }"),
            ["E0213"]
        );
        // A value is not an aggregate.
        assert_eq!(
            codes(&[
                ("V.value.entia", "value V { a: Int }"),
                ("V.go.action.entia", "action V.go() {}")
            ]),
            ["E0218"]
        );
        // An aggregate whose name is broken is not unknown.
        assert_eq!(
            codes(&[
                ("t.aggregate.entia", "aggregate t { }"),
                ("t.go.action.entia", "action t.go() {}")
            ]),
            ["E0100"; 0]
        );
    }

    #[test]
    fn change_action_rules() {
        let c = |body: &str| {
            order_codes(
                "sales/Order.go.action.entia",
                &format!("action Order.go(d: Date, s: String, i: Int, o: Option<String>) {body}"),
            )
        };
        assert_eq!(
            c("{ lifecycle: Draft to Placed { at := d } }"),
            Vec::<&str>::new()
        );
        // Placed to Confirmed carries `at`; `by` must be supplied.
        assert_eq!(c("{ lifecycle: Placed to Confirmed }"), ["E0223"]);
        assert_eq!(
            c("{ lifecycle: Placed to Confirmed { by := s } }"),
            Vec::<&str>::new()
        );
        // Draft or Placed to Confirmed: `at` does not carry from Draft.
        assert_eq!(
            c("{ lifecycle: Draft or Placed to Confirmed { by := s } }"),
            ["E0223"]
        );
        assert_eq!(c("{ lifecycle: Draft to Placed { at := s } }"), ["E0226"]);
        assert_eq!(c("{ lifecycle: Draft to Placed { at := x } }"), ["E0225"]);
        assert_eq!(
            c("{ lifecycle: Draft to Placed { at := d, by := s } }"),
            ["E0224"]
        );
        assert_eq!(
            c("{ lifecycle: Draft to Placed { at := d, at := d } }"),
            ["E0222"]
        );
        assert_eq!(
            c("{ lifecycle: Draft to Placed { at := d }, lifecycle: Placed to Draft }"),
            ["E0222"]
        );
        assert_eq!(
            c("{ lifecycle: Draft to Placed { at := d }, payment: Unpaid to Paid }"),
            Vec::<&str>::new()
        );
        assert_eq!(
            c(
                "{\n    requires {\n        paid: payment is Paid\n    }\n    lifecycle: Draft to Placed { at := d }\n}"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(
            c(
                "{\n    requires {\n        draft: lifecycle is Draft\n    }\n    lifecycle: Draft to Placed { at := d }\n}"
            ),
            ["E0207"]
        );
        assert_eq!(c("{ lifecycl: Draft to Placed }"), ["E0205"]);
        assert_eq!(c("{ lifecycle: Draft to Plced }"), ["E0206"]);
        // Field edits.
        assert_eq!(
            c("{ number := s, note := s, lines.append(i), lines.remove(i) }"),
            ["E0222"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines.append(i) }"),
            Vec::<&str>::new()
        );
        assert_eq!(c("{ number := i }"), ["E0226"]);
        assert_eq!(c("{ numbr := s }"), ["E0224"]);
        assert_eq!(c("{ lifecycle := s }"), ["E0224"]);
        assert_eq!(c("{ lines.push(i) }"), ["E0227"]);
        assert_eq!(c("{ number.append(s) }"), ["E0226"]);
        assert_eq!(c("{ lines.append(s) }"), ["E0226"]);
        assert_eq!(c("{ note := o, number := q }"), ["E0225"]);
        // Parameters.
        assert_eq!(
            order_codes(
                "sales/Order.go.action.entia",
                "action Order.go(a: Int, a: Strin) {}"
            ),
            ["E0201", "E0221"]
        );
    }

    #[test]
    fn constructor_rules() {
        let c = |body: &str| {
            order_codes(
                "sales/Order.place.constructor.entia",
                &format!(
                    "constructor Order.place(k: Identity<Order>, d: Date, s: String, l: List<Int>, o: Option<String>) {{ return Order {} }}",
                    body.replacen("{ ", "{ key0 := k, ", 1)
                ),
            )
        };
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle: Draft, payment: Unpaid }"),
            Vec::<&str>::new()
        );
        assert_eq!(
            c(
                "{ number := s, note := s, lines := l, lifecycle: Placed { at := d }, payment: Paid }"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(
            c("{ number := s, lines := l, lifecycle: Draft, payment: Unpaid }"),
            ["E0223"]
        );
        // Every dimension is given its start state.
        assert_eq!(
            c("{ number := s, note := o, lines := l, payment: Unpaid }"),
            ["E0223"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle: Placed, payment: Paid }"),
            ["E0223"]
        );
        assert_eq!(
            c(
                "{ number := s, number := s, note := o, lines := l, lifecycle: Draft, payment: Paid }"
            ),
            ["E0222"]
        );
        assert_eq!(
            c(
                "{ number := s, note := o, lines := l, lifecycle: Draft, payment: Paid, payment: Unpaid }"
            ),
            ["E0222"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle := s, payment: Paid }"),
            ["E0223", "E0224"]
        );
        assert_eq!(
            c("{ number: Draft, note := o, lines := l, lifecycle: Draft, payment: Paid }"),
            ["E0223", "E0224"]
        );
        assert_eq!(
            c("{ number := d, note := o, lines := l, lifecycle: Draft, payment: Paid }"),
            ["E0226"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle: Draft, payment: Pending }"),
            ["E0206"]
        );
        // A start state is never filled in, even one without fields.
        assert_eq!(
            codes(&[
                (
                    "T.aggregate.entia",
                    "aggregate T { s: state { start A { x: Int }, B {} } }"
                ),
                (
                    "T.make.constructor.entia",
                    "constructor T.make() { return T {} }"
                ),
            ]),
            ["E0223"]
        );
    }

    #[test]
    fn deletion_requires_is_checked() {
        assert_eq!(
            order_codes(
                "sales/Order.purge.deletion.entia",
                "deletion Order.purge() { requires { paid: payment is Paid } }"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(
            order_codes(
                "sales/Order.purge.deletion.entia",
                "deletion Order.purge() { requires { paid: paymnt is Paid } }"
            ),
            ["E0205"]
        );
    }

    #[test]
    fn unknown_type_suggests_closest() {
        let lowered = parse_source("T.value.entia", b"value T { c: Custmer }").lower();
        let customer = parse_source(
            "Customer.aggregate.entia",
            b"aggregate Customer { identity key: String }",
        )
        .lower();
        let files = [
            File {
                path: "Customer.aggregate.entia",
                syntax: &customer,
            },
            File {
                path: "T.value.entia",
                syntax: &lowered,
            },
        ];
        let diagnostics = check(&files);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].fix.as_ref().unwrap().edits[0].text,
            "Customer"
        );
    }
}
