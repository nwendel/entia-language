//! Name resolution and type checking for values and aggregates (SPEC.md §1.3,
//! §4–§7.3). Runs on the lowered AST of every file; syntax-broken pieces were
//! already dropped there, and the checker skips diagnostics that would only
//! repeat an earlier error (cascade collapsing, SPEC.md §10.1).

mod actions;
mod alike;
mod alone;
mod asked;
pub mod belongs;
mod combination;
mod commands;
pub mod core;
mod counts;
pub mod dates;
pub mod decided;
mod enumeration;
mod expansion;
mod functions;
mod generics;
pub mod held;
pub mod imports;
pub mod intrinsics;
pub mod model;
pub mod names;
pub mod needs;
pub mod run;
pub mod standard;
pub mod states;
mod steps;
pub mod texts;
pub mod track;

use entia_diagnostics::{Code, Diagnostic, Fix, Severity, Span, written};
use entia_syntax::ast::{Decl, DeclKind, Dimension, Field, Name, SourceFile, TypeRef};
use std::collections::{BTreeMap, HashMap, HashSet};

/// One file of the program: its path relative to the checked directory
/// (`/`-separated) and its lowered syntax. Files are given in path order.
#[derive(Clone, Copy)]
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
        files: Vec::new(),
        names: std::cell::OnceCell::new(),
        other_identify: false,
        limit_uses: BTreeMap::new(),
        limit_gives: BTreeMap::new(),
        given_as_limit: Vec::new(),
        wider_depth: Default::default(),
        decided: BTreeMap::new(),
        for_every: false,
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
        promises: false,
        in_rule: false,
        start_sites: Vec::new(),
        invariants: Vec::new(),
        limits: HashMap::new(),
        held_in_values: HashSet::new(),
        type_parameters: HashMap::new(),
        witnessing: None,
        unmade: Vec::new(),
        no_places: BTreeMap::new(),
        agreements: Vec::new(),
        shape_limits: HashMap::new(),
        unusable: HashSet::new(),
        instances: Vec::new(),
        instance_base: 0,
        given: Vec::new(),
        run_name: None,
        within: Vec::new(),
        pasted: Vec::new(),
        checking: None,
        lambdas: Vec::new(),
        kept_types: Vec::new(),
        kept_cases: Vec::new(),
        named_functions: Vec::new(),
        named_at: Vec::new(),
        called_as: Vec::new(),
        fitted: Vec::new(),
        holding: Vec::new(),
        tested: Vec::new(),
        hidden: Vec::new(),
        standard: false,
        choices: Choices::new(),
        effects: None,
        typed_commands: Vec::new(),
        commands: HashMap::new(),
        command_calls: Vec::new(),
        compared: Vec::new(),
        calling: None,
        misplaced: HashSet::new(),
        constructors: Vec::new(),
        actions: Vec::new(),
        unsound: HashSet::new(),
        called_at: None,
        stopped: Vec::new(),
        loops_around: 0,
        left_by_rounds: HashMap::new(),
        making: None,
        gives: Vec::new(),
        gives_known: false,
        waits: HashSet::new(),
        returned: None,
        bodies: Vec::new(),
        own_rules: HashMap::new(),
        unlisted: HashMap::new(),
        read_names: HashMap::new(),
        requests: std::cell::RefCell::new(BTreeMap::new()),
        one_use: HashSet::new(),
        seen: std::cell::RefCell::default(),
        asked: None,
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
                .expect("an accepted program's refinements resolve")
                .kept(),
        })
        .collect();
    let choice_cases = (checker.choice_order.iter())
        .map(|name| {
            let cases = checker.choice_cases(name).into_iter().flatten();
            cases.map(|ty| ty.kept()).collect()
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
    let mut functions = functions;
    let mut bodies = std::mem::take(&mut checker.bodies);
    if checker.out.is_empty() {
        needs::of_constructors(&mut functions, &mut bodies);
    }
    TypedProgram {
        refined_shapes,
        aggregate_fields,
        functions,
        commands: std::mem::take(&mut checker.typed_commands),
        invariants: std::mem::take(&mut checker.invariants),
        bodies,
        agreements: std::mem::take(&mut checker.agreements),
        refinements,
        value_fields,
        one_use: std::mem::take(&mut checker.one_use),
        named_at: std::mem::take(&mut checker.named_at),
        choice_cases,
        kept: checker.kept_run(),
    }
}

/// What the checker gives the run form (SPEC.md §11.3).
pub(crate) struct TypedProgram {
    pub(crate) functions: Vec<run::Function>,
    pub(crate) commands: Vec<run::Function>,
    pub(crate) invariants: Vec<run::Invariant>,
    pub(crate) bodies: Vec<run::Bodies>,
    pub(crate) agreements: Vec<run::Agreement>,
    pub(crate) refinements: Vec<core::Refinement>,
    pub(crate) value_fields: Vec<Vec<core::Ty>>,
    pub(crate) one_use: HashSet<String>,
    pub(crate) named_at: Vec<(usize, String, Span)>,
    /// Per declared choice its cases, with their refinements.
    pub(crate) choice_cases: Vec<Vec<core::Ty>>,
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
    only_reasons(&mut checker.out);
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
    (reported(files, checker.out, &instances), checker.choices)
}

/// Without the errors that say only that the compiler could not read a
/// declaration ([`Code::NotRead`]), where another error may be the reason.
pub fn only_reasons(diagnostics: &mut Vec<Diagnostic>) {
    let silent = Code::NotRead.id();
    if (diagnostics.iter()).any(|d| d.severity == Severity::Error && d.code != silent) {
        diagnostics.retain(|d| d.code != silent);
    }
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
    reported(files, checker.out, &instances)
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

/// Whether the parser left something of this file out, and said why.
fn broken(syntax: &entia_syntax::ast::SourceFile) -> bool {
    syntax.broken_function
        || syntax.broken_constant
        || (syntax.decl.as_ref()).is_some_and(|d| {
            d.has_broken_members || d.dimensions.iter().any(|s| s.has_broken_states)
        })
        || (syntax.action.as_ref()).is_some_and(|a| a.has_broken_members)
        || (syntax.command.as_ref()).is_some_and(|c| c.has_broken_members)
        || (syntax.function.as_ref()).is_some_and(|f| f.has_broken_members)
}

/// The diagnostics without those that say nothing ([`only_reasons`]; what
/// the parser reported is a reason too) and without repeats: a value made from a value with type
/// parameters is checked where that value is written (SPEC.md §7.49.6),
/// so what is wrong with it is reported there once.
fn reported(
    files: &[File<'_>],
    mut diagnostics: Vec<Diagnostic>,
    instances: &generics::Expanded,
) -> Vec<Diagnostic> {
    only_reasons(&mut diagnostics);
    if files.iter().any(|file| broken(file.syntax)) {
        diagnostics.retain(|d| d.code != Code::NotRead.id());
    }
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

struct Checker<'a> {
    /// The standard library: the types and operators that are built in
    /// (SPEC.md §7.21).
    library: &'static standard::Library,
    /// The files of the program, and what each of them sees, worked out when
    /// it is asked for (SPEC.md §1.5.3).
    files: Vec<File<'a>>,
    names: std::cell::OnceCell<names::Names>,
    /// The program declares a `withIdentity` of its own.
    other_identify: bool,
    /// The uses of an operator or a function that a type parameter's limit
    /// asks for, each by its file and its first operand, with the types that the
    /// limit states of its parameters (SPEC.md §7.24.3).
    limit_uses: BTreeMap<(String, Span, String), Vec<core::Ty>>,
    /// What the limit of a type parameter says of an expression in the body of a
    /// generic function that reads a field, or uses an operator, a function or a
    /// constant, that the limit asks for: its type, by its place. In a use it is
    /// of that type too, also where the type that it is used with has a narrower one.
    limit_gives: BTreeMap<(String, Span), core::Ty>,
    /// How a value of one type becomes one of another in the run form, reading it
    /// as parameter 0: of those that `limit_gives` asked for.
    given_as_limit: Vec<(core::Ty, core::Ty, run::Expr)>,
    /// How many looks for an operator or a function that takes wider types are
    /// inside each other now (SPEC.md §7.24.3).
    wider_depth: std::cell::Cell<usize>,
    /// The function or operator that each call in the body of a generic
    /// function means, decided once for every type and not again for each use
    /// (SPEC.md §7.22.3); by the file, the first argument and the name.
    decided: BTreeMap<(String, Span, String), &'a str>,
    /// The use of a function limited to an entity that stands for every type
    /// is being checked: a `String` in place of the entity (SPEC.md §7.22.6).
    for_every: bool,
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
    /// The body being read has an `ensures`.
    promises: bool,
    /// Whether a rule of a block of rules is being read ([`Checker::rule`]).
    in_rule: bool,
    /// The sites in the body read where a new aggregate or entity is given a
    /// state that may be no `start` state, with the name of the dimension.
    start_sites: Vec<(usize, String)>,
    /// The typed invariants of the values (SPEC.md §7.19.1).
    invariants: Vec<run::Invariant>,
    /// The files of actions that are not where or what they should be.
    misplaced: HashSet<&'a str>,
    /// The constructors, in the order of their functions.
    constructors: Vec<(&'a str, &'a entia_syntax::ast::Action)>,
    /// Every other action, constructor and deletion, with its file.
    actions: Vec<(&'a str, &'a entia_syntax::ast::Action)>,
    /// The files of the actions with a report, which their callers do not
    /// repeat.
    unsound: HashSet<&'a str>,
    /// Where the action being checked calls the action being read.
    called_at: Option<(&'a str, Span)>,
    /// What each `return` of the action being written into the body of
    /// another leaves known (SPEC.md §7.12.12).
    stopped: Vec<functions::Here>,
    /// How many loops are around the line being checked.
    loops_around: usize,
    /// What the rounds of the loops inside a loop leave known, as they were last
    /// read with it: each by the function being typed, its block and its first
    /// slot.
    left_by_rounds: HashMap<(Option<String>, usize, usize), functions::Known>,
    /// The constructor being checked.
    making: Option<&'a entia_syntax::ast::Action>,
    /// What each of `constructors` gives (SPEC.md §7.25.1): `None` while
    /// that is not known yet, and for one with a report where it returns.
    gives: Vec<Option<core::Ty>>,
    /// Every constructor that can be is in `gives`.
    gives_known: bool,
    /// The constructors called in the body being read of which it is not
    /// known what they give.
    waits: HashSet<usize>,
    /// The type of the first return of the constructor being read to know
    /// what it gives, whose type is known.
    returned: Option<core::Ty>,
    /// The aggregates' actions as bodies (SPEC.md §7.12.11).
    bodies: Vec<run::Bodies>,
    /// The type parameters of the function whose header or body is being
    /// checked for every type they can stand for (SPEC.md §7.22.3): they
    /// are declared as shapes without fields meanwhile. Each with its limit,
    /// as it is written.
    limits: HashMap<String, String>,
    /// Those of `limits` that the header puts in a value, `Box<Item>`, so that
    /// they stand for values only (SPEC.md §7.49.3).
    held_in_values: HashSet<String>,
    /// The type parameters among `limits` whose limit is a shape, with the
    /// shape (SPEC.md §7.24.3).
    shape_limits: HashMap<String, &'a Decl>,
    /// What the type parameters stand for in the use of a function that is
    /// being typed (SPEC.md §7.22.5).
    type_parameters: HashMap<String, core::Ty>,
    /// The generic function whose body is being checked for
    /// every type.
    witnessing: Option<String>,
    /// What has no run form there, each as the one that stands for it knows
    /// it (`functions/unmade.rs`).
    unmade: Vec<String>,
    /// Where something is made for each item of a list there, which is no
    /// place that something can be known of.
    no_places: BTreeMap<(String, Span), ()>,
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
    /// The actions whose calls are being written into the body of
    /// an action, outer first.
    within: Vec<String>,
    /// Their bodies written so far.
    pasted: Vec<run::Pasted>,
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
    /// The functions given by a name that stands for a call of them.
    named_functions: Vec<functions::NamedFunction>,
    /// Where each of those is given (`run::Program::named_at`).
    named_at: Vec<(usize, String, Span)>,
    /// The functions given for another type than their own (SPEC.md §7.63.5).
    called_as: Vec<functions::CalledAs>,
    /// The types that are read as others by a function of the run form (SPEC.md
    /// §7.63.4, §7.63.5).
    fitted: Vec<functions::Fitted>,
    /// The functions that say whether a rule holds of what they are made of.
    holding: Vec<functions::Holds>,
    /// The functions that say whether the rules of a refinement hold.
    tested: Vec<functions::Tested>,
    /// The types of the program that the type parameters of a function
    /// of the standard library hide while it is checked.
    hidden: Vec<(&'a str, Declared<'a>)>,
    /// The files are those of the standard library (SPEC.md §7.21):
    /// `intrinsic`, `=` and `/=` are theirs to declare.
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
    /// The literals that are given only to be compared, while their operands
    /// are checked (`Checker::operands`).
    compared: Vec<(String, Span)>,
    /// The command whose body is being checked, and its file.
    calling: Option<(String, String)>,
    /// The lets of the command being checked that hold every aggregate of a
    /// type a store gives, where the place that reads one says which type:
    /// it, once met (SPEC.md §7.28.3).
    unlisted: HashMap<usize, Option<String>>,
    /// The names read in the command being checked that may hold an
    /// aggregate, by their places among `sites` ([`held`]).
    read_names: HashMap<usize, String>,
    /// The invariants of each aggregate and entity.
    own_rules: HashMap<&'a str, Vec<run::OwnRule>>,
    /// The values made from values with type parameters that the checker
    /// asked for and did not find, by name (SPEC.md §7.49.6).
    requests: std::cell::RefCell<BTreeMap<String, generics::Request>>,
    /// What goes to `run::Program::one_use`.
    one_use: HashSet<String>,
    /// What was found of the expressions around the one being checked.
    seen: std::cell::RefCell<functions::Seen>,
    /// The type that the place of an expression asks for, and where that
    /// expression is, until it is checked (SPEC.md §7.22.4).
    asked: Option<(entia_diagnostics::Span, core::Ty)>,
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
        let entry = (written(used).to_string(), key.to_string());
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

    /// What each file of the program sees (SPEC.md §1.5.3).
    pub(crate) fn names(&self) -> &names::Names {
        (self.names).get_or_init(|| names::Names::new(self.files.iter().copied()))
    }

    /// Whether a call of `withIdentity` in the file `path` is of the standard
    /// library's (SPEC.md §7.34.7).
    fn identifies(&self, path: &str) -> bool {
        self.library.identifies()
            && (!self.other_identify || self.names().means_library(path, standard::IDENTIFY))
    }

    fn declare(&mut self, files: &[File<'a>]) {
        self.files = files.to_vec();
        self.other_identify = names::declares(files, standard::IDENTIFY);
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
                    DeclKind::Value => {
                        // The states of a `state` are the cases of a choice
                        // (SPEC.md §7.1.3), named by the state.
                        let of = decl.instance_of.as_deref();
                        if let Some((state, d)) = of.and_then(|of| self.declared.get_key_value(of))
                            && d.kind == DeclKind::State
                            && !self.choice_order.contains(state)
                        {
                            self.choice_order.push(state);
                        }
                        self.value_order.push(&name.text)
                    }
                    // One with a type parameter is only a limit, and not in the
                    // run form (SPEC.md §7.24.2).
                    DeclKind::Shape if decl.type_parameters.is_empty() => {
                        self.shape_order.push(&name.text)
                    }
                    _ => {}
                }
            }
            let stem = file_stem(file.path);
            let required = format!(
                "{}.{}",
                written(&name.text),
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
    /// here; `in_list`: a `List` of it may be. Its `Identity<Entity>` is a
    /// value, and may be named wherever one may (SPEC.md §7.14.9).
    pub(crate) fn line_type_use(&mut self, path: &str, ty: &TypeRef, direct: bool, in_list: bool) {
        // What a function takes and gives is looked at with its type, and what
        // a value with type parameters is given with its limits.
        if ty.name.text == "function" || self.generic_value(&ty.name.text).is_some() {
            return;
        }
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
            let named = ty.name.text == "Identity" || in_list && ty.name.text == "List";
            self.line_type_use(path, arg, named, false);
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
        // As for an entity.
        if name == "function" || self.generic_value(name).is_some() {
            return;
        }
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
        // Only a command deletes, and keeps what that gives in a `let` until
        // the store's `delete` takes it (SPEC.md §7.16.3); one without an
        // identity stands where a whole one may (§7.34.6).
        let of_one = matches!(ty.args.as_deref(), Some([of]) if self.is_aggregate(&of.name.text)
            || self.limits.contains_key(&of.name.text));
        if of_one && (name == "Deleted" || name == "Unidentified" && !whole) {
            let written = generics::type_text(ty);
            self.report(
                Diagnostic::new(
                    Code::MisplacedAggregate,
                    path,
                    ty.name.span,
                    match name.as_str() {
                        "Deleted" => format!(
                            "`{written}` is what a deletion gives: the command that deleted \
                             keeps it in a `let` until the store's `delete` takes it"
                        ),
                        _ => format!(
                            "`{written}` is a whole aggregate that has no identity yet, which \
                             only a command holds and a function reads (its parameters and \
                             result, also inside `List` or `Option`)"
                        ),
                    },
                )
                .with_found(written),
            );
        }
        // `Identity<Order>` is the reference itself.
        if matches!(name.as_str(), "Identity" | "Unidentified" | "Deleted") {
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

    /// Whether an identity may be of this type (SPEC.md §7.14.1, §7.35.1):
    /// `String`, `Int` or `Date`, a value whose fields are each one of
    /// those, or a refinement or an enumeration of any of these, at the
    /// identity and at a field alike.
    fn fits_identity(&self, ty: &TypeRef) -> bool {
        // One whose bases go round is reported where it is declared.
        let Some(ty) = self.under_refinements(ty) else {
            return true;
        };
        let simple = |ty: &TypeRef| {
            ty.args.is_none() && matches!(ty.name.text.as_str(), "String" | "Int" | "Date")
        };
        // One with type parameters is the value made for these types.
        let made = ty.args.as_ref().and_then(|_| self.resolve(ty));
        let name = match &made {
            Some(crate::core::Ty::ValueRef(name)) => name.as_str(),
            _ => ty.name.text.as_str(),
        };
        simple(ty)
            || (ty.args.is_none() || made.is_some())
                && self.declared.get(name).is_some_and(|d| {
                    d.kind == DeclKind::Value
                        && d.decl.intrinsic.is_none()
                        && d.decl.cases.is_empty()
                        && d.decl.dimensions.is_empty()
                        && !d.decl.fields.is_empty()
                        && (d.decl.fields.iter())
                            .all(|f| self.under_refinements(&f.ty).is_none_or(simple))
                })
    }

    /// The type a refinement or an enumeration refines, through all between
    /// (SPEC.md §7.23.1), or `ty` itself when it is neither; `None` when
    /// they refine each other in a circle.
    fn under_refinements<'t>(&'t self, ty: &'t TypeRef) -> Option<&'t TypeRef> {
        let mut seen: Vec<&str> = Vec::new();
        let mut at = ty;
        while at.args.is_none()
            && let Some(declared) = self.declared.get(at.name.text.as_str())
            && let Some(base) = &declared.decl.refines
        {
            if seen.contains(&at.name.text.as_str()) {
                return None;
            }
            seen.push(&at.name.text);
            at = base;
        }
        Some(at)
    }

    /// `identity` marks the one identity field of an entity (SPEC.md
    /// §7.14.1) or of an aggregate (SPEC.md §7.33.1).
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
                        "an identity is a `String`, an `Int`, a `Date`, a value whose fields are \
                         each one of those, or a refinement of one of these",
                    )
                    .with_expected(
                        "`String`, `Int`, `Date`, a value of those, or a refinement of one",
                    )
                    .with_found(generics::type_text(&field.ty)),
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

    fn decl_members(&mut self, path: &'a str, decl: &'a Decl) {
        let aggregate = decl.kind == DeclKind::Aggregate;
        self.keys(path, decl);
        if decl.kind == DeclKind::Shape {
            self.shape_signatures(path, decl);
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
        // The types of a value made from one with type parameters were checked
        // where they are written.
        let own_fields: &[Field] = match decl.expanded || !decl.instance_args.is_empty() {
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
            } else {
                self.kept_in_states(path, dimension);
            }
        }

        if decl.kind == DeclKind::Entity
            && let Some(name) = &decl.name
        {
            self.owns_itself(path, decl, &name.text);
        }
        // What an invariant says is checked with the bodies.
        let mut seen = Seen::new();
        for name in decl.invariants.iter().map(|i| &i.name) {
            if let Some(first) = seen.add(name) {
                self.duplicate(Code::DuplicateInvariant, path, name, first, "invariant");
            }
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
            if (dimension.states.iter()).any(|s| s.name.text == written(&state.text)) {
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
        self.line_type_use(path, &field.ty, false, aggregate && top_level);
        self.aggregate_type_use(path, &field.ty, false);
        // A function is kept only in values, which stay inside the program
        // (SPEC.md §7.50.4).
        if aggregate {
            self.kept_outside(path, &field.ty, "a field of an aggregate or an entity");
        }
    }

    /// What the base of a refinement is where it is no value (SPEC.md
    /// §7.23.1).
    fn refines_no_value(&self, base: &TypeRef) -> Option<&'static str> {
        let kind = self.declared.get(base.name.text.as_str()).map(|d| d.kind);
        Some(match (base.name.text.as_str(), kind) {
            ("List" | "Option", _) => "a `List` or an `Option`",
            ("Identity", None) => "an identity, whose rules are those of the type it holds",
            ("Unidentified" | "Deleted", None) => "what a store takes",
            (_, Some(DeclKind::Shape)) => "a shape",
            (_, Some(DeclKind::Entity)) => "an entity",
            (_, Some(DeclKind::Aggregate)) => "an aggregate",
            _ => return None,
        })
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
        if let Some(reason) = self.refines_no_value(base) {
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
        let mut seen: Vec<(String, Option<core::Ty>)> = Vec::new();
        for case in &decl.cases {
            let text = generics::type_text(case);
            if seen.iter().any(|(other, _)| *other == text) {
                self.report(invalid(
                    case.name.span,
                    format!("`{text}` is a case of `{}` already", name.text),
                ));
                continue;
            }
            if text == name.text {
                self.report(invalid(
                    case.name.span,
                    format!("`{}` cannot be a case of itself", name.text),
                ));
                continue;
            }
            self.type_ref(path, case);
            let ty = self.resolve(case);
            let message = match &ty {
                Some(ty) => self.no_case(ty).map(|what| {
                    format!("`{text}` {what} and is no value; a case of a choice is a value")
                }),
                // Not declared: reported by `type_ref`.
                None => None,
            };
            // Which case a value is, its type says.
            let one = ty.as_ref().and_then(|ty| {
                seen.iter().find_map(|(other, of)| {
                    let of = of.as_ref()?;
                    let (small, large) = match (self.is_one_of(ty, of), self.is_one_of(of, ty)) {
                        (true, _) => (&text, other),
                        (_, true) => (other, &text),
                        _ => return None,
                    };
                    Some(format!(
                        "a value of `{small}` is one of `{large}` too, and both are cases of `{}`: \
                         its type does not say which of them it is",
                        name.text
                    ))
                })
            });
            if let Some(message) = message.or(one) {
                self.report(invalid(case.name.span, message).with_expected("a value"));
            }
            seen.push((text, ty));
        }
    }

    /// What `ty` is, where it is no value and so no case of a choice (SPEC.md
    /// §7.29.2).
    fn no_case(&self, ty: &core::Ty) -> Option<&'static str> {
        match ty {
            core::Ty::List(of) | core::Ty::Option(of) => self.no_case(of).map(|what| match what {
                "is an aggregate" => "holds an aggregate",
                "is an entity" => "holds an entity",
                what => what,
            }),
            core::Ty::Aggregate(_) | core::Ty::Unidentified(_) | core::Ty::Deleted(_) => {
                Some("is an aggregate")
            }
            core::Ty::EntityRef(_) => Some("is an entity"),
            core::Ty::ValueRef(name) if self.is_shape(name) => Some("is a shape"),
            _ => None,
        }
    }

    fn type_ref(&mut self, path: &str, ty: &TypeRef) {
        let name = &ty.name;
        // `function(Item): Bool` (SPEC.md §7.39.1): a function reads, and may
        // give, whole entities and aggregates (§7.58.1).
        if name.text == "function" {
            for inner in ty.args.iter().flatten() {
                self.type_ref(path, inner);
                if inner.name.text != "function" {
                    let whole = functions::whole_inside(inner);
                    self.line_type_use(path, whole, true, false);
                    self.aggregate_type_use(path, whole, true);
                }
            }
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
            // `Identity<Money>`: the types of the standard library limit
            // their type parameters too. (A shape in a `List` is `E0250`.)
            Some(1)
                if let Some((parameter, limit)) = self.library.limit_of_type(&name.text)
                    && limit != "Type"
                    && let Some([of]) = ty.args.as_deref()
                    && let Some(found) = self.resolve(of)
                    && let Some(why) = self.kind_miss(&found, limit) =>
            {
                let limited = (parameter, limit);
                self.beyond_limit(path, of.name.span, &found, limited, &name.text, &[why]);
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
            let limit = type_parameter.limit.text.as_str();
            if let Some(why) = self.value_misses(generic, type_parameter, &found) {
                let limited = (type_parameter.name.text.as_str(), limit);
                let of = generic.name.as_ref().map_or("", |n| n.text.as_str());
                self.beyond_limit(path, arg.name.span, &found, limited, of, &[why]);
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
                let value = matches!(declared.kind, DeclKind::Value | DeclKind::State);
                (declared.path == f.path && value).then_some(declared)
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
        // The value that `ty` names itself, not what a list, an option or a
        // function of it does.
        let named = |ty: &TypeRef| match &ty.args {
            None => index.get(ty.name.text.as_str()).copied(),
            // A value with type parameters contains what the value made from
            // it does (SPEC.md §7.49.7).
            Some(_) if generic_values.contains(ty.name.text.as_str()) => (index
                .get(generics::type_text(ty).as_str()))
            .or_else(|| index.get(ty.name.text.as_str()))
            .copied(),
            Some(_) => None,
        };
        let all_named = |tys: Vec<&TypeRef>| tys.into_iter().filter_map(named).collect();
        let states = |v: &Declared<'a>| v.decl.dimensions.iter().flat_map(|d| &d.states);
        // What a value of it always has in it (SPEC.md §7.23.1, §7.31.2).
        let always: Vec<Vec<usize>> = (values.iter())
            .map(|v| {
                let fields = v.decl.fields.iter().map(|f| &f.ty);
                let parts = fields.chain(&v.decl.refines).chain(&v.decl.sides);
                all_named(parts.collect())
            })
            .collect();
        // What it has in it where it is this case or state (SPEC.md §7.1.3,
        // §7.29.2): one of these.
        let one_of: Vec<Vec<Vec<usize>>> = (values.iter())
            .map(|v| {
                let cases = v.decl.cases.iter().map(|case| vec![case]);
                let states = states(v).map(|s| s.fields.iter().map(|f| &f.ty).collect());
                cases.chain(states).map(all_named).collect()
            })
            .collect();
        // The values of which one can be made: from what needs no other, and on
        // from those (SPEC.md §5.3).
        let mut made = vec![false; values.len()];
        loop {
            let can = |parts: &Vec<usize>| parts.iter().all(|&i| made[i]);
            let more: Vec<usize> = (0..values.len())
                .filter(|&i| !made[i] && can(&always[i]))
                .filter(|&i| one_of[i].is_empty() || one_of[i].iter().any(can))
                .collect();
            if more.is_empty() {
                break;
            }
            more.into_iter().for_each(|i| made[i] = true);
        }
        let never: Vec<Vec<usize>> = (0..values.len())
            .map(|i| {
                let parts = always[i].iter().chain(one_of[i].iter().flatten());
                parts.copied().filter(|&k| !made[i] && !made[k]).collect()
            })
            .collect();
        // What a value of it is: its base, whatever that names (SPEC.md
        // §7.23.1), its sides, and one of its cases. A choice that names itself
        // is reported there.
        let is: Vec<Vec<usize>> = (values.iter().enumerate())
            .map(|(i, v)| {
                let bases = (v.decl.refines.iter()).flat_map(|ty| self.refinements_in(ty));
                let bases = bases.filter_map(|name| index.get(name).copied());
                let cases = v.decl.cases.iter().filter_map(named).filter(|&k| k != i);
                let based = v.decl.refines.iter().filter_map(named);
                (bases
                    .chain(based)
                    .chain(v.decl.sides.iter().filter_map(named)))
                .chain(cases)
                .collect()
            })
            .collect();
        let mut reported: HashSet<usize> = HashSet::new();
        let cycles = (strongly_connected(&is).into_iter().map(|c| (&is, c)))
            .chain(strongly_connected(&never).into_iter().map(|c| (&never, c)));
        for (edges, component) in cycles {
            let cyclic = component.len() > 1 || edges[component[0]].contains(&component[0]);
            // Values made from one with type parameters contain each other
            // as it does, which is reported there.
            let made = component
                .iter()
                .all(|&i| values[i].decl.instance_of.is_some());
            // One that would make ever bigger types of itself, reported already.
            let grows = (self.out.iter()).any(|d| {
                d.found
                    .as_deref()
                    .is_some_and(|f| [generics::GROWS, generics::GROWS_HERE].contains(&f))
                    && component.iter().any(|&i| values[i].path == d.file)
            });
            // A choice that is a case of its own is reported at that case.
            let own_case = (component.iter())
                .any(|&i| (values[i].decl.cases.iter()).any(|case| named(case) == Some(i)));
            if !cyclic || made || grows || own_case && component.len() == 1 {
                continue;
            }
            if component.iter().any(|i| reported.contains(i)) {
                continue;
            }
            reported.extend(&component);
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
                match (std::ptr::eq(edges, &is), &cycle[..]) {
                    (true, [one]) => format!(
                        "`{one}` is its own base and would have no end; a refinement refines \
                         a value that does not lead back to it"
                    ),
                    (true, _) => format!(
                        "each of {} is another of them, by its base, its sides or its cases, \
                         so none says what it is; hold the one in a field, a `List` or an \
                         `Option` of the other",
                        names(&cycle)
                    ),
                    (false, [one]) => format!(
                        "no `{one}` can ever be made: it always holds another one; hold it in a \
                         `List` or an `Option`, or give it a case that holds none"
                    ),
                    (false, _) => format!(
                        "none of {} can ever be made: each always holds another of them; hold \
                         one in a `List` or an `Option`, or give it a case that holds none",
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
                ("T.go.action.entia", "action T.go() { self.x := R }"),
            ]),
            ["E0224"]
        );
    }

    #[test]
    fn cascades_from_broken_syntax_are_collapsed() {
        // The broken state `b {}` might have been the missing one.
        assert_eq!(
            codes(&[
                ("T.aggregate.entia", "aggregate T { s: state { b {} } }"),
                ("T.go.action.entia", "action T.go() { self.s := B }"),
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
        lifecycle: Life
        payment: Pay
    }";
    const LIFE: &str = "state Life {
        start Draft {}, start Placed { at: Date }, Confirmed { at: Date, by: String }
        transitions { Draft to Placed, Draft or Placed or Confirmed to Confirmed }
    }";
    const PAY: &str = "state Pay {
        start Unpaid {}, start Paid {}
        transitions { Unpaid or Paid to Paid }
    }";

    fn with_order(path: &str, text: &str) -> Vec<(&'static str, String, u32, u32)> {
        let path: &'static str = Box::leak(path.to_string().into_boxed_str());
        let text: &'static str = Box::leak(text.to_string().into_boxed_str());
        check_files(&[
            ("sales/Order.aggregate.entia", ORDER),
            ("sales/Life.state.entia", LIFE),
            ("sales/Pay.state.entia", PAY),
            (path, text),
        ])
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
            c("{ self.lifecycle := Placed { at := d } }"),
            Vec::<&str>::new()
        );
        // Every field of the new state is written, also one that the state
        // before has: nothing is taken along (SPEC.md §7.12.3).
        assert_eq!(c("{ self.lifecycle := Confirmed }"), ["E0223"]);
        assert_eq!(c("{ self.lifecycle := Confirmed { by := s } }"), ["E0223"]);
        assert_eq!(
            c(
                "{\n    requires {\n        placed: self.lifecycle is Placed\n    }\n    self.lifecycle := Confirmed { at := self.at, by := s }\n}"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(c("{ self.lifecycle := Placed { at := s } }"), ["E0226"]);
        assert_eq!(c("{ self.lifecycle := Placed { at := x } }"), ["E0225"]);
        assert_eq!(
            c("{ self.lifecycle := Placed { at := d, by := s } }"),
            ["E0224"]
        );
        assert_eq!(
            c("{ self.lifecycle := Placed { at := d, at := d } }"),
            ["E0222"]
        );
        assert_eq!(
            c("{ self.lifecycle := Placed { at := d }, self.lifecycle := Draft }"),
            ["E0294"]
        );
        assert_eq!(
            c("{ self.lifecycle := Placed { at := d }, self.payment := Paid }"),
            Vec::<&str>::new()
        );
        assert_eq!(
            c(
                "{\n    requires {\n        paid: self.payment is Paid\n    }\n    self.lifecycle := Placed { at := d }\n}"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(
            c(
                "{\n    requires {\n        draft: self.lifecycle is Draft\n    }\n    self.lifecycle := Placed { at := d }\n}"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(c("{ self.lifecycl := Placed }"), ["E0224"]);
        assert_eq!(c("{ self.lifecycle := Plced }"), ["E0206"]);
        // Field edits.
        assert_eq!(
            c("{ self.number := s, self.note := s, self.lines.append(i), self.lines.remove(i) }"),
            Vec::<&str>::new()
        );
        assert_eq!(
            c("{ self.number := s, self.note := o, self.lines.append(i) }"),
            Vec::<&str>::new()
        );
        assert_eq!(c("{ self.number := i }"), ["E0226"]);
        assert_eq!(c("{ self.numbr := s }"), ["E0224"]);
        assert_eq!(c("{ self.lifecycle := s }"), ["E0226"]);
        assert_eq!(c("{ self.lifecycle := self.payment }"), ["E0226"]);
        assert_eq!(c("{ self.payment := self.payment }"), ["E0294"; 0]);
        assert_eq!(c("{ self.lines.push(i) }"), ["E0227"]);
        assert_eq!(c("{ self.number.append(s) }"), ["E0226"]);
        assert_eq!(c("{ self.lines.append(s) }"), ["E0226"]);
        assert_eq!(c("{ self.note := o, self.number := q }"), ["E0225"]);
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
            c("{ number := s, note := o, lines := l, lifecycle := Draft, payment := Unpaid }"),
            Vec::<&str>::new()
        );
        assert_eq!(
            c(
                "{ number := s, note := s, lines := l, lifecycle := Placed { at := d }, payment := Paid }"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(
            c("{ number := s, lines := l, lifecycle := Draft, payment := Unpaid }"),
            ["E0223"]
        );
        // Every dimension is given its start state.
        assert_eq!(
            c("{ number := s, note := o, lines := l, payment := Unpaid }"),
            ["E0223"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle := Placed, payment := Paid }"),
            ["E0223"]
        );
        assert_eq!(
            c(
                "{ number := s, number := s, note := o, lines := l, lifecycle := Draft, payment := Paid }"
            ),
            ["E0222"]
        );
        assert_eq!(
            c(
                "{ number := s, note := o, lines := l, lifecycle := Draft, payment := Paid, payment := Unpaid }"
            ),
            ["E0222"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle := s, payment := Paid }"),
            ["E0226"]
        );
        assert_eq!(
            c("{ number := Draft, note := o, lines := l, lifecycle := Draft, payment := Paid }"),
            ["E0249"]
        );
        assert_eq!(
            c("{ number := d, note := o, lines := l, lifecycle := Draft, payment := Paid }"),
            ["E0226"]
        );
        assert_eq!(
            c("{ number := s, note := o, lines := l, lifecycle := Draft, payment := Pending }"),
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
                "deletion Order.purge() { requires { paid: self.payment is Paid } }"
            ),
            Vec::<&str>::new()
        );
        assert_eq!(
            order_codes(
                "sales/Order.purge.deletion.entia",
                "deletion Order.purge() { requires { paid: self.paymnt is Paid } }"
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
