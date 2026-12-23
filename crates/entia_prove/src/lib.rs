//! Proves value invariants and `requires` clauses (SPEC.md §7.19).
//!
//! For every function and every value invariant of the run form, each
//! place marked `At` (a `Name { }`, a `with { }`, a call) gives proof
//! obligations: the invariants of the value built there, or the callee's
//! `requires`. An obligation is a formula over the function's parameters;
//! it is written as an SMT-LIB script (`script`, pure text, tested without
//! a solver) and Z3 decides it.
//!
//! TRUSTED: this translation and Z3's answer "unsat". A counterexample is
//! shown as Z3 gives it. What is proved is stated in SPEC.md §7.19.4; the
//! Lean statement of soundness is an open obligation (PLAN.md X3).

use entia_check::core::{TagExpr, Ty};
use entia_check::run::{
    Aggregate, ArithOp, Create, DataInvariant, Expr, FnStmt, Function, LoopInvariant, NamedRule,
    OrderOp, Program, ProofStep, Requires, RuleAt, Val, declared_name, function_text,
};
use entia_check::standard::StoreOp;
use entia_diagnostics::{Code, Diagnostic, ExampleValue, Rule, Span};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::rc::Rc;

pub mod certify;
pub mod constants;
mod reach;
mod sums;

/// The Z3 version linked in.
pub fn solver_version() -> String {
    z3::full_version().to_string()
}

/// A symbolic value: the shape of the data with SMT terms at the leaves.
#[derive(Debug, Clone, PartialEq)]
enum Sym {
    Bool(String),
    Int(String),
    Dec(String),
    /// A `String`, `Date` or `Instant`: an integer that stands for the
    /// text (only equality is defined on text, SPEC.md §7.17.5).
    Text(String),
    Record(usize, Vec<Sym>),
    Option {
        some: String,
        value: Box<Sym>,
    },
    /// A list whose items are known (shared: a constant's list is read
    /// in every round of a loop over it).
    List(Rc<Vec<Sym>>),
    /// A list whose count is known as an `Int` term that is at least 0
    /// (SPEC.md §7.40.4). With a number, its items are known by their
    /// positions: the list of `Unit::lists` with that number (§7.43.5).
    Items(String, Option<usize>),
    /// A choice (SPEC.md §7.29.7): the index of its case, and a value for
    /// every case, of which only the one at the index is meant.
    Choice {
        tag: String,
        cases: Vec<Sym>,
    },
    /// An aggregate in a command (SPEC.md §7.28.2): its
    /// fields.
    Aggregate(Vec<Sym>),
    /// An entity (SPEC.md §7.45.8), by its index among the entities: its
    /// fields and the index of the state each dimension is in.
    Entity {
        entity: usize,
        fields: Vec<Sym>,
        tags: Vec<String>,
    },
}

/// What an obligation is about, for the message.
#[derive(Clone)]
enum Goal {
    Invariant {
        value: String,
        name: String,
    },
    Requires {
        function: String,
        name: String,
    },
    /// What `function` promises of its result (SPEC.md §7.43.3).
    Ensures {
        function: String,
        name: String,
    },
    /// An invariant of a loop of `function`: before the first round, or
    /// after a round.
    Loop {
        function: String,
        name: String,
        first: bool,
    },
    /// An operator of the program gives what the standard library writes
    /// once for the shape its types fit (SPEC.md §7.24.4).
    Agrees {
        function: String,
        shape: String,
    },
}

#[derive(Clone)]
struct Obligation {
    site: usize,
    goal: Goal,
    /// The facts in force at the place: the path through `and`, `or` and
    /// `implies` that leads there.
    path: Vec<String>,
    term: String,
    /// A value about which nothing is known was in play when the
    /// obligation arose: a model is then not a counterexample.
    approximate: bool,
}

/// A call in a command that fails when `failing` holds (SPEC.md §7.16.4):
/// a rule of what it calls that is false, or two entities of one type in
/// what a constructor makes with one identity.
#[derive(Clone)]
struct Refutation {
    site: usize,
    path: Vec<String>,
    failing: String,
    code: Code,
    message: String,
    rule: Option<Rule>,
}

/// The owned lists of an entity: its fields that are lists of entities
/// (SPEC.md §7.14.10).
fn owned_lists(program: &Program, entity: usize, fields: &[Sym]) -> Vec<Sym> {
    program.entities[entity]
        .fields
        .iter()
        .zip(fields)
        .filter(|(f, _)| matches!(&f.ty, Ty::List(item) if matches!(**item, Ty::EntityRef(_))))
        .map(|(_, sym)| sym.clone())
        .collect()
}

/// Every entity of a list whose items are known, at any depth, by its
/// type and its identity (SPEC.md §7.14.1).
fn entities_in(program: &Program, list: &Sym, found: &mut Vec<(usize, Sym)>) {
    let Sym::List(items) = list else {
        return;
    };
    for item in items.iter() {
        if let Sym::Entity { entity, fields, .. } = item {
            let key = program.entities[*entity].key;
            if let Some(id) = fields.get(key) {
                found.push((*entity, id.clone()));
            }
            for inner in owned_lists(program, *entity, fields) {
                entities_in(program, &inner, found);
            }
        }
    }
}

/// A call of the function being proved to itself (SPEC.md §7.17.4).
#[derive(Clone)]
struct SelfCall {
    site: usize,
    path: Vec<String>,
    args: Vec<Sym>,
}

/// The symbolic evaluation of one function or invariant.
#[derive(Clone)]
struct Unit<'p> {
    program: &'p Program,
    /// The values whose invariants `valid` is stating, inside out: a value
    /// that holds itself (in a list) is not gone into again.
    validating: Vec<usize>,
    /// Every constant declared, with its sort, in order.
    consts: Vec<(String, &'static str)>,
    /// The constants that stand for the parameters, with what they are
    /// called in a counterexample.
    shown: Vec<(String, String)>,
    /// The constants among `shown` that are the case of a function kept in
    /// a field (SPEC.md §7.50.6), with the name of each function: an
    /// example names the function.
    kept_tags: Vec<(String, Vec<String>)>,
    /// The constants among `shown` that are the state of a dimension, with
    /// the names of its states: an example names the state.
    state_tags: Vec<(String, Vec<String>)>,
    /// The constants that stand for a text.
    text_names: Vec<String>,
    /// Text literals and the integers that stand for them.
    texts: BTreeMap<String, usize>,
    /// A constant about which nothing is known was needed: a model is then
    /// not a counterexample.
    approximate: bool,
    /// Entities read as valid keep their types' rules, but not those of
    /// their invariants that read data: what a change the steps do not
    /// follow leaves (SPEC.md §7.45.3).
    unknown_entities: bool,
    fresh: usize,
    obligations: Vec<Obligation>,
    /// The calls of constructors, actions and deletions in a command that
    /// may fail on every run that reaches them (SPEC.md §7.16.4): each is
    /// reported when its `failing` term is proved where the call is
    /// reached and that place can be reached.
    refutations: Vec<Refutation>,
    /// The conditions under which the place being read is reached.
    guards: Vec<String>,
    /// What is known of the results of calls that are not read through:
    /// they are valid, where the call is reached.
    extra: Vec<String>,
    /// The functions being read: the one proved, then the ones called.
    stack: Vec<usize>,
    self_calls: Vec<SelfCall>,
    /// The places of the subject where a refinement is proved, with the
    /// refinement.
    refine_sites: &'p [(usize, usize)],
    /// `length` of a text is read (SPEC.md §7.23.7).
    uses_length: bool,
    /// `trim` of a text is read (SPEC.md §7.23.8).
    uses_trim: bool,
    /// `isInt` or `toInt` of a text is read (SPEC.md §7.27.2).
    uses_to_int: bool,
    /// The compiler worked out `trim`, `isInt` or `toInt` of a text
    /// written in the program itself (SPEC.md §7.59.2).
    folded_texts: bool,
    /// The lists whose items are known by their positions (SPEC.md
    /// §7.43.5, §7.45.9): what each is.
    lists: Vec<ListDef>,
    /// What stands for the parts of the items of those lists: functions
    /// of a position, with the sort of what they give.
    funs: Vec<(String, usize, &'static str)>,
    /// What stands for the functions kept in fields that are not known
    /// (SPEC.md §7.50.6): for a part of the result of each kept type, a
    /// function of the arguments and of the function kept, with the sorts
    /// it takes and the sort it gives.
    kept_funs: Vec<(String, Vec<&'static str>, &'static str)>,
    /// The lists inside items of lists made so far, by name and the
    /// positions of the item they are in.
    inner_lists: HashMap<(String, Vec<String>), usize>,
    /// Whether a function kept in a field that is not known was called: a
    /// model is then no example, since no function written may give it.
    kept_called: bool,
    /// Whether two lists whose items are not all known, or two functions
    /// kept in fields that are not known, were compared: a run the solver
    /// finds may then not be one (`equal`), as a kept function it shows
    /// may be one the program does not have.
    lists_compared: bool,
    /// The tags of the functions kept in fields that are not known.
    kept_tag_terms: HashSet<String>,
    /// What stands for a list given to an unknown kept function, by its
    /// number among `lists`: the same list, the same term.
    kept_lists: Vec<(usize, String)>,
    /// The calls of functions read through so far, outside any reading
    /// "for every position", with their arguments and results: the same
    /// function on the same arguments gives the same result (SPEC.md
    /// §7.43.5).
    calls: Vec<Call>,
    /// Whether what has been read leaves something of a value open that
    /// another reading may choose otherwise (the order of the items a
    /// loop appended, `picked`): then two calls are said to be one.
    loose: bool,
    /// How many lists there were when each reading "for every position"
    /// that is going on began: a list made inside one may differ at each
    /// position.
    bound_lists: Vec<usize>,
    /// The positions of an item being made, outermost first (an item of
    /// a list inside an item of a list has two): what `constant` makes is
    /// then a function of them, a part of the item at those positions.
    position: Vec<String>,
    /// How many readings "for every position" are going on (SPEC.md
    /// §7.43.5): inside one, nothing new may be assumed.
    bound: usize,
    /// The positions found in lists so far (SPEC.md §7.45.9), by list,
    /// field and key.
    found: Vec<(String, String)>,
    /// What the positions found inside readings "for every position" are:
    /// each is a function of the positions around it, and each fact is
    /// stated for all of them, so it holds wherever it is read.
    definitions: Vec<String>,
    /// The sums of loops that add (SPEC.md §7.46): the functions declared
    /// for them and what holds of those by how they are chosen.
    sums: sums::Sums,
    /// The rounds of loops read one by one so far (SPEC.md §7.42.6), at
    /// most `UNROLLED`.
    unrolled: usize,
    /// The items of `ListDef::Rounded` lists named so far, by list and
    /// position, with whether reading them needed a value about which
    /// nothing is known.
    rounded: HashMap<(usize, String), (Sym, bool)>,
    /// The `Int` terms that `defined` gave a name of its own, by name, so
    /// that the numbers a name can be are known (`bounds`).
    named_ints: HashMap<String, String>,
    /// The rounds of the loops read exactly that are going on (§7.46.7),
    /// outermost first: what a command answers in one of them is a
    /// function of them (SPEC.md §7.46.9).
    rounds: Vec<String>,
    /// Facts stated for every such round: they hold in each.
    round_facts: Vec<String>,
    /// The lists loops read exactly appended to, outside other rounds.
    picked_lists: Vec<PickedList>,
    /// The names each list a loop read exactly has (`rank`, `place`,
    /// `appended`, `before`, `kept prefix`).
    families: Vec<Vec<String>>,
    /// The reading of a loop each of `families` is made by: lists of one
    /// loop read one another, so they go together (`Unit::focused`).
    family_loops: Vec<usize>,
    /// Facts that two things are the same (the same call, `same_call`):
    /// they tell of a list what is known of another, so they do not make
    /// a goal read the other (`Unit::focused`).
    links: Vec<String>,
    /// What lists loops over the same rounds may have in common, to be
    /// proved (`settle_merges`).
    merges: Vec<Merge>,
    /// What was proved of them: facts of every obligation.
    merged: Vec<String>,
    /// The long terms given a name of their own, in the search for a run
    /// (SPEC.md §7.47): there each call reads every part of the aggregate
    /// the call before it left several times, so the terms written out
    /// would grow by a factor with every call. `None` in a proof: its
    /// script is what Lean re-checks.
    named: Option<Named>,
}

/// The terms named so far, by what they say, and their definitions in
/// order: a name, the positions it is a function of, its sort and the term.
#[derive(Clone, Default)]
struct Named {
    terms: HashMap<String, String>,
    definitions: Vec<(String, Vec<String>, &'static str, String)>,
}

/// How long a term is at least that is given a name (`Unit::named_term`).
const LONG_TERM: usize = 100;

/// The names written `|name|` in `text`, each once, in order.
fn names_in(text: &str) -> Vec<&str> {
    let mut out: Vec<&str> = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find('|') {
        let Some(j) = rest[i + 1..].find('|') else {
            break;
        };
        let name = &rest[i..i + j + 2];
        if !out.contains(&name) {
            out.push(name);
        }
        rest = &rest[i + j + 2..];
    }
    out
}

/// A call of a function read through, outside any reading "for every
/// position" (`Prover::calls`).
#[derive(Clone)]
struct Call {
    function: usize,
    args: Vec<Sym>,
    result: Sym,
    /// Whether what its reading knows holds wherever the proof goes on:
    /// it was read under no condition (`guards`) and in no round of a
    /// loop (`rounds`), so every fact it stated holds unconditionally.
    /// Then a later call of the same function on the same arguments is
    /// its result again, without reading the body once more.
    shared: bool,
    /// Whether reading the body needed a value about which nothing is
    /// known, and whether it left something open (`approximate`, `loose`).
    approximate: bool,
    loose: bool,
}

/// A lemma about two lists loops over the same rounds appended to: where
/// `premise` holds, `conclusion` does, proved from the facts that name
/// only `want`.
#[derive(Clone)]
struct Merge {
    premise: String,
    conclusion: String,
    want: Vec<String>,
}

/// The names of lists loops read exactly made (`rank`, `place`,
/// The parts of `goal` that must each hold: of `and`, and of `if c then
/// false else x` (`(not c)` and `x`) and `if c then x else false`, as the
/// formulas are written (SPEC.md §7.46.9). One part when it is not several.
fn conjuncts(goal: &str) -> Vec<String> {
    use sums::S;
    fn walk(s: &S, out: &mut Vec<String>) {
        if let S::List(items) = s
            && let Some(S::Atom(head)) = items.first()
        {
            match (head.as_str(), items.len()) {
                ("and", _) => {
                    items[1..].iter().for_each(|i| walk(i, out));
                    return;
                }
                ("ite", 4) => match (&items[2], &items[3]) {
                    (S::Atom(f), x) if f == "false" => {
                        out.push(format!("(not {})", sums::print(&items[1])));
                        walk(x, out);
                        return;
                    }
                    (x, S::Atom(f)) if f == "false" => {
                        walk(&items[1], out);
                        walk(x, out);
                        return;
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        out.push(sums::print(s));
    }
    let Some(parsed) = sums::parse(goal) else {
        return vec![goal.to_string()];
    };
    let mut out = Vec::new();
    walk(&parsed, &mut out);
    out
}

/// `appended`, `before`, `kept prefix`) that `text` reads.
fn machinery(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find('|') {
        let after = &rest[i + 1..];
        let Some(j) = after.find('|') else { break };
        let name = &after[..j];
        let kinds = ["rank ", "place ", "appended ", "before ", "kept prefix "];
        if kinds.iter().any(|k| {
            name.strip_prefix(k)
                .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
        }) {
            let quoted = format!("|{name}|");
            if !out.contains(&quoted) {
                out.push(quoted);
            }
        }
        rest = &after[j + 1..];
    }
    out
}

/// The most rounds of loops one proof reads one by one (SPEC.md §7.42.6):
/// past that, a loop is read as for any numbers.
const UNROLLED: usize = 100_000;

/// The most calls one proof remembers to say that the same call gives the
/// same result (SPEC.md §7.43.5): each new call is compared with them.
const REMEMBERED: usize = 64;

/// The number an `Int` term is when it is a literal: `3`, `(- 3)`, or
/// `+`, `-` and `*` of such.
fn literal(term: &str) -> Option<i64> {
    let term = term.trim();
    if let Ok(n) = term.parse::<i64>() {
        return Some(n);
    }
    let inner = term.strip_prefix('(')?.strip_suffix(')')?;
    let (op, rest) = inner.split_once(' ')?;
    // The operands: literals themselves, split at the top level.
    let mut args = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (i, c) in rest.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1)?,
            ' ' if depth == 0 => {
                if i > start {
                    args.push(literal(&rest[start..i])?);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < rest.len() {
        args.push(literal(&rest[start..])?);
    }
    match (op, args.as_slice()) {
        ("-", [a]) => a.checked_neg(),
        ("-", [a, rest @ ..]) if !rest.is_empty() => {
            rest.iter().try_fold(*a, |acc, b| acc.checked_sub(*b))
        }
        ("+", [_, ..]) => args.iter().try_fold(0i64, |acc, b| acc.checked_add(*b)),
        ("*", [_, ..]) => args.iter().try_fold(1i64, |acc, b| acc.checked_mul(*b)),
        _ => None,
    }
}

/// A part of a term as [`simplified`] reads it: a literal it worked out,
/// or a term it could not.
enum Folded {
    Int(i128),
    Bool(bool),
    Term(String),
}

impl Folded {
    fn term(self) -> String {
        match self {
            Folded::Int(n) if n < 0 => format!("(- {})", -n),
            Folded::Int(n) => n.to_string(),
            Folded::Bool(b) => b.to_string(),
            Folded::Term(t) => t,
        }
    }
}

/// The top-level parts of a term in parentheses: its operator and its
/// operands; `None` for an atom.
fn parts(term: &str) -> Option<Vec<&str>> {
    let inner = term.strip_prefix('(')?.strip_suffix(')')?;
    let mut out = Vec::new();
    let (mut depth, mut start, mut bar) = (0usize, 0usize, false);
    for (i, c) in inner.char_indices() {
        match c {
            '|' => bar = !bar,
            '(' if !bar => depth += 1,
            ')' if !bar => depth = depth.checked_sub(1)?,
            ' ' if depth == 0 && !bar => {
                if i > start {
                    out.push(&inner[start..i]);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < inner.len() {
        out.push(&inner[start..]);
    }
    (depth == 0 && !out.is_empty()).then_some(out)
}

/// `term` with what its literals decide worked out (SPEC.md §7.42.6.1):
/// `+ - *`, comparisons, `and or not => ite` of literal integers and
/// truth values, and an `ite` whose test is decided by its branch. What
/// reads anything else stays as it is.
fn simplified(term: &str) -> Folded {
    let term = term.trim();
    if let Ok(n) = term.parse::<i128>() {
        return Folded::Int(n);
    }
    match term {
        "true" => return Folded::Bool(true),
        "false" => return Folded::Bool(false),
        _ => {}
    }
    let Some(parts) = parts(term) else {
        return Folded::Term(term.to_string());
    };
    let (op, args) = (parts[0], &parts[1..]);
    if op == "ite" && args.len() == 3 {
        return match simplified(args[0]) {
            Folded::Bool(true) => simplified(args[1]),
            Folded::Bool(false) => simplified(args[2]),
            cond => {
                let (a, b) = (simplified(args[1]).term(), simplified(args[2]).term());
                Folded::Term(format!("(ite {} {a} {b})", cond.term()))
            }
        };
    }
    let folded: Vec<Folded> = args.iter().map(|a| simplified(a)).collect();
    let ints: Option<Vec<i128>> = folded
        .iter()
        .map(|f| match f {
            Folded::Int(n) => Some(*n),
            _ => None,
        })
        .collect();
    let bools: Option<Vec<bool>> = folded
        .iter()
        .map(|f| match f {
            Folded::Bool(b) => Some(*b),
            _ => None,
        })
        .collect();
    let decided = match (op, ints.as_deref(), bools.as_deref()) {
        ("+", Some(n), _) if !n.is_empty() => n
            .iter()
            .try_fold(0i128, |a, b| a.checked_add(*b))
            .map(Folded::Int),
        ("-", Some([a]), _) => a.checked_neg().map(Folded::Int),
        ("-", Some([a, rest @ ..]), _) if !rest.is_empty() => rest
            .iter()
            .try_fold(*a, |acc, b| acc.checked_sub(*b))
            .map(Folded::Int),
        ("*", Some(n), _) if !n.is_empty() => n
            .iter()
            .try_fold(1i128, |a, b| a.checked_mul(*b))
            .map(Folded::Int),
        ("=", Some([a, b]), _) => Some(Folded::Bool(a == b)),
        ("=", _, Some([a, b])) => Some(Folded::Bool(a == b)),
        ("distinct", Some([a, b]), _) => Some(Folded::Bool(a != b)),
        ("<", Some([a, b]), _) => Some(Folded::Bool(a < b)),
        ("<=", Some([a, b]), _) => Some(Folded::Bool(a <= b)),
        (">", Some([a, b]), _) => Some(Folded::Bool(a > b)),
        (">=", Some([a, b]), _) => Some(Folded::Bool(a >= b)),
        ("not", _, Some([a])) => Some(Folded::Bool(!a)),
        ("=>", _, Some([a, b])) => Some(Folded::Bool(!a || *b)),
        _ => None,
    };
    if let Some(decided) = decided {
        return decided;
    }
    // `and` / `or`: decided by one operand, or by all of them.
    let all_bool = |f: &Folded, v: bool| matches!(f, Folded::Bool(b) if *b == v);
    match op {
        "and" if folded.iter().any(|f| all_bool(f, false)) => return Folded::Bool(false),
        "and" if folded.iter().all(|f| all_bool(f, true)) => return Folded::Bool(true),
        "or" if folded.iter().any(|f| all_bool(f, true)) => return Folded::Bool(true),
        "or" if folded.iter().all(|f| all_bool(f, false)) => return Folded::Bool(false),
        _ => {}
    }
    let args: Vec<String> = folded.into_iter().map(Folded::term).collect();
    Folded::Term(format!("({op} {})", args.join(" ")))
}

/// Whether every part of `sym` is a name or a literal, so that `defined`
/// leaves it as it is.
fn settled(sym: &Sym) -> bool {
    let leaf = |t: &String| !t.starts_with('(') || literal(t).is_some();
    match sym {
        Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => leaf(t),
        Sym::Record(_, parts) | Sym::Aggregate(parts) => parts.iter().all(settled),
        Sym::Option { some, value } => leaf(some) && settled(value),
        Sym::List(items) => items.iter().all(settled),
        Sym::Items(count, of) => leaf(count) && of.is_none(),
        Sym::Choice { tag, cases } => leaf(tag) && cases.iter().all(settled),
        Sym::Entity { fields, tags, .. } => fields.iter().all(settled) && tags.iter().all(leaf),
    }
}

/// A list whose items are known by their positions (SPEC.md §7.43.5,
/// §7.45.9): one of its own, whose items are functions of the position,
/// or one made from others by a change.
#[derive(Debug, Clone)]
enum ListDef {
    /// A list of its own, by its name: its items are functions of the
    /// positions of the items it is inside (none for a parameter's own
    /// list), then of their own.
    Named(String, Vec<String>),
    /// A list whose items are known one by one (`Sym::List`), read by
    /// position: past its end, its last item.
    Known(Rc<Vec<Sym>>),
    /// `of` (none: its items are not known) with `item` after its `count`
    /// items.
    Append {
        of: Option<usize>,
        count: String,
        item: Sym,
    },
    /// `of` with `item` at `position`.
    Set {
        of: usize,
        position: String,
        item: Sym,
    },
    /// `of` without its item at `position`, which is one of its `count`.
    RemoveAt {
        of: usize,
        position: String,
        count: String,
    },
    /// Every item of `of` made into `item`, read with the item as
    /// parameter 0 before `params`, and `lets`.
    Map {
        of: usize,
        item: Box<Expr>,
        params: Vec<Sym>,
        lets: Vec<Option<Sym>>,
    },
    /// `then` where `cond` holds, `otherwise` where it does not.
    Choose {
        cond: String,
        then: usize,
        otherwise: usize,
    },
    /// `of`, as a round of a loop read round by round left it (SPEC.md
    /// §7.42.6.1): an item read at a position is given a name of its own
    /// the first time, so that the next round reads the name and not the
    /// whole list again.
    Rounded(usize),
    /// `of` (`None`: no items, or items not known) and after its `count`
    /// items, in order, `item` for each round of a loop that appended it
    /// (SPEC.md §7.46.7): the one at place `j` (from 0) is `item` with
    /// `round` the round `rank(j)`. `since`: the lists made before the loop.
    Picked {
        of: Option<usize>,
        count: String,
        round: String,
        item: Sym,
        rank: String,
        since: usize,
    },
}

/// A list a loop read exactly appended to (SPEC.md §7.46.7, §7.46.9):
/// what another loop over the same rounds is compared with.
#[derive(Debug, Clone)]
struct PickedList {
    from: String,
    to: String,
    count: String,
    round: String,
    cond: String,
    item: Sym,
    element: Ty,
    rank: String,
    place: String,
    added: String,
    before: String,
    prefix: String,
    /// Whether `before` is stated.
    ordered: bool,
    /// Whether `prefix` is declared.
    with_prefix: bool,
    /// The list before a round, by its number.
    since: usize,
    /// The loop's body, by where it is: the same loop read again.
    body: usize,
}

/// Where a reading "for every position" began: what was declared and
/// assumed then.
struct Mark {
    consts: usize,
    sums: usize,
    points: usize,
    shown: usize,
    extra: usize,
    found: usize,
    definitions: usize,
    named: usize,
    approximate: bool,
}

struct Env<'p> {
    params: Vec<Sym>,
    /// The let slots that have a value so far.
    lets: Vec<Option<Sym>>,
    /// The function whose statements are read, if any.
    function: Option<&'p Function>,
}

/// The parts of a `for each`.
struct Loop<'a> {
    slot: usize,
    from: &'a Expr,
    to: &'a Expr,
    invariants: &'a [LoopInvariant],
    body: &'a [FnStmt],
}

/// What a block returns, and when: `cond` is `true` for a block that
/// returns on every path.
struct Ret {
    cond: String,
    value: Sym,
}

fn and(a: &str, b: &str) -> String {
    match (a, b) {
        ("true", other) | (other, "true") => other.to_string(),
        _ => format!("(and {a} {b})"),
    }
}

/// The let slots a block assigns, the loops in it included.
fn assigned(block: &[FnStmt], out: &mut Vec<usize>) {
    for statement in block {
        match statement {
            FnStmt::Let { slot, .. } => out.push(*slot),
            FnStmt::If {
                then, otherwise, ..
            } => {
                assigned(then, out);
                assigned(otherwise, out);
            }
            FnStmt::For { slot, body, .. } => {
                out.push(*slot);
                assigned(body, out);
            }
            FnStmt::Ask { slot, .. }
            | FnStmt::Create { slot, .. }
            | FnStmt::Make { slot, .. }
            | FnStmt::Act { slot, .. }
            | FnStmt::Identify { slot, .. }
            | FnStmt::Store { slot, .. } => out.push(*slot),
            FnStmt::Match { arms, .. } => arms.iter().for_each(|arm| assigned(arm, out)),
            FnStmt::Repeat { body } => assigned(body, out),
            FnStmt::Command { slot, .. } => out.extend(*slot),
            FnStmt::Return(_)
            | FnStmt::Write(_)
            | FnStmt::Check { .. }
            | FnStmt::Stop
            | FnStmt::Defer(_) => {}
        }
    }
}

/// A branch of an `if` or of a `when`.
enum Branch<'a> {
    Block(&'a [FnStmt]),
    Arms(Arms<'a>),
}

/// The blocks of a `when` from the case `from` on (SPEC.md §7.29.7):
/// read as a chain of tests of the index, the last case untested.
struct Arms<'a> {
    tag: String,
    arms: &'a [Vec<FnStmt>],
    from: usize,
}

fn quoted(name: &str) -> String {
    format!("|{name}|")
}

impl<'p> Unit<'p> {
    fn new(program: &'p Program, refine_sites: &'p [(usize, usize)]) -> Unit<'p> {
        Unit {
            program,
            validating: Vec::new(),
            consts: Vec::new(),
            shown: Vec::new(),
            kept_tags: Vec::new(),
            state_tags: Vec::new(),
            text_names: Vec::new(),
            texts: BTreeMap::new(),
            approximate: false,
            unknown_entities: false,
            loose: false,
            fresh: 0,
            obligations: Vec::new(),
            refutations: Vec::new(),
            guards: Vec::new(),
            extra: Vec::new(),
            stack: Vec::new(),
            self_calls: Vec::new(),
            refine_sites,
            uses_length: false,
            uses_trim: false,
            uses_to_int: false,
            folded_texts: false,
            lists: Vec::new(),
            funs: Vec::new(),
            kept_funs: Vec::new(),
            inner_lists: HashMap::new(),
            kept_called: false,
            lists_compared: false,
            kept_tag_terms: HashSet::new(),
            kept_lists: Vec::new(),
            calls: Vec::new(),
            bound_lists: Vec::new(),
            position: Vec::new(),
            bound: 0,
            found: Vec::new(),
            definitions: Vec::new(),
            sums: sums::Sums::default(),
            unrolled: 0,
            rounded: HashMap::new(),
            named_ints: HashMap::new(),
            rounds: Vec::new(),
            round_facts: Vec::new(),
            picked_lists: Vec::new(),
            families: Vec::new(),
            family_loops: Vec::new(),
            links: Vec::new(),
            merges: Vec::new(),
            merged: Vec::new(),
            named: None,
        }
    }

    /// `term`, or where the terms are named and it is long, its name: a
    /// function of the positions that formulas around it bind. A term with
    /// a name that is not a plain constant, a part of an item or such a
    /// position is left as it is: its other readers look for it.
    fn named_term(&mut self, term: String, sort: &'static str) -> String {
        let Some(named) = &self.named else {
            return term;
        };
        if term.len() < LONG_TERM {
            return term;
        }
        if let Some(known) = named.terms.get(&term) {
            return known.clone();
        }
        let mut positions = Vec::new();
        for name in names_in(&term) {
            if name.starts_with("|each ") {
                if !term.contains(&format!("(({name} Int))")) {
                    positions.push(name.to_string());
                }
            } else if !name.starts_with("|term ")
                && !self.consts.iter().any(|(c, _)| c == name)
                && !self.funs.iter().any(|(f, _, _)| f == name)
            {
                return term;
            }
        }
        self.fresh += 1;
        let name = format!("|term {}|", self.fresh);
        let call = match positions.is_empty() {
            true => name.clone(),
            false => format!("({name} {})", positions.join(" ")),
        };
        let named = self.named.as_mut().expect("the terms are named");
        named.terms.insert(term.clone(), call.clone());
        named.definitions.push((name, positions, sort, term));
        call
    }

    fn mark(&mut self) -> Mark {
        self.bound += 1;
        self.bound_lists.push(self.lists.len());
        Mark {
            consts: self.consts.len(),
            sums: self.sums.facts.len(),
            points: self.sums.points.len(),
            shown: self.shown.len(),
            extra: self.extra.len(),
            found: self.found.len(),
            definitions: self.definitions.len(),
            named: self.named.as_ref().map_or(0, |n| n.definitions.len()),
            approximate: self.approximate,
        }
    }

    /// Ends a reading "for every position". Whether it holds for every
    /// position: it does not when it needed a value about which nothing
    /// is known, or assumed something, since that would be one value, or
    /// one fact, for all positions. Then it is taken back.
    fn kept(&mut self, mark: &Mark) -> bool {
        self.bound -= 1;
        self.bound_lists.pop();
        let kept = self.consts.len() == mark.consts
            && self.extra.len() == mark.extra
            && self.approximate == mark.approximate;
        if !kept {
            self.consts.truncate(mark.consts);
            self.shown.truncate(mark.shown);
            self.extra.truncate(mark.extra);
            self.found.truncate(mark.found);
            self.definitions.truncate(mark.definitions);
            // A term named since may read a constant taken back.
            if let Some(named) = &mut self.named {
                for (_, _, _, term) in named.definitions.split_off(mark.named) {
                    named.terms.remove(&term);
                }
            }
            self.sums.facts.truncate(mark.sums);
            self.sums.points.truncate(mark.points);
            self.approximate = mark.approximate;
        }
        kept
    }

    /// A name for a position that a formula binds.
    fn each_name(&mut self) -> String {
        self.fresh += 1;
        format!("|each {}|", self.fresh)
    }

    /// The item of the list `list` at `position` (SPEC.md §7.43.5): each
    /// of its parts is a function of the position.
    fn item_at(&mut self, list: usize, element: &Ty, position: &str) -> Sym {
        // At a known position of a list whose items are known, the item
        // itself; outside 0 to the count less one, the last one, as below. Read
        // without copying the list: a loop over a constant reads every
        // item.
        if let (ListDef::Known(items), Some(k)) = (&self.lists[list], literal(position)) {
            let n = items.len();
            let k = usize::try_from(k).ok().filter(|k| *k < n);
            return items[k.unwrap_or(n - 1)].clone();
        }
        match self.lists[list].clone() {
            ListDef::Named(name, outer) => {
                // Its items are functions of the positions of the items
                // it is inside, then of its own (SPEC.md §7.43.5).
                let name = format!("{name}[]");
                let mut positions = outer;
                positions.push(position.to_string());
                let outer = std::mem::replace(&mut self.position, positions);
                let item = self.any(element, &name, false);
                self.position = outer;
                item
            }
            ListDef::Known(items) => {
                let mut out = items.last().expect("a known list with items").clone();
                for (k, item) in items.iter().enumerate().rev().skip(1) {
                    out = self.choose(&format!("(= {position} {k})"), item.clone(), out);
                }
                out
            }
            ListDef::Append { of, count, item } => {
                let earlier = match of {
                    Some(of) => self.item_at(of, element, position),
                    None => {
                        self.approximate = true;
                        self.answer(element)
                    }
                };
                self.choose(&format!("(= {position} {count})"), item, earlier)
            }
            ListDef::Set {
                of,
                position: at,
                item,
            } => {
                let earlier = self.item_at(of, element, position);
                self.choose(&format!("(= {position} {at})"), item, earlier)
            }
            ListDef::RemoveAt {
                of,
                position: at,
                count,
            } => {
                let before = self.item_at(of, element, position);
                let after = self.item_at(of, element, &format!("(+ {position} 1)"));
                self.choose(
                    &format!("(or (< {position} {at}) (< {at} 0) (>= {at} {count}))"),
                    before,
                    after,
                )
            }
            ListDef::Map {
                of,
                item,
                mut params,
                lets,
            } => {
                let old = self.item_at(of, element, position);
                params.insert(0, old);
                let env = Env {
                    params,
                    lets,
                    function: None,
                };
                self.eval(&env, &item, None)
            }
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => match simplified(&cond) {
                // What literals decide reads one side only, and so does
                // one list on either side (an empty list's items are
                // never read).
                Folded::Bool(true) => self.item_at(then, element, position),
                Folded::Bool(false) => self.item_at(otherwise, element, position),
                _ if then == otherwise => self.item_at(then, element, position),
                _ => {
                    let a = self.item_at(then, element, position);
                    let b = self.item_at(otherwise, element, position);
                    self.choose(&cond, a, b)
                }
            },
            ListDef::Picked {
                of,
                count,
                round,
                item,
                rank,
                since,
            } => {
                let j = match count.as_str() {
                    "0" => position.to_string(),
                    _ => format!("(- {position} {count})"),
                };
                let picked = self.renamed(item, &round, &format!("({rank} {j})"), since);
                if count == "0" {
                    return picked;
                }
                let earlier = match of {
                    Some(of) => self.item_at(of, element, position),
                    None => {
                        self.approximate = true;
                        self.answer(element)
                    }
                };
                self.choose(&format!("(< {position} {count})"), earlier, picked)
            }
            ListDef::Rounded(of) => {
                // Named only where a constant is one value (as in
                // `defined`); otherwise read through.
                if self.bound > 0 || !self.position.is_empty() {
                    return self.item_at(of, element, position);
                }
                let key = (list, position.to_string());
                // Whether reading it needed a value about which nothing is
                // known goes with the item, so a later read says so too.
                if let Some((item, approximate)) = self.rounded.get(&key) {
                    self.approximate |= *approximate;
                    return item.clone();
                }
                let before = std::mem::replace(&mut self.approximate, false);
                let item = self.item_at(of, element, position);
                let item = self.defined(item);
                let approximate = self.approximate;
                self.approximate |= before;
                self.rounded.insert(key, (item.clone(), approximate));
                item
            }
        }
    }

    /// The list of `lists` that reads `list` by position: its own, or one
    /// made for items known one by one; `None` for an empty list or one
    /// whose items are not known.
    fn by_position(&mut self, list: &Sym) -> Option<usize> {
        match list {
            Sym::Items(_, of) => *of,
            Sym::List(items) if !items.is_empty() => {
                self.lists.push(ListDef::Known(items.clone()));
                Some(self.lists.len() - 1)
            }
            _ => None,
        }
    }

    /// A list made from others: its count and what it is.
    fn derived(&mut self, count: String, def: ListDef) -> Sym {
        self.lists.push(def);
        Sym::Items(count, Some(self.lists.len() - 1))
    }

    /// How many items a list has, as an `Int` term.
    fn count(list: &Sym) -> String {
        match list {
            Sym::List(items) => items.len().to_string(),
            Sym::Items(count, _) => count.clone(),
            other => unreachable!("the count of {other:?}"),
        }
    }

    fn constant(&mut self, name: &str, sort: &'static str, show: Option<&str>) -> String {
        // A part of an item of a list: a function of the position.
        if !self.position.is_empty() {
            let function = quoted(name);
            let term = format!("({function} {})", self.position.join(" "));
            if !self.funs.iter().any(|(f, _, _)| *f == function) {
                self.funs.push((function, self.position.len(), sort));
            }
            return term;
        }
        let term = quoted(name);
        self.consts.push((term.clone(), sort));
        if let Some(show) = show {
            self.shown.push((term.clone(), show.to_string()));
        }
        term
    }

    fn unknown(&mut self, sort: &'static str) -> String {
        self.fresh += 1;
        self.approximate = true;
        let name = format!("unknown {}", self.fresh);
        self.constant(&name, sort, None)
    }

    fn text(&mut self, text: &str) -> String {
        let next = self.texts.len();
        self.texts
            .entry(text.to_string())
            .or_insert(next)
            .to_string()
    }

    /// The index of the state the dimension `dim` is in, named `name`; a
    /// counterexample names the state (`order.status = Placed`).
    fn state_tag(&mut self, dim: &entia_check::core::Dimension, name: &str, show: bool) -> String {
        let tag = self.constant(name, "Int", show.then_some(name));
        if show {
            let names = dim.states.iter().map(|s| s.name.clone()).collect();
            self.state_tags.push((tag.clone(), names));
        }
        tag
    }

    /// A value of type `ty` about which nothing is known but its type.
    /// `show`: it is a parameter (or part of one) with this name.
    fn any(&mut self, ty: &Ty, name: &str, show: bool) -> Sym {
        let shown = show.then_some(name);
        match ty {
            Ty::Bool => Sym::Bool(self.constant(name, "Bool", shown)),
            Ty::Int => Sym::Int(self.constant(name, "Int", shown)),
            Ty::Decimal => Sym::Dec(self.constant(name, "Real", shown)),
            Ty::EntityRef(entity) => {
                let index = self.entity_index(entity);
                let decl = &self.program.entities[index];
                let (fields, dims) = (decl.fields.clone(), decl.dims.clone());
                let part = |part: &str| match name {
                    "" => part.to_string(),
                    _ => format!("{name}.{part}"),
                };
                Sym::Entity {
                    entity: index,
                    fields: fields
                        .iter()
                        .map(|f| self.any(&f.ty, &part(&f.name), show))
                        .collect(),
                    tags: dims
                        .iter()
                        .map(|d| self.state_tag(d, &part(&d.name), show))
                        .collect(),
                }
            }
            Ty::String | Ty::Date | Ty::Instant => {
                let term = self.constant(name, "Int", shown);
                self.text_names.push(term.clone());
                Sym::Text(term)
            }
            Ty::Option(inner) => {
                let set = format!("{name} is set");
                Sym::Option {
                    some: self.constant(&set, "Bool", show.then_some(set.as_str())),
                    value: Box::new(self.any(inner, name, show)),
                }
            }
            Ty::List(_) => {
                // Its count is a number of its own, at least 0, shown as
                // `count(name)` (SPEC.md §7.40.4).
                let text = format!("count({name})");
                let count = self.constant(&text, "Int", show.then_some(text.as_str()));
                // A list inside an item of a list: its count and items
                // are functions of the positions of that item, and `valid`
                // says its count is at least 0. The same list at the same
                // positions is the same one, so read again it is too.
                if !self.position.is_empty() {
                    let key = (name.to_string(), self.position.clone());
                    if let Some(&list) = self.inner_lists.get(&key) {
                        return Sym::Items(count, Some(list));
                    }
                    self.lists
                        .push(ListDef::Named(key.0.clone(), key.1.clone()));
                    self.inner_lists.insert(key, self.lists.len() - 1);
                    return Sym::Items(count, Some(self.lists.len() - 1));
                }
                self.extra.push(format!("(>= {count} 0)"));
                self.lists
                    .push(ListDef::Named(name.to_string(), Vec::new()));
                Sym::Items(count, Some(self.lists.len() - 1))
            }
            Ty::Function { .. } => {
                unreachable!("the run form has no function types (SPEC.md §7.39.5)")
            }
            Ty::Aggregate(aggregate) | Ty::Unidentified(aggregate) => {
                let decl = self
                    .program
                    .aggregates
                    .iter()
                    .find(|a| &a.name == aggregate)
                    .expect("a declared aggregate");
                let (fields, dims) = (decl.fields.clone(), decl.dims.clone());
                // In an action the aggregate before the step has no name:
                // its fields are read by theirs (SPEC.md §7.12.11).
                let part = |part: &str| match name {
                    "" => part.to_string(),
                    _ => format!("{name}.{part}"),
                };
                // Its fields, then the index of the state each dimension
                // is in (SPEC.md §7.7).
                let mut parts: Vec<Sym> = fields
                    .iter()
                    .map(|f| self.any(&f.ty, &part(&f.name), show))
                    .collect();
                parts.extend(
                    dims.iter()
                        .map(|d| Sym::Int(self.state_tag(d, &part(&d.name), show))),
                );
                Sym::Aggregate(parts)
            }
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => self.any(base, name, show),
            Ty::Choice(choice) => {
                let cases = self.choice(choice).cases.clone();
                let tag = format!("{name} case");
                let kept = choice.starts_with("function(");
                let shown = match kept {
                    true => name.to_string(),
                    false => tag.clone(),
                };
                let tag = self.constant(&tag, "Int", show.then_some(shown.as_str()));
                if kept {
                    self.kept_tag_terms.insert(tag.clone());
                }
                if kept && show {
                    let names = cases
                        .iter()
                        .map(|case| match case {
                            Ty::ValueRef(name) => name.clone(),
                            other => format!("{other:?}"),
                        })
                        .collect();
                    self.kept_tags.push((tag.clone(), names));
                }
                Sym::Choice {
                    tag,
                    cases: cases
                        .iter()
                        .enumerate()
                        .map(|(k, case)| self.any(case, &format!("{name} as case {k}"), show))
                        .collect(),
                }
            }
            Ty::ValueRef(value) => {
                let index = self.value_index(value);
                let fields = self.program.values[index].fields.clone();
                Sym::Record(
                    index,
                    fields
                        .iter()
                        .map(|f| {
                            // In an action the aggregate before the step
                            // has no name: its fields are read by theirs
                            // (SPEC.md §7.12.11).
                            let field = match name {
                                "" => f.name.clone(),
                                _ => format!("{name}.{}", f.name),
                            };
                            self.any(&f.ty, &field, show)
                        })
                        .collect(),
                )
            }
        }
    }

    fn choice(&self, name: &str) -> &'p entia_check::core::ChoiceDecl {
        let program = self.program;
        program
            .choices
            .iter()
            .find(|c| c.name == name)
            .expect("a declared choice")
    }

    fn entity_index(&self, name: &str) -> usize {
        self.program
            .entities
            .iter()
            .position(|e| e.name == name)
            .expect("a declared entity")
    }

    fn value_index(&self, name: &str) -> usize {
        self.program
            .values
            .iter()
            .position(|v| v.name == name)
            .expect("a declared value")
    }

    /// The invariants of every value in `sym`, of type `ty` with its
    /// refinements, as one list of facts: those of the values, and the
    /// rules of the refinements (SPEC.md §7.23.5).
    fn valid(&mut self, ty: &Ty, sym: &Sym, out: &mut Vec<String>) {
        match (ty, sym) {
            (Ty::Identity { base, .. }, _) => self.valid(base, sym, out),
            (Ty::Refined { name, base }, _) => {
                self.valid(base, sym, out);
                let index = self.refinement_index(name);
                for (_, term) in self.rules(index, sym) {
                    out.push(term);
                }
            }
            (_, Sym::Record(value, fields)) => {
                // A value that holds values of its own type (in a list):
                // what is known of the inner ones is left out, which only
                // knows less (SPEC.md §7.43.5).
                if self.validating.contains(value) {
                    return;
                }
                self.validating.push(*value);
                let types = self.program.value_fields[*value].clone();
                for (ty, field) in types.iter().zip(fields) {
                    self.valid(ty, field, out);
                }
                for term in self.invariants(*value, fields) {
                    out.push(term.1);
                }
                self.validating.pop();
            }
            // Every field of an aggregate keeps its type's rules (SPEC.md
            // §7.12.11).
            (Ty::Aggregate(aggregate) | Ty::Unidentified(aggregate), Sym::Aggregate(fields)) => {
                let index = self
                    .program
                    .aggregates
                    .iter()
                    .position(|a| &a.name == aggregate)
                    .expect("a declared aggregate");
                let types = self.program.aggregate_fields[index].clone();
                for (ty, field) in types.iter().zip(fields) {
                    self.valid(ty, field, out);
                }
                // Each dimension is in one of its states.
                let program = self.program;
                let dims = &program.aggregates[index].dims;
                for (dim, tag) in dims.iter().zip(&fields[types.len().min(fields.len())..]) {
                    if let Sym::Int(tag) = tag {
                        out.push(format!("(and (<= 0 {tag}) (< {tag} {}))", dim.states.len()));
                    }
                }
                // A whole aggregate keeps its invariants on data (SPEC.md
                // §7.58.3): one a function is given, or a command holds.
                // Where only its fields are known (the aggregate before a
                // step), the step assumes them itself.
                if fields.len() == types.len() + dims.len() {
                    let (data, tags) = fields.split_at(types.len());
                    for rule in &program.aggregates[index].rules {
                        let tests = Env {
                            params: tags.to_vec(),
                            lets: Vec::new(),
                            function: None,
                        };
                        let mut params = data.to_vec();
                        for test in &rule.tests {
                            let test = entia_check::steps::test_expr(test, &Expr::Param)
                                .expect("a test of the aggregate's own states");
                            params.push(Sym::Bool(self.boolean(&tests, &test, None)));
                        }
                        let env = Env {
                            params,
                            lets: Vec::new(),
                            function: None,
                        };
                        let term = self.boolean(&env, &rule.expr, None);
                        out.push(term);
                    }
                }
            }
            // An entity keeps the rules of the types of its fields, each
            // dimension is in one of its states, and it keeps its
            // invariants (SPEC.md §7.45.8): what V2a proves of every entity.
            (
                Ty::EntityRef(_),
                Sym::Entity {
                    entity,
                    fields,
                    tags,
                },
            ) => {
                let program = self.program;
                let decl = &program.entities[*entity];
                let shape = program.entity_shapes.get(*entity);
                for (k, (field, sym)) in decl.fields.iter().zip(fields).enumerate() {
                    let ty = shape
                        .and_then(|s| s.fields.get(k).cloned().flatten())
                        .unwrap_or_else(|| field.ty.clone());
                    self.valid(&ty, sym, out);
                }
                for (dim, tag) in decl.dims.iter().zip(tags) {
                    out.push(format!("(and (<= 0 {tag}) (< {tag} {}))", dim.states.len()));
                }
                let rules = program
                    .entity_rules
                    .iter()
                    .find(|r| r.entity == *entity)
                    .filter(|_| !self.unknown_entities);
                if let Some(rules) = rules {
                    for rule in &rules.rules {
                        let tests = Env {
                            params: tags.iter().map(|t| Sym::Int(t.clone())).collect(),
                            lets: Vec::new(),
                            function: None,
                        };
                        let mut params = fields.clone();
                        for test in &rule.tests {
                            let test = entia_check::steps::test_expr(test, &Expr::Param)
                                .expect("a test of the entity's own states");
                            params.push(Sym::Bool(self.boolean(&tests, &test, None)));
                        }
                        let env = Env {
                            params,
                            lets: Vec::new(),
                            function: None,
                        };
                        let term = self.boolean(&env, &rule.expr, None);
                        out.push(term);
                    }
                }
            }
            (Ty::Option(inner_ty), Sym::Option { some, value }) => {
                let mut inner = Vec::new();
                self.valid(inner_ty, value, &mut inner);
                for fact in inner {
                    out.push(format!("(=> {some} {fact})"));
                }
            }
            // Its index is one of its cases', and that case is valid.
            (Ty::Choice(choice), Sym::Choice { tag, cases }) => {
                let types = self.choice(choice).cases.clone();
                // A function kept in a field may be one not yet written
                // (SPEC.md §7.50.6): its index is not bounded by those known.
                if !choice.starts_with("function(") {
                    out.push(format!("(and (<= 0 {tag}) (< {tag} {}))", types.len()));
                }
                for (k, (ty, case)) in types.iter().zip(cases).enumerate() {
                    let mut inner = Vec::new();
                    self.valid(ty, case, &mut inner);
                    for fact in inner {
                        out.push(format!("(=> (= {tag} {k}) {fact})"));
                    }
                }
            }
            // Every item of a list is valid (SPEC.md §7.43.5).
            (Ty::List(element), Sym::Items(count, Some(list))) => {
                // A list inside an item of a list: its count is at least 0
                // (a list of its own says so where it is made).
                if matches!(&self.lists[*list], ListDef::Named(_, outer) if !outer.is_empty()) {
                    out.push(format!("(>= {count} 0)"));
                }
                let position = self.each_name();
                let mark = self.mark();
                let item = self.item_at(*list, element, &position);
                let mut inner = Vec::new();
                self.valid(element, &item, &mut inner);
                if self.kept(&mark) && !inner.is_empty() {
                    out.push(format!(
                        "(forall (({position} Int)) (=> (and (<= 0 {position}) (<= {position} (- \
                         {count} 1))) (and true {})))",
                        inner.join(" ")
                    ));
                }
            }
            (Ty::List(_), Sym::Items(count, None)) => {
                out.push(format!("(>= {count} 0)"));
            }
            // Nothing else is known of the items of a list.
            _ => {}
        }
    }

    fn refinement_index(&self, name: &str) -> usize {
        self.program
            .refinements
            .iter()
            .position(|r| r.name == name)
            .expect("a declared refinement")
    }

    /// The rules of the refinement `refinement` of `of`, its own only (not
    /// those of its base): name and term.
    fn rules(&mut self, refinement: usize, of: &Sym) -> Vec<(String, String)> {
        let program = self.program;
        program
            .invariants
            .iter()
            .filter(|i| i.refinement && i.value == refinement)
            .map(|i| {
                let env = Env {
                    params: vec![of.clone()],
                    lets: Vec::new(),
                    function: None,
                };
                (i.name.clone(), self.boolean(&env, &i.expr, None))
            })
            .collect()
    }

    /// The invariants of the value `value` on these fields: name and term.
    fn invariants(&mut self, value: usize, fields: &[Sym]) -> Vec<(String, String)> {
        let program = self.program;
        program
            .invariants
            .iter()
            .filter(|i| !i.refinement && i.value == value)
            .map(|i| {
                let env = Env {
                    params: fields.to_vec(),
                    lets: Vec::new(),
                    function: None,
                };
                (i.name.clone(), self.boolean(&env, &i.expr, None))
            })
            .collect()
    }

    fn boolean(&mut self, env: &Env, e: &Expr, path: Option<&[String]>) -> String {
        match self.eval(env, e, path) {
            Sym::Bool(term) => term,
            other => unreachable!("a Bool expression gave {other:?}"),
        }
    }

    fn equal(&mut self, a: &Sym, b: &Sym) -> String {
        match (a, b) {
            (Sym::Bool(a), Sym::Bool(b))
            | (Sym::Int(a), Sym::Int(b))
            | (Sym::Dec(a), Sym::Dec(b))
            | (Sym::Text(a), Sym::Text(b)) => format!("(= {a} {b})"),
            (Sym::Record(_, a), Sym::Record(_, b)) => self.all_equal(a, b),
            (
                Sym::Entity {
                    fields: a, tags: x, ..
                },
                Sym::Entity {
                    fields: b, tags: y, ..
                },
            ) => {
                let mut parts = vec![self.all_equal(a, b)];
                parts.extend(x.iter().zip(y).map(|(x, y)| format!("(= {x} {y})")));
                format!("(and {})", parts.join(" "))
            }
            (Sym::Option { some: a, value: x }, Sym::Option { some: b, value: y }) => {
                let inner = self.equal(x, y);
                format!("(and (= {a} {b}) (=> {a} {inner}))")
            }
            (Sym::List(a), Sym::List(b)) if a.len() == b.len() => self.all_equal(a, b),
            (Sym::List(_), Sym::List(_)) => "false".to_string(),
            (Sym::Choice { tag: a, cases: x }, Sym::Choice { tag: b, cases: y }) => {
                if self.kept_tag_terms.contains(a) || self.kept_tag_terms.contains(b) {
                    self.lists_compared = true;
                }
                let parts: Vec<String> = x.iter().zip(y).map(|(x, y)| self.equal(x, y)).collect();
                // A tag of no case is a function kept in a field that the
                // program does not have yet (SPEC.md §7.50.6): such values
                // are equal when every part is, as an unknown kept
                // function's calls read them (`flatten`), so equal values
                // give the same results and a value equals itself
                // (§7.50.8). A choice of the program has no such tag.
                let mut same = match parts.len() {
                    0 => "true".to_string(),
                    _ => format!("(and true {})", parts.join(" ")),
                };
                for (k, part) in parts.iter().enumerate().rev() {
                    same = format!("(ite (= {a} {k}) {part} {same})");
                }
                format!("(and (= {a} {b}) {same})")
            }
            // The same list is equal to itself; other lists whose items
            // are not all known are equal or not by a function of what
            // tells them apart (`flatten`), so the same comparison read
            // twice (a test, then a promise about it) agrees with itself.
            (Sym::Items(a, Some(x)), Sym::Items(b, Some(y))) if x == y => format!("(= {a} {b})"),
            (Sym::List(_) | Sym::Items(..), Sym::List(_) | Sym::Items(..)) => {
                let (mut x, mut y) = (Vec::new(), Vec::new());
                if !self.flatten(a, &mut x) || !self.flatten(b, &mut y) {
                    return self.unknown("Bool");
                }
                // What it says of lists of some items is not their items:
                // a run it allows may not be one (no `E0310`).
                self.lists_compared = true;
                let counts = format!("(= {} {})", x[0].1, y[0].1);
                let empty = format!("(= {} 0)", x[0].1);
                // Two lists that are each told by one term: equal when the
                // terms are, as a kept function's calls read them.
                if let (Sym::Items(..), Sym::Items(..)) = (a, b) {
                    return format!("(and {counts} (= {} {}))", x[1].1, y[1].1);
                }
                x.extend(y);
                let sorts: Vec<&str> = x.iter().map(|(s, _)| *s).collect();
                let function = quoted(&format!("same lists of {}", sorts.join(" ")));
                if !self.kept_funs.iter().any(|(f, _, _)| *f == function) {
                    self.kept_funs.push((function.clone(), sorts, "Bool"));
                }
                let terms: Vec<&str> = x.iter().map(|(_, t)| t.as_str()).collect();
                format!(
                    "(and {counts} (or {empty} ({function} {})))",
                    terms.join(" ")
                )
            }
            (a, b) => unreachable!("compared {a:?} with {b:?}"),
        }
    }

    fn all_equal(&mut self, a: &[Sym], b: &[Sym]) -> String {
        let parts: Vec<String> = a.iter().zip(b).map(|(a, b)| self.equal(a, b)).collect();
        match parts.len() {
            0 => "true".to_string(),
            _ => format!("(and true {})", parts.join(" ")),
        }
    }

    fn function(&self, index: usize) -> &'p Function {
        &self.program.functions[index]
    }

    /// The value of an expression. `path`: obligations are collected, under
    /// these facts; `None`: the expression is only read (a callee's body,
    /// an invariant), its own obligations are proved where it is declared.
    fn eval(&mut self, env: &Env, e: &Expr, path: Option<&[String]>) -> Sym {
        match e {
            Expr::Bool(b) => Sym::Bool(b.to_string()),
            Expr::Int(n) if *n < 0 => Sym::Int(format!("(- {})", n.unsigned_abs())),
            Expr::Int(n) => Sym::Int(n.to_string()),
            Expr::Text(text) => Sym::Text(self.text(text)),
            Expr::Dec(digits) => {
                let (negative, digits) = match digits.strip_prefix('-') {
                    Some(rest) => (true, rest),
                    None => (false, digits.as_str()),
                };
                let term = match digits.contains('.') {
                    true => digits.to_string(),
                    false => format!("{digits}.0"),
                };
                Sym::Dec(match negative {
                    true => format!("(- {term})"),
                    false => term,
                })
            }
            Expr::None { of } => {
                self.fresh += 1;
                let name = format!("none {}", self.fresh);
                Sym::Option {
                    some: "false".to_string(),
                    value: Box::new(self.any(of, &name, false)),
                }
            }
            Expr::Some(inner) => Sym::Option {
                some: "true".to_string(),
                value: Box::new(self.eval(env, inner, path)),
            },
            Expr::List { items, .. } => Sym::List(Rc::new(
                items.iter().map(|i| self.eval(env, i, path)).collect(),
            )),
            Expr::ListCount(of) => {
                let list = self.eval(env, of, path);
                Sym::Int(Self::count(&list))
            }
            // The item at a position (SPEC.md §7.40.2): of items that are
            // known, the one the position says; otherwise a value about
            // which nothing is known but its type.
            Expr::ListAt {
                element,
                of,
                position,
            } => {
                let list = self.eval(env, of, path);
                let Sym::Int(position) = self.eval(env, position, path) else {
                    unreachable!("an Int position");
                };
                match list {
                    // At a known position, the item itself; outside 0 to
                    // the count less one, the last one, as below.
                    Sym::List(items) if !items.is_empty() && literal(&position).is_some() => {
                        let n = items.len();
                        let k = literal(&position)
                            .and_then(|k| usize::try_from(k).ok())
                            .filter(|k| *k < n);
                        items[k.unwrap_or(n - 1)].clone()
                    }
                    Sym::List(items) if !items.is_empty() => {
                        let mut items = items.iter().cloned().enumerate().rev();
                        let (_, mut item) = items.next().expect("an item");
                        for (k, earlier) in items {
                            item = self.choose(&format!("(= {position} {k})"), earlier, item);
                        }
                        item
                    }
                    // The parts of the item are functions of the position
                    // (SPEC.md §7.43.5).
                    Sym::Items(_, Some(list)) => self.item_at(list, element, &position),
                    _ => {
                        self.approximate = true;
                        self.answer(element)
                    }
                }
            }
            Expr::ListAppend { of, item, .. } => {
                let list = self.eval(env, of, path);
                let item = self.eval(env, item, path);
                match list {
                    Sym::List(mut items) => {
                        Rc::make_mut(&mut items).push(item);
                        Sym::List(items)
                    }
                    Sym::Items(count, of) => self.derived(
                        format!("(+ {count} 1)"),
                        ListDef::Append { of, count, item },
                    ),
                    other => unreachable!("appended to {other:?}"),
                }
            }
            Expr::AggregateField { of, field, .. } => match self.eval(env, of, path) {
                Sym::Aggregate(mut fields) => fields.swap_remove(*field),
                other => unreachable!("a field of {other:?}"),
            },
            Expr::EntityField { of, field, .. } => match self.eval(env, of, path) {
                Sym::Entity { mut fields, .. } => fields.swap_remove(*field),
                other => unreachable!("a field of {other:?}"),
            },
            Expr::EntityState { of, entity, dim } => match self.eval(env, of, path) {
                Sym::Entity { mut tags, .. } => Sym::Int(tags.swap_remove(*dim)),
                // An aggregate a command holds: its tags follow its fields.
                Sym::Aggregate(parts) => {
                    let fields = self
                        .program
                        .aggregates
                        .iter()
                        .find(|a| &a.name == entity)
                        .map_or(0, |a| a.fields.len());
                    match parts.get(fields + *dim) {
                        Some(tag @ Sym::Int(_)) => tag.clone(),
                        _ => {
                            let name = format!("{entity} state {dim}");
                            Sym::Int(self.constant(&name, "Int", None))
                        }
                    }
                }
                other => unreachable!("a state of {other:?}"),
            },
            Expr::EntityWith { of, fields, .. } => {
                let Sym::Entity {
                    entity,
                    fields: mut old,
                    tags,
                } = self.eval(env, of, path)
                else {
                    unreachable!("`with` on an entity");
                };
                for (index, new) in fields {
                    old[*index] = self.eval(env, new, path);
                }
                Sym::Entity {
                    entity,
                    fields: old,
                    tags,
                }
            }
            Expr::StateField { .. } | Expr::Entity { .. } => {
                unreachable!("bodies are not proved yet")
            }
            Expr::EntityMove {
                of,
                dim,
                target,
                fields: held,
                ..
            } => match self.eval(env, of, path) {
                Sym::Entity {
                    entity,
                    fields,
                    mut tags,
                } => {
                    // What a state holds is not read here yet, so a step
                    // must never give it: dropping it would hide it.
                    assert!(held.is_empty(), "a step's move fills no state fields");
                    tags[*dim] = target.to_string();
                    Sym::Entity {
                        entity,
                        fields,
                        tags,
                    }
                }
                other => unreachable!("a move of {other:?}"),
            },
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => {
                let cond = self.boolean(env, cond, path);
                let then = self.eval(env, then, path);
                let otherwise = self.eval(env, otherwise, path);
                self.choose(&cond, then, otherwise)
            }
            Expr::ListFind {
                of,
                element,
                field,
                key,
            } => {
                let list = self.eval(env, of, path);
                let key = self.eval(env, key, path);
                self.find(list, element, *field, &key)
            }
            Expr::ListUpdate { of, position, item } => {
                let list = self.eval(env, of, path);
                let Sym::Int(position) = self.eval(env, position, path) else {
                    unreachable!("an Int position");
                };
                // The item there, made into the new one.
                let changed = |unit: &mut Self, old: Sym| {
                    let mut params = vec![old];
                    params.extend(env.params.iter().cloned());
                    let inner = Env {
                        params,
                        lets: env.lets.clone(),
                        function: env.function,
                    };
                    unit.eval(&inner, item, path)
                };
                match list {
                    Sym::List(items) => {
                        let mut out = Vec::new();
                        for (k, old) in items.iter().cloned().enumerate() {
                            let new = changed(self, old.clone());
                            let at = format!("(= {position} {k})");
                            out.push(self.choose(&at, new, old));
                        }
                        Sym::List(Rc::new(out))
                    }
                    Sym::Items(count, Some(of)) => {
                        let element = match item.as_ref() {
                            Expr::EntityWith { entity, .. } | Expr::EntityMove { entity, .. } => {
                                Ty::EntityRef(entity.clone())
                            }
                            other => unreachable!("an update of an entity, not {other:?}"),
                        };
                        let old = self.item_at(of, &element, &position);
                        let new = changed(self, old);
                        self.derived(
                            count,
                            ListDef::Set {
                                of,
                                position,
                                item: new,
                            },
                        )
                    }
                    Sym::Items(count, None) => Sym::Items(count, None),
                    other => unreachable!("an update of {other:?}"),
                }
            }
            Expr::ListRemoveAt { of, position } => {
                let list = self.eval(env, of, path);
                let Sym::Int(position) = self.eval(env, position, path) else {
                    unreachable!("an Int position");
                };
                let count = Self::count(&list);
                let fewer = format!(
                    "(ite (and (<= 0 {position}) (< {position} {count})) (- {count} 1) {count})"
                );
                match list {
                    Sym::Items(_, Some(of)) => self.derived(
                        fewer,
                        ListDef::RemoveAt {
                            of,
                            position,
                            count,
                        },
                    ),
                    // Nothing to take from an empty list.
                    Sym::List(items) if items.is_empty() => Sym::List(items),
                    Sym::List(items) => {
                        let of = self
                            .by_position(&Sym::List(items))
                            .expect("a list with items");
                        self.derived(
                            fewer,
                            ListDef::RemoveAt {
                                of,
                                position,
                                count,
                            },
                        )
                    }
                    _ => Sym::Items(fewer, None),
                }
            }
            Expr::ListMap { of, item } => {
                let list = self.eval(env, of, path);
                match list {
                    Sym::List(items) => Sym::List(Rc::new(
                        items
                            .iter()
                            .cloned()
                            .map(|old| {
                                let mut params = vec![old];
                                params.extend(env.params.iter().cloned());
                                let inner = Env {
                                    params,
                                    lets: env.lets.clone(),
                                    function: env.function,
                                };
                                self.eval(&inner, item, path)
                            })
                            .collect(),
                    )),
                    Sym::Items(count, Some(of)) => self.derived(
                        count,
                        ListDef::Map {
                            of,
                            item: item.clone(),
                            params: env.params.clone(),
                            lets: env.lets.clone(),
                        },
                    ),
                    Sym::Items(count, None) => Sym::Items(count, None),
                    other => unreachable!("map over {other:?}"),
                }
            }
            // For every item at once (SPEC.md §7.45.3): where reading the
            // item needs a value about which nothing is known, or assumes
            // something, the whole is not known.
            Expr::ListAll { element, of, item } => {
                let list = self.eval(env, of, path);
                let read = |unit: &mut Self, old: Sym| {
                    let mut params = vec![old];
                    params.extend(env.params.iter().cloned());
                    let inner = Env {
                        params,
                        lets: env.lets.clone(),
                        function: env.function,
                    };
                    match unit.eval(&inner, item, path) {
                        Sym::Bool(term) => term,
                        other => unreachable!("whether an item holds is {other:?}"),
                    }
                };
                match list {
                    Sym::List(items) => {
                        let terms: Vec<String> =
                            items.iter().cloned().map(|old| read(self, old)).collect();
                        Sym::Bool(format!("(and true {})", terms.join(" ")))
                    }
                    Sym::Items(count, Some(list)) => {
                        let position = self.each_name();
                        let mark = self.mark();
                        let old = self.item_at(list, element, &position);
                        let term = read(self, old);
                        match self.kept(&mark) {
                            true => Sym::Bool(format!(
                                "(forall (({position} Int)) (=> (and (<= 0 {position}) (<= \
                                 {position} (- {count} 1))) {term}))"
                            )),
                            false => Sym::Bool(self.unknown("Bool")),
                        }
                    }
                    Sym::Items(..) => Sym::Bool(self.unknown("Bool")),
                    other => unreachable!("every item of {other:?}"),
                }
            }
            Expr::Record { value, fields } => Sym::Record(
                *value,
                fields.iter().map(|f| self.eval(env, f, path)).collect(),
            ),
            Expr::With { base, fields, .. } => {
                let Sym::Record(value, mut old) = self.eval(env, base, path) else {
                    unreachable!("`with` on a value");
                };
                for (index, new) in fields {
                    old[*index] = self.eval(env, new, path);
                }
                Sym::Record(value, old)
            }
            Expr::Shape { of, shape, fields } => {
                let Sym::Record(_, own) = self.eval(env, of, path) else {
                    unreachable!("a shape of a value");
                };
                Sym::Record(*shape, fields.iter().map(|f| own[*f].clone()).collect())
            }
            Expr::Field { of, field, .. } => match self.eval(env, of, path) {
                Sym::Record(_, fields) => fields[*field].clone(),
                other => unreachable!("a field of {other:?}"),
            },
            Expr::Param(p) => env.params[*p].clone(),
            Expr::Let(k) => env.lets[*k].clone().expect("a let is read after it is set"),
            Expr::Call { function, args } => {
                let args: Vec<Sym> = args.iter().map(|a| self.eval(env, a, path)).collect();
                self.call(*function, args)
            }
            Expr::At { site, of } => self.at(env, *site, of, path),
            Expr::Neg { of, .. } => match self.eval(env, of, path) {
                Sym::Int(a) => Sym::Int(format!("(- {a})")),
                Sym::Dec(a) => Sym::Dec(format!("(- {a})")),
                other => unreachable!("negated {other:?}"),
            },
            Expr::Arith {
                op, left, right, ..
            } => {
                let op = match op {
                    ArithOp::Add => "+",
                    ArithOp::Sub => "-",
                    ArithOp::Mul => "*",
                };
                match (self.eval(env, left, path), self.eval(env, right, path)) {
                    (Sym::Int(a), Sym::Int(b)) => Sym::Int(format!("({op} {a} {b})")),
                    (Sym::Dec(a), Sym::Dec(b)) => Sym::Dec(format!("({op} {a} {b})")),
                    other => unreachable!("arithmetic on {other:?}"),
                }
            }
            Expr::Order {
                op, left, right, ..
            } => {
                let op = match op {
                    OrderOp::Lt => "<",
                    OrderOp::Le => "<=",
                    OrderOp::Gt => ">",
                    OrderOp::Ge => ">=",
                };
                match (self.eval(env, left, path), self.eval(env, right, path)) {
                    (Sym::Int(a), Sym::Int(b)) | (Sym::Dec(a), Sym::Dec(b)) => {
                        Sym::Bool(format!("({op} {a} {b})"))
                    }
                    other => unreachable!("order on {other:?}"),
                }
            }
            Expr::Equal { left, right, .. } => {
                let (a, b) = (self.eval(env, left, path), self.eval(env, right, path));
                Sym::Bool(self.equal(&a, &b))
            }
            Expr::Not(inner) => Sym::Bool(format!("(not {})", self.boolean(env, inner, path))),
            // A text is an integer that stands for it, and `length` a
            // function of that integer: at least 0, and known for every
            // text written in the program (SPEC.md §7.23.7).
            Expr::Length(of) => match self.eval(env, of, path) {
                Sym::Text(text) => {
                    self.uses_length = true;
                    Sym::Int(format!("(|length| {text})"))
                }
                other => unreachable!("the length of {other:?}"),
            },
            // `trim` is a function of the integer that stands for a text:
            // exact for a text written in the program, and for every
            // other text what holds of all of them (SPEC.md §7.23.8).
            Expr::Trim(of) => {
                if let Expr::Text(text) = of.as_ref() {
                    self.folded_texts = true;
                    return Sym::Text(self.text(&entia_check::run::trim(text)));
                }
                match self.eval(env, of, path) {
                    Sym::Text(text) => {
                        self.uses_length = true;
                        self.uses_trim = true;
                        Sym::Text(format!("(|trim| {text})"))
                    }
                    other => unreachable!("the trim of {other:?}"),
                }
            }
            // A text with names inside is a text about which nothing is
            // known (SPEC.md §7.30.4); its parts are read for what they
            // must prove.
            Expr::Join(parts) => {
                for part in parts {
                    self.eval(env, part, path);
                }
                let term = self.unknown("Int");
                self.text_names.push(term.clone());
                Sym::Text(term)
            }
            // The right side is only reached when the left side does not
            // decide (SPEC.md §12.8): that is a fact there.
            Expr::And(left, right) => self.short(env, left, right, path, "and", false),
            Expr::Or(left, right) => self.short(env, left, right, path, "or", true),
            Expr::Implies(left, right) => self.short(env, left, right, path, "=>", false),
            // SMT-LIB's `mod` is the remainder of SPEC.md §7.26.7 when the
            // divisor is above zero, which every call proves.
            Expr::Remainder(a, b) => match (self.eval(env, a, path), self.eval(env, b, path)) {
                (Sym::Int(a), Sym::Int(b)) => Sym::Int(format!("(mod {a} {b})")),
                other => unreachable!("the remainder of {other:?}"),
            },
            // `isInt` and `toInt` are functions of the integer that stands
            // for a text, so the same text gives the same results: exact
            // for a text written in the program, and otherwise not known
            // further, so a model is not a counterexample (SPEC.md
            // §7.27.2).
            Expr::IsInt(of) => {
                if let Expr::Text(text) = of.as_ref() {
                    self.folded_texts = true;
                    return Sym::Bool(entia_check::run::to_int(text).is_some().to_string());
                }
                match self.eval(env, of, path) {
                    Sym::Text(text) => {
                        self.uses_to_int = true;
                        self.approximate = true;
                        Sym::Bool(format!("(|isInt| {text})"))
                    }
                    other => unreachable!("isInt of {other:?}"),
                }
            }
            Expr::ToInt(of) => {
                if let Expr::Text(text) = of.as_ref()
                    && let Some(number) = entia_check::run::to_int(text)
                {
                    self.folded_texts = true;
                    return self.eval(env, &Expr::Int(number), None);
                }
                match self.eval(env, of, path) {
                    Sym::Text(text) => {
                        self.uses_to_int = true;
                        self.approximate = true;
                        Sym::Int(format!("(|toInt| {text})"))
                    }
                    other => unreachable!("toInt of {other:?}"),
                }
            }
            // An option is whether it holds something, and what (SPEC.md
            // §7.27.3, §7.27.4). Where it is read as what it holds, a test
            // told that it holds something: that is a fact there.
            Expr::IsNone(of) => match self.eval(env, of, path) {
                Sym::Option { some, .. } => Sym::Bool(format!("(not {some})")),
                other => unreachable!("is none on {other:?}"),
            },
            Expr::Held(of) => match self.eval(env, of, path) {
                Sym::Option { value, .. } => *value,
                other => unreachable!("what {other:?} holds"),
            },
            // The fallback is worked out where the option holds nothing
            // (SPEC.md §7.27.8).
            Expr::Else {
                of,
                otherwise,
                keep,
            } => {
                let option = self.eval(env, of, path);
                let Sym::Option { some, value } = option.clone() else {
                    unreachable!("else on {option:?}")
                };
                let none = format!("(not {some})");
                let inner: Option<Vec<String>> = path.map(|facts| {
                    let mut facts = facts.to_vec();
                    facts.push(none.clone());
                    facts
                });
                self.guards.push(none);
                let fallback = self.eval(env, otherwise, inner.as_deref());
                self.guards.pop();
                let held = if *keep { option } else { *value };
                self.choose(&some, held, fallback)
            }
            // The other cases hold values that mean nothing (SPEC.md
            // §7.29.7).
            Expr::Case { choice, case, of } => {
                let value = self.eval(env, of, path);
                let types = self.program.choices[*choice].cases.clone();
                let cases = types
                    .iter()
                    .enumerate()
                    .map(|(k, ty)| match k == *case {
                        true => value.clone(),
                        false => {
                            self.fresh += 1;
                            let name = format!("unused {}", self.fresh);
                            self.any(ty, &name, false)
                        }
                    })
                    .collect();
                Sym::Choice {
                    tag: case.to_string(),
                    cases,
                }
            }
            Expr::CaseOf { of, case } => match self.eval(env, of, path) {
                Sym::Choice { cases, .. } => cases[*case].clone(),
                other => unreachable!("a case of {other:?}"),
            },
        }
    }

    /// An answer read from outside (SPEC.md §7.27.1): a value of its type,
    /// a text, about which nothing else is known.
    /// What a command answers in a round of a loop read exactly (SPEC.md
    /// §7.46.9): a value for each round, a function of the rounds going
    /// on; it is valid, and keeps the command's promises, in every round
    /// that reaches the call.
    fn round_answer(&mut self, callee: &'p Function, ty: &Ty, args: Vec<Sym>) -> Sym {
        self.fresh += 1;
        let name = format!("answer {}", self.fresh);
        let rounds = self.rounds.clone();
        let outer = std::mem::replace(&mut self.position, rounds.clone());
        let value = self.any(ty, &name, false);
        self.position = outer;
        let extra = self.extra.len();
        let bound = std::mem::replace(&mut self.bound, 0);
        let mut facts = Vec::new();
        self.valid(ty, &value, &mut facts);
        let guards = match self.guards.len() {
            0 => "true".to_string(),
            _ => format!("(and true {})", self.guards.join(" ")),
        };
        for fact in facts {
            self.extra.push(format!("(=> {guards} {fact})"));
        }
        self.promised(callee, args, &value);
        self.bound = bound;
        let binders: Vec<String> = rounds.iter().map(|r| format!("({r} Int)")).collect();
        let binders = binders.join(" ");
        let stated: Vec<String> = self.extra.drain(extra..).collect();
        for fact in stated {
            self.round_facts
                .push(format!("(forall ({binders}) {fact})"));
        }
        value
    }

    /// The fields of what constructor `made` makes from `args` (SPEC.md
    /// §7.25.1): a field set from a parameter is the argument; one set
    /// from a value the constructor works out is known by its type.
    fn made_fields(&mut self, made: &Create, fields: &[Ty], args: &[Sym]) -> Vec<Sym> {
        made.fields
            .iter()
            .zip(fields)
            .map(|(val, ty)| match val {
                Val::Param(k) if *k < args.len() => args[*k].clone(),
                Val::Some(k) if *k < args.len() => Sym::Option {
                    some: "true".to_string(),
                    value: Box::new(args[*k].clone()),
                },
                _ => self.answer(ty),
            })
            .collect()
    }

    /// A call whose rule is false on every run that reaches it fails on
    /// every such run (SPEC.md §7.16.4). The parts on data of the rules
    /// are worked out from what the call is given (`given`: the receiver
    /// of an action, then the arguments); what else they read (the tests
    /// of states, the fields of states) is any value of its type, so a
    /// rule found false is false whatever the states are.
    #[allow(clippy::too_many_arguments)]
    fn refute_guards(
        &mut self,
        site: usize,
        facts: &[String],
        called: &str,
        guards: &[NamedRule],
        rules: &[Expr],
        data: Option<&Function>,
        given: &[Sym],
    ) {
        if guards.is_empty() {
            return;
        }
        let mut params = given.to_vec();
        if let Some(data) = data {
            for (k, param) in data.params.iter().enumerate().skip(given.len()) {
                self.fresh += 1;
                let name = format!("call {} {k}", self.fresh);
                params.push(self.any(&param.ty, &name, false));
            }
        }
        let inner = Env {
            params,
            lets: Vec::new(),
            function: None,
        };
        let terms: Vec<String> = rules
            .iter()
            .map(|rule| self.boolean(&inner, rule, None))
            .collect();
        for guard in guards {
            let held = self.guard_term(&guard.cond, &terms);
            let of = guard.action.clone().unwrap_or_else(|| called.to_string());
            self.refutations.push(Refutation {
                site,
                path: facts.to_vec(),
                failing: format!("(not {held})"),
                code: Code::RuleBroken,
                message: format!(
                    "the rule `{}` of `{of}` is false on every run that reaches this call: \
                     `{called}` always fails here",
                    guard.name
                ),
                rule: Some(Rule {
                    kind: "requires",
                    name: guard.name.clone(),
                    of: declared_name(&of).to_string(),
                }),
            });
        }
    }

    /// A rule as a term: its parts on data from `rules`, every test of
    /// states any `Bool`.
    fn guard_term(&mut self, cond: &TagExpr, rules: &[String]) -> String {
        match cond {
            TagExpr::Value(k) if *k < rules.len() => rules[*k].clone(),
            TagExpr::Lit(b) => b.to_string(),
            TagExpr::Not(e) => format!("(not {})", self.guard_term(e, rules)),
            TagExpr::And(a, b) => format!(
                "(and {} {})",
                self.guard_term(a, rules),
                self.guard_term(b, rules)
            ),
            TagExpr::Or(a, b) => format!(
                "(or {} {})",
                self.guard_term(a, rules),
                self.guard_term(b, rules)
            ),
            _ => {
                self.fresh += 1;
                let name = format!("state test {}", self.fresh);
                self.constant(&name, "Bool", None)
            }
        }
    }

    /// Two entities of one type in what `called` makes, at any depth, with
    /// one identity on every run that reaches the call: the call always
    /// fails with `DuplicateKey` (SPEC.md §7.16.4, §7.54.4).
    fn refute_repeats(&mut self, site: usize, facts: &[String], called: &str, made: &Sym) {
        let program = self.program;
        let mut found: Vec<(usize, Sym)> = Vec::new();
        let owned: Vec<Sym> = match made {
            Sym::Aggregate(fields) => {
                let index = program
                    .aggregates
                    .iter()
                    .position(|a| called.starts_with(&format!("{}.", a.name)))
                    .expect("the aggregate");
                program.aggregates[index]
                    .lists
                    .iter()
                    .filter_map(|&f| fields.get(f).cloned())
                    .collect()
            }
            Sym::Entity { entity, fields, .. } => owned_lists(program, *entity, fields),
            _ => Vec::new(),
        };
        for list in &owned {
            entities_in(program, list, &mut found);
        }
        // Per entity type, every two of its entities.
        let mut types: Vec<usize> = found.iter().map(|(e, _)| *e).collect();
        types.sort_unstable();
        types.dedup();
        for entity in types {
            let ids: Vec<Sym> = found
                .iter()
                .filter(|(e, _)| *e == entity)
                .map(|(_, id)| id.clone())
                .collect();
            let mut same = Vec::new();
            for (i, x) in ids.iter().enumerate() {
                for y in &ids[..i] {
                    same.push(self.equal(y, x));
                }
            }
            let failing = match same.len() {
                0 => continue,
                1 => same.remove(0),
                _ => format!("(or {})", same.join(" ")),
            };
            let name = &program.entities[entity].name;
            self.refutations.push(Refutation {
                site,
                path: facts.to_vec(),
                failing,
                code: Code::DuplicateKey,
                message: format!(
                    "two `{name}` entities in what `{called}` makes have the same identity on \
                     every run that reaches this call: `{called}` always fails here"
                ),
                rule: None,
            });
        }
    }

    fn answer(&mut self, ty: &Ty) -> Sym {
        self.fresh += 1;
        let name = format!("answer {}", self.fresh);
        let value = self.any(ty, &name, false);
        let mut facts = Vec::new();
        self.valid(ty, &value, &mut facts);
        let reached = match self.guards.len() {
            0 => "true".to_string(),
            _ => format!("(and true {})", self.guards.join(" ")),
        };
        for fact in facts {
            self.extra.push(format!("(=> {reached} {fact})"));
        }
        value
    }

    fn short(
        &mut self,
        env: &Env,
        left: &Expr,
        right: &Expr,
        path: Option<&[String]>,
        op: &str,
        negated: bool,
    ) -> Sym {
        let a = self.boolean(env, left, path);
        let inner: Option<Vec<String>> = path.map(|facts| {
            let mut facts = facts.to_vec();
            facts.push(match negated {
                true => format!("(not {a})"),
                false => a.clone(),
            });
            facts
        });
        self.guards.push(match negated {
            true => format!("(not {a})"),
            false => a.clone(),
        });
        let b = self.boolean(env, right, inner.as_deref());
        self.guards.pop();
        Sym::Bool(format!("({op} {a} {b})"))
    }

    /// A valid value of type `ty` about which nothing else is known: the
    /// result of a call that is not read through, or a `var` that a loop
    /// assigns. It is valid where the place being read is reached.
    fn opaque(&mut self, ty: &Ty, what: &str) -> Sym {
        self.fresh += 1;
        self.approximate = true;
        let name = format!("{what} {}", self.fresh);
        let value = self.any(ty, &name, false);
        let mut facts = Vec::new();
        self.valid(ty, &value, &mut facts);
        let reached = match self.guards.len() {
            0 => "true".to_string(),
            _ => format!("(and true {})", self.guards.join(" ")),
        };
        for fact in facts {
            self.extra.push(format!("(=> {reached} {fact})"));
        }
        value
    }

    /// The result of the call of a kept function that is not known: each
    /// part of it a function of the arguments, where they are made of
    /// parts that are terms; otherwise a value about which nothing is
    /// known. It is valid where the call is reached.
    fn kept_call(&mut self, callee: &'p Function, args: &[Sym]) -> Sym {
        let result = callee
            .refined
            .result
            .as_ref()
            .unwrap_or(&callee.result)
            .clone();
        let mut parts = Vec::new();
        let flat = args.iter().all(|a| self.flatten(a, &mut parts));
        let applied = match flat {
            true => {
                // One function for each list of sorts the arguments have:
                // known lists of other lengths have other sorts.
                let sorts: Vec<&str> = parts.iter().map(|(s, _)| *s).collect();
                let name = format!("kept {} of {}", callee.name, sorts.join(" "));
                self.applied(&result, &name, &parts)
            }
            false => None,
        };
        let Some(value) = applied else {
            return self.opaque(&result, "result");
        };
        self.kept_called = true;
        // Inside a reading "for every position" its rules are not
        // assumed: they would be one fact for every position.
        if self.bound == 0 {
            let mut facts = Vec::new();
            self.valid(&result, &value, &mut facts);
            let reached = match self.guards.len() {
                0 => "true".to_string(),
                _ => format!("(and true {})", self.guards.join(" ")),
            };
            for fact in facts {
                self.extra.push(format!("(=> {reached} {fact})"));
            }
        }
        value
    }

    /// The parts of a value given to an unknown kept function, as terms
    /// with their sorts, in order; false where a part cannot be told by
    /// terms (a list inside an item of a list or made in a reading "for
    /// every position", an aggregate, an entity). A known list gives its
    /// count and its items, a list of the unit its count and a term of its
    /// own (SPEC.md §7.50.6).
    fn flatten(&mut self, value: &Sym, out: &mut Vec<(&'static str, String)>) -> bool {
        match value {
            Sym::Bool(t) => out.push(("Bool", t.clone())),
            Sym::Int(t) | Sym::Text(t) => out.push(("Int", t.clone())),
            Sym::Dec(t) => out.push(("Real", t.clone())),
            Sym::Record(_, parts) => return parts.iter().all(|p| self.flatten(p, out)),
            Sym::Option { some, value } => {
                out.push(("Bool", some.clone()));
                return self.flatten(value, out);
            }
            Sym::Choice { tag, cases } => {
                out.push(("Int", tag.clone()));
                // Only the case the tag names counts (all of them for a
                // tag of no case), as `=` reads them (`equal`), so equal
                // values give the same terms (SPEC.md §7.50.8).
                let n = cases.len();
                for (k, case) in cases.iter().enumerate() {
                    let mut parts = Vec::new();
                    if !self.flatten(case, &mut parts) {
                        return false;
                    }
                    let counts = format!("(or (= {tag} {k}) (< {tag} 0) (>= {tag} {n}))");
                    for (sort, term) in parts {
                        let none = match sort {
                            "Bool" => "false",
                            "Real" => "0.0",
                            _ => "0",
                        };
                        out.push((sort, format!("(ite {counts} {term} {none})")));
                    }
                }
            }
            Sym::List(items) => {
                out.push(("Int", items.len().to_string()));
                return items.iter().all(|i| self.flatten(i, out));
            }
            Sym::Items(count, Some(list)) => {
                if self.bound_lists.first().is_some_and(|first| list >= first) {
                    // A list inside an item of a list is the one at those
                    // positions, also in a reading "for every position":
                    // a function of them tells it apart.
                    let ListDef::Named(name, outer) = &self.lists[*list] else {
                        return false;
                    };
                    if outer.is_empty() {
                        return false;
                    }
                    let function = quoted(&format!("the list {name}"));
                    if !self.funs.iter().any(|(f, _, _)| *f == function) {
                        self.funs.push((function.clone(), outer.len(), "Int"));
                    }
                    let term = format!("({function} {})", outer.join(" "));
                    out.push(("Int", count.clone()));
                    out.push(("Int", format!("(ite (= {count} 0) 0 {term})")));
                    return true;
                }
                let term = match self.kept_lists.iter().find(|(l, _)| l == list) {
                    Some((_, term)) => term.clone(),
                    None => {
                        let term = quoted(&format!("kept list {list}"));
                        self.kept_lists.push((*list, term.clone()));
                        term
                    }
                };
                // Lists of no items are one list: one term.
                out.push(("Int", count.clone()));
                out.push(("Int", format!("(ite (= {count} 0) 0 {term})")));
            }
            Sym::Items(_, None) | Sym::Aggregate(_) | Sym::Entity { .. } => return false,
        }
        true
    }

    /// A value of type `ty` whose parts are the functions named after
    /// `name` applied to `args`; none for a type with a part that is not
    /// a term (a list, a choice).
    fn applied(&mut self, ty: &Ty, name: &str, args: &[(&'static str, String)]) -> Option<Sym> {
        let leaf = |this: &mut Self, sort: &'static str, part: &str| {
            let function = quoted(part);
            if !this.kept_funs.iter().any(|(f, _, _)| *f == function) {
                let sorts = args.iter().map(|(s, _)| *s).collect();
                this.kept_funs.push((function.clone(), sorts, sort));
            }
            let terms: Vec<&str> = args.iter().map(|(_, t)| t.as_str()).collect();
            format!("({function} {})", terms.join(" "))
        };
        Some(match ty {
            Ty::Bool => Sym::Bool(leaf(self, "Bool", name)),
            Ty::Int => Sym::Int(leaf(self, "Int", name)),
            Ty::Decimal => Sym::Dec(leaf(self, "Real", name)),
            Ty::String | Ty::Date | Ty::Instant => Sym::Text(leaf(self, "Int", name)),
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => {
                return self.applied(base, name, args);
            }
            Ty::Option(inner) => {
                // Each part its own function: `?` is in no field's name.
                let some = leaf(self, "Bool", &format!("{name} is set"));
                Sym::Option {
                    some,
                    value: Box::new(self.applied(inner, &format!("{name}?"), args)?),
                }
            }
            Ty::ValueRef(value) => {
                let index = self.value_index(value);
                let fields = self.program.values[index].fields.clone();
                let mut parts = Vec::new();
                for f in &fields {
                    parts.push(self.applied(&f.ty, &format!("{name}.{}", f.name), args)?);
                }
                Sym::Record(index, parts)
            }
            _ => return None,
        })
    }

    /// The result of a call: the callee's body on the arguments. A call
    /// to a function that is being read already (a function that calls
    /// itself, SPEC.md §7.17.4) is not read through: its result is a
    /// valid value of the result type about which nothing else is known.
    fn call(&mut self, function: usize, args: Vec<Sym>) -> Sym {
        let callee = self.function(function);
        // The call of a function kept in a field that is not known
        // (SPEC.md §7.50.6): the same function on the same arguments gives
        // the same result, and nothing else is known of it.
        if callee.name.starts_with("function(")
            && let Some(Sym::Choice { tag, .. }) = args.last()
            && tag.parse::<usize>().is_err()
        {
            return self.kept_call(callee, &args);
        }
        if self.stack.contains(&function) {
            let result = callee.refined.result.as_ref().unwrap_or(&callee.result);
            let result = self.opaque(result, "result");
            self.promised(callee, args, &result);
            return result;
        }
        // Outside a reading "for every position" a call is kept with its
        // arguments: an earlier call of the same function on the same
        // arguments gave the same result.
        // Only arguments the proofs tell apart are kept: a list whose items
        // are not known by position (inside an item of a list) may be
        // another list with the same count.
        let remembered = (self.bound == 0
            && self.position.is_empty()
            && self.calls.len() < REMEMBERED
            && args.iter().all(Self::numbered))
        .then(|| args.clone());
        // The same function on the same arguments gives the same result
        // (SPEC.md §7.43.5): where an earlier reading's facts hold
        // unconditionally, its result is this one's, and the body is not
        // read again. Reading it again would only name a second copy of
        // what the first knows (each loop's rounds, the lists it builds),
        // said to be the first by `same_call`: as true, but every proof
        // about the two must then go through that link.
        if let Some(args) = &remembered
            && let Some(earlier) = self
                .calls
                .iter()
                .find(|c| c.shared && c.function == function && Self::all_identical(&c.args, args))
        {
            let result = earlier.result.clone();
            self.approximate |= earlier.approximate;
            self.loose |= earlier.loose;
            return result;
        }
        // Whether reading the body needs a value about which nothing is
        // known: only then can two readings tell less than that the
        // results are one.
        let approximate = std::mem::replace(&mut self.approximate, false);
        let loose = std::mem::replace(&mut self.loose, false);
        let mut env = Env {
            params: args,
            lets: vec![None; callee.let_types.len()],
            function: Some(callee),
        };
        self.stack.push(function);
        let result = self.block(&mut env, &callee.body, None);
        self.stack.pop();
        let result = result.expect("a function returns").value;
        self.promised(callee, env.params, &result);
        let (body_approximate, body_loose) = (self.approximate, self.loose);
        let unknown = body_approximate || body_loose;
        self.approximate |= approximate;
        self.loose |= loose;
        if let Some(args) = remembered.filter(|_| unknown) {
            self.same_call(function, args, &result, (body_approximate, body_loose));
        }
        result
    }

    fn all_identical(a: &[Sym], b: &[Sym]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| Self::identical(a, b))
    }

    /// Whether every list in `sym` is one whose items are known by
    /// position, or known one by one.
    fn numbered(sym: &Sym) -> bool {
        match sym {
            Sym::Items(_, None) => false,
            Sym::Items(_, Some(_)) | Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) => {
                true
            }
            Sym::Record(_, parts) | Sym::Aggregate(parts) => parts.iter().all(Self::numbered),
            Sym::Entity { fields, .. } => fields.iter().all(Self::numbered),
            Sym::Option { value, .. } => Self::numbered(value),
            Sym::Choice { cases, .. } => cases.iter().all(Self::numbered),
            Sym::List(items) => items.iter().all(Self::numbered),
        }
    }

    /// Whether `a` and `b` are the same value as the proofs read it: a
    /// known list shared by both is the same without reading its items.
    fn identical(a: &Sym, b: &Sym) -> bool {
        let all = |x: &[Sym], y: &[Sym]| {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| Self::identical(x, y))
        };
        match (a, b) {
            (Sym::List(x), Sym::List(y)) => Rc::ptr_eq(x, y) || all(x, y),
            (Sym::Record(v, x), Sym::Record(w, y)) => v == w && all(x, y),
            (Sym::Aggregate(x), Sym::Aggregate(y)) => all(x, y),
            (Sym::Option { some: s, value: x }, Sym::Option { some: t, value: y }) => {
                s == t && Self::identical(x, y)
            }
            (Sym::Choice { tag: s, cases: x }, Sym::Choice { tag: t, cases: y }) => {
                s == t && all(x, y)
            }
            (
                Sym::Entity {
                    entity: e,
                    fields: x,
                    tags: s,
                },
                Sym::Entity {
                    entity: f,
                    fields: y,
                    tags: t,
                },
            ) => e == f && s == t && all(x, y),
            _ => a == b,
        }
    }

    /// Functions are total and have no effects (SPEC.md §7.43.5): the
    /// result of a call is the same as that of every earlier call of
    /// `function` on the same arguments. Reading the body again keeps
    /// what that reading knows; where it knows less than all (a list a
    /// loop builds), this says the two results are one.
    fn same_call(&mut self, function: usize, args: Vec<Sym>, result: &Sym, read: (bool, bool)) {
        let ty = {
            let callee = self.function(function);
            callee
                .refined
                .result
                .as_ref()
                .unwrap_or(&callee.result)
                .clone()
        };
        let earlier: Vec<Sym> = self
            .calls
            .iter()
            .filter(|c| c.function == function && Self::all_identical(&c.args, &args))
            .map(|c| c.result.clone())
            .collect();
        for before in earlier {
            let fact = self.same(&ty, &before, result);
            self.links.push(fact.clone());
            self.extra.push(fact);
        }
        if !self
            .calls
            .iter()
            .any(|c| c.function == function && Self::all_identical(&c.args, &args))
        {
            let shared = self.guards.is_empty() && self.rounds.is_empty();
            self.calls.push(Call {
                function,
                args,
                result: result.clone(),
                shared,
                approximate: read.0,
                loose: read.1,
            });
        }
    }

    /// What is known when `a` and `b`, two values of type `ty`, are
    /// equal, part by part: two lists have as many items, and where their
    /// items are known by position, the same item at every position.
    /// Where a part cannot be read without a value about which nothing is
    /// known (the items of a list inside an item), less is said of it, so
    /// what is said always follows from the two being equal.
    fn same(&mut self, ty: &Ty, a: &Sym, b: &Sym) -> String {
        let all = |this: &mut Self, parts: Vec<(Ty, Sym, Sym)>| -> String {
            let mut terms = vec!["true".to_string()];
            for (ty, a, b) in &parts {
                terms.push(this.same(ty, a, b));
            }
            format!("(and {})", terms.join(" "))
        };
        match (ty, a, b) {
            (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _, _) => self.same(base, a, b),
            (_, Sym::Bool(x), Sym::Bool(y))
            | (_, Sym::Int(x), Sym::Int(y))
            | (_, Sym::Dec(x), Sym::Dec(y))
            | (_, Sym::Text(x), Sym::Text(y)) => format!("(= {x} {y})"),
            (Ty::ValueRef(_), Sym::Record(value, x), Sym::Record(_, y)) => {
                let fields = self.program.values[*value].fields.clone();
                let parts = fields
                    .iter()
                    .zip(x.iter().zip(y))
                    .map(|(f, (x, y))| (f.ty.clone(), x.clone(), y.clone()))
                    .collect();
                all(self, parts)
            }
            (
                Ty::Option(inner),
                Sym::Option { some: s, value: x },
                Sym::Option { some: t, value: y },
            ) => {
                let inner = self.same(inner, x, y);
                format!("(and (= {s} {t}) (=> {s} {inner}))")
            }
            (
                Ty::Choice(choice),
                Sym::Choice { tag: s, cases: x },
                Sym::Choice { tag: t, cases: y },
            ) => {
                let cases = self.choice(choice).cases.clone();
                let mut terms = vec![format!("(= {s} {t})")];
                for (k, (case, (x, y))) in cases.iter().zip(x.iter().zip(y)).enumerate() {
                    let part = self.same(case, x, y);
                    terms.push(format!("(=> (= {s} {k}) {part})"));
                }
                format!("(and {})", terms.join(" "))
            }
            (
                Ty::EntityRef(_),
                Sym::Entity {
                    entity,
                    fields: x,
                    tags: s,
                },
                Sym::Entity {
                    fields: y, tags: t, ..
                },
            ) => {
                let decl = &self.program.entities[*entity];
                let parts = decl
                    .fields
                    .iter()
                    .zip(x.iter().zip(y))
                    .map(|(f, (x, y))| (f.ty.clone(), x.clone(), y.clone()))
                    .collect();
                let mut terms = vec![all(self, parts)];
                terms.extend(s.iter().zip(t).map(|(s, t)| format!("(= {s} {t})")));
                format!("(and {})", terms.join(" "))
            }
            (Ty::List(element), Sym::List(_) | Sym::Items(..), Sym::List(_) | Sym::Items(..)) => {
                let (m, n) = (Self::count(a), Self::count(b));
                let counts = format!("(= {m} {n})");
                let (Some(x), Some(y)) = (self.by_position(a), self.by_position(b)) else {
                    return counts;
                };
                // The items, read for every position at once; where that
                // needs a value about which nothing is known, the counts.
                let position = self.each_name();
                let mark = self.mark();
                let p = self.item_at(x, element, &position);
                let q = self.item_at(y, element, &position);
                let items = self.same(element, &p, &q);
                if !self.kept(&mark) {
                    return counts;
                }
                format!(
                    "(and {counts} (forall (({position} Int)) (=> (and (<= 0 {position}) \
                     (<= {position} (- {m} 1))) {items})))"
                )
            }
            _ => "true".to_string(),
        }
    }

    /// What `callee` promises of its result (SPEC.md §7.43.4) holds of
    /// `result`, its result on `args`, where the call is reached. Its
    /// `ensures` was proved where it is declared.
    fn promised(&mut self, callee: &'p Function, args: Vec<Sym>, result: &Sym) {
        // Inside a reading "for every position" nothing is assumed.
        if callee.refined.ensures.is_empty() || self.bound > 0 {
            return;
        }
        // A promise is kept for arguments that keep `requires`: only
        // then was it proved.
        let mut reached = vec!["true".to_string()];
        reached.extend(self.guards.iter().cloned());
        let mut env = Env {
            params: args,
            lets: Vec::new(),
            function: None,
        };
        for rule in &callee.requires {
            let term = self.boolean(&env, &rule.expr, None);
            reached.push(term);
        }
        let reached = format!("(and {})", reached.join(" "));
        env.params.push(result.clone());
        for rule in &callee.refined.ensures {
            let term = self.boolean(&env, &rule.expr, None);
            self.extra.push(format!("(=> {reached} {term})"));
        }
    }

    /// Replaces the name `from` by the term `to` in every part of a value.
    /// A list made since `since` (in a round whose number is `from`) is
    /// made again with `to` in every part of it: its items may read the
    /// name too (a list inside the item at that position, a changed list).
    fn renamed(&mut self, sym: Sym, from: &str, to: &str, since: usize) -> Sym {
        let r = |term: String| term.replace(from, to);
        let all = |this: &mut Self, syms: Vec<Sym>| -> Vec<Sym> {
            syms.into_iter()
                .map(|s| this.renamed(s, from, to, since))
                .collect()
        };
        match sym {
            Sym::Bool(t) => Sym::Bool(r(t)),
            Sym::Int(t) => Sym::Int(r(t)),
            Sym::Dec(t) => Sym::Dec(r(t)),
            Sym::Text(t) => Sym::Text(r(t)),
            Sym::Record(value, fields) => Sym::Record(value, all(self, fields)),
            Sym::Option { some, value } => Sym::Option {
                some: r(some),
                value: Box::new(self.renamed(*value, from, to, since)),
            },
            Sym::List(items) => Sym::List(Rc::new(all(self, Rc::unwrap_or_clone(items)))),
            Sym::Items(count, Some(list)) if list >= since => {
                let list = self.renamed_list(list, from, to, since);
                Sym::Items(r(count), Some(list))
            }
            Sym::Items(count, list) => Sym::Items(r(count), list),
            Sym::Choice { tag, cases } => Sym::Choice {
                tag: r(tag),
                cases: all(self, cases),
            },
            Sym::Aggregate(fields) => Sym::Aggregate(all(self, fields)),
            Sym::Entity {
                entity,
                fields,
                tags,
            } => Sym::Entity {
                entity,
                fields: all(self, fields),
                tags: tags.into_iter().map(r).collect(),
            },
        }
    }

    /// The list `list`, made since `since`, made again with the name
    /// `from` replaced by the term `to` in every part of it (`renamed`).
    fn renamed_list(&mut self, list: usize, from: &str, to: &str, since: usize) -> usize {
        let r = |term: &str| term.replace(from, to);
        let of = |this: &mut Self, of: usize| match of >= since {
            true => this.renamed_list(of, from, to, since),
            false => of,
        };
        let def = match self.lists[list].clone() {
            ListDef::Named(name, outer) => {
                // The same list at the same positions is the same one.
                let key = (name, outer.iter().map(|p| r(p)).collect::<Vec<_>>());
                if let Some(&known) = self.inner_lists.get(&key) {
                    return known;
                }
                self.lists
                    .push(ListDef::Named(key.0.clone(), key.1.clone()));
                if !key.1.is_empty() {
                    self.inner_lists.insert(key, self.lists.len() - 1);
                }
                return self.lists.len() - 1;
            }
            ListDef::Known(items) => {
                let items = Rc::unwrap_or_clone(items)
                    .into_iter()
                    .map(|i| self.renamed(i, from, to, since))
                    .collect();
                ListDef::Known(Rc::new(items))
            }
            ListDef::Append { of: o, count, item } => ListDef::Append {
                of: o.map(|o| of(self, o)),
                count: r(&count),
                item: self.renamed(item, from, to, since),
            },
            ListDef::Set {
                of: o,
                position,
                item,
            } => ListDef::Set {
                of: of(self, o),
                position: r(&position),
                item: self.renamed(item, from, to, since),
            },
            ListDef::RemoveAt {
                of: o,
                position,
                count,
            } => ListDef::RemoveAt {
                of: of(self, o),
                position: r(&position),
                count: r(&count),
            },
            ListDef::Map {
                of: o,
                item,
                params,
                lets,
            } => ListDef::Map {
                of: of(self, o),
                item,
                params: params
                    .into_iter()
                    .map(|p| self.renamed(p, from, to, since))
                    .collect(),
                lets: lets
                    .into_iter()
                    .map(|l| l.map(|l| self.renamed(l, from, to, since)))
                    .collect(),
            },
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => ListDef::Choose {
                cond: r(&cond),
                then: of(self, then),
                otherwise: of(self, otherwise),
            },
            ListDef::Rounded(o) => ListDef::Rounded(of(self, o)),
            ListDef::Picked {
                of: o,
                count,
                round,
                item,
                rank,
                since: before,
            } => ListDef::Picked {
                of: o.map(|o| of(self, o)),
                count: r(&count),
                round,
                item: self.renamed(item, from, to, since),
                rank,
                since: before,
            },
        };
        self.lists.push(def);
        self.lists.len() - 1
    }

    /// Whether a value reads the name `name`: in a term, or through a list
    /// made since `since`.
    fn reads(sym: &Sym, name: &str, since: usize) -> bool {
        let all = |syms: &[Sym]| syms.iter().any(|s| Self::reads(s, name, since));
        match sym {
            Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => t.contains(name),
            Sym::Record(_, fields) | Sym::Aggregate(fields) => all(fields),
            Sym::Option { some, value } => some.contains(name) || Self::reads(value, name, since),
            Sym::List(items) => all(items),
            Sym::Items(count, list) => {
                count.contains(name) || list.is_some_and(|list| list >= since)
            }
            Sym::Choice { tag, cases } => tag.contains(name) || all(cases),
            Sym::Entity { fields, tags, .. } => {
                all(fields) || tags.iter().any(|t| t.contains(name))
            }
        }
    }

    /// Reads a loop that assigns nothing declared before it exactly
    /// (SPEC.md §7.43.5): a round then depends on its number alone, so the
    /// loop returns exactly when some round does, and what the first such
    /// round returns. `None`: the body needs a value about which nothing
    /// is known, or it never returns.
    fn exact(
        &mut self,
        env: &mut Env<'p>,
        slot: usize,
        from: &str,
        to: &str,
        body: &[FnStmt],
    ) -> Option<Ret> {
        let round = self.each_name();
        let range = format!("(and (<= {from} {round}) (<= {round} {to}))");
        let before = env.lets.clone();
        let guards = self.guards.len();
        let since = self.lists.len();
        let mark = self.mark();
        env.lets[slot] = Some(Sym::Int(round.clone()));
        self.guards.push(range.clone());
        let returned = self.block(env, body, None);
        self.guards.truncate(guards);
        env.lets = before;
        if !self.kept(&mark) {
            return None;
        }
        let Ret { cond, value } = returned?;
        let found = format!("(exists (({round} Int)) (and {range} {cond}))");
        if !Self::reads(&value, &round, since) {
            return Some(Ret { cond: found, value });
        }
        // What is returned depends on the round: it is that of the first
        // round that returns, a number that exists where one does.
        self.fresh += 1;
        let name = format!("found {}", self.fresh);
        let first = self.constant(&name, "Int", None);
        let earlier = self.each_name();
        self.extra.push(format!(
            "(=> {found} (and (<= {from} {first}) (<= {first} {to}) {} (forall (({earlier} Int)) \
             (=> (and (<= {from} {earlier}) (< {earlier} {first})) (not {})))))",
            cond.replace(&round, &first),
            cond.replace(&round, &earlier),
        ));
        Some(Ret {
            cond: found,
            value: self.renamed(value, &round, &first, since),
        })
    }

    /// Reads a loop whose rounds only add to the `var`s declared before
    /// it (SPEC.md §7.46.1): `total := total + e`, also inside an `if`,
    /// where neither `e` nor a condition reads one of them. After the loop
    /// each is what it was plus the sum, over the loop's numbers, of what
    /// a round adds to it. `None` when the loop does more, returns, or
    /// needs a value about which nothing is known.
    fn added(
        &mut self,
        env: &mut Env<'p>,
        slot: usize,
        from: &str,
        to: &str,
        body: &[FnStmt],
        slots: &[usize],
    ) -> Option<Vec<(usize, Sym)>> {
        // Inside another reading "for every position" a sum depends on
        // that position too: its functions `P` take it (SPEC.md §7.46.6).
        // Where the parts of an item are being made, it is not read.
        if !self.position.is_empty() {
            return None;
        }
        let mut markers = Vec::new();
        for &s in slots {
            let sort = match env.lets[s] {
                Some(Sym::Int(_)) => sums::Sort::Int,
                Some(Sym::Dec(_)) => sums::Sort::Real,
                _ => return None,
            };
            markers.push((s, format!("|added {s}|"), sort));
        }
        let round = self.each_name();
        let range = format!("(and (<= {from} {round}) (<= {round} {to}))");
        let before = env.lets.clone();
        let guards = self.guards.len();
        let mark = self.mark();
        env.lets[slot] = Some(Sym::Int(round.clone()));
        for (s, marker, sort) in &markers {
            env.lets[*s] = Some(match sort {
                sums::Sort::Int => Sym::Int(marker.clone()),
                sums::Sort::Real => Sym::Dec(marker.clone()),
            });
        }
        self.guards.push(range);
        let returned = self.block(env, body, None);
        self.guards.truncate(guards);
        let after = std::mem::replace(&mut env.lets, before);
        if !self.kept(&mark) || returned.is_some() {
            return None;
        }
        let mut deltas = Vec::new();
        for (s, marker, sort) in &markers {
            let term = match &after[*s] {
                Some(Sym::Int(t) | Sym::Dec(t)) => t,
                _ => return None,
            };
            let delta = sums::delta(term, marker)?;
            if markers.iter().any(|(_, m, _)| delta.contains(m.as_str())) {
                return None;
            }
            deltas.push((*s, delta, *sort));
        }
        let mut values = Vec::new();
        for (s, delta, sort) in deltas {
            self.sums.known = self.guards.clone();
            let sum = self.sums.sum(from, to, &round, &delta, sort);
            self.sums.known.clear();
            let sum = sum?;
            values.push((
                s,
                match env.lets[s].clone()? {
                    Sym::Int(old) => Sym::Int(format!("(+ {old} {sum})")),
                    Sym::Dec(old) => Sym::Dec(format!("(+ {old} {sum})")),
                    _ => return None,
                },
            ));
        }
        Some(values)
    }

    /// Reads a loop whose rounds only append to one list declared before
    /// it, each round at most one item, where neither the item nor whether
    /// it is appended reads that list (SPEC.md §7.46.7): after the loop the
    /// list has, after the items it had, the item of each round that
    /// appends, in order. How many is the count of those rounds (§7.46.1);
    /// the `j`th is the item of the round `rank(j)`, the one round that
    /// appends at which `j` rounds have appended. `None` when the loop
    /// does more, returns, or needs a value about which nothing is known.
    fn picked(
        &mut self,
        env: &mut Env<'p>,
        slot: usize,
        from: &str,
        to: &str,
        body: &[FnStmt],
        slots: &[usize],
    ) -> Option<Vec<(usize, Sym)>> {
        // This reading of the loop (one body may be read for many calls).
        let reading = self.fresh;
        // Outside any reading "for every position", or inside rounds of
        // such loops only (SPEC.md §7.46.9): then what is named here is a
        // function of those rounds, and what holds of it is stated for
        // every one of them.
        if !self.position.is_empty() || self.bound != self.rounds.len() {
            return None;
        }
        let outer = self.rounds.clone();
        let function = env.function.expect("a loop is in a function");
        // The lists before the round: names for their counts and items.
        struct Slot {
            s: usize,
            count: String,
            of: Option<usize>,
            name: String,
            marker: String,
            since: usize,
            element: Ty,
        }
        let mut lists = Vec::new();
        for &s in slots {
            let (count, of) = match env.lets[s].clone()? {
                Sym::Items(count, of) => (count, of),
                list @ Sym::List(_) => {
                    let of = self.by_position(&list);
                    (Self::count(&list), of)
                }
                _ => return None,
            };
            let Ty::List(element) = function.refined.lets[s].clone() else {
                return None;
            };
            self.fresh += 1;
            let name = format!("picked {}", self.fresh);
            let since = self.lists.len();
            self.lists.push(ListDef::Named(name.clone(), Vec::new()));
            lists.push(Slot {
                s,
                count,
                of,
                marker: quoted(&name),
                name,
                since,
                element: *element,
            });
        }
        let round = self.each_name();
        let range = format!("(and (<= {from} {round}) (<= {round} {to}))");
        let before = env.lets.clone();
        let guards = self.guards.len();
        let mark = self.mark();
        env.lets[slot] = Some(Sym::Int(round.clone()));
        for l in &lists {
            env.lets[l.s] = Some(Sym::Items(l.marker.clone(), Some(l.since)));
        }
        self.guards.push(range);
        self.rounds.push(round.clone());
        let stated = self.round_facts.len();
        let returned = self.block(env, body, None);
        self.rounds.pop();
        self.guards.truncate(guards);
        let after = std::mem::replace(&mut env.lets, before);
        if !self.kept(&mark) || returned.is_some() {
            self.round_facts.truncate(stated);
            return None;
        }
        // What each round did to each list: when it appended, and what.
        let mut made = Vec::new();
        for l in &lists {
            let Some(Sym::Items(_, Some(list))) = after[l.s].clone() else {
                self.round_facts.truncate(stated);
                return None;
            };
            let Some((cond, Some(item))) = self.appended(list, l.since) else {
                self.round_facts.truncate(stated);
                return None;
            };
            made.push((cond, item));
        }
        // No item reads a list before the round.
        if made.iter().any(|(_, item)| {
            lists
                .iter()
                .any(|l| self.reads_marker(item, &l.name, l.since))
        }) {
            self.round_facts.truncate(stated);
            return None;
        }
        // A function of the outer rounds, applied to `args`.
        let head = |name: &str| match outer.is_empty() {
            true => name.to_string(),
            false => format!("{name} {}", outer.join(" ")),
        };
        let applied = |name: &str, args: &str| match (outer.is_empty(), args.is_empty()) {
            (true, true) => name.to_string(),
            (true, false) => format!("({name} {args})"),
            (false, true) => format!("({name} {})", outer.join(" ")),
            (false, false) => format!("({name} {} {args})", outer.join(" ")),
        };
        // The names each list gets: `before(round)`, its count before a
        // round, and a term for it before a round where an unknown kept
        // function is given it.
        struct Names {
            before: String,
            prefix: String,
            kept: Option<String>,
            reads: bool,
        }
        let mut names = Vec::new();
        for l in &lists {
            // Numbered as the list (`picked N`): no number of its own, so
            // the names of a proof that reads no `before` are as they were.
            let id = l.name.trim_start_matches("picked ");
            let kept = self
                .kept_lists
                .iter()
                .find(|(k, _)| *k == l.since)
                .map(|(_, t)| t.clone());
            names.push(Names {
                before: quoted(&format!("before {id}")),
                prefix: quoted(&format!("kept prefix {id}")),
                kept,
                reads: false,
            });
        }
        // Whether a round appends may read the lists as the rounds before
        // left them (SPEC.md §7.46.9): a count is then `before(round)`, and
        // the items those of the list after the loop at the same positions.
        let rename = |t: &str, names: &mut Vec<Names>| -> String {
            let mut t = t.to_string();
            for (l, n) in lists.iter().zip(names.iter_mut()) {
                let read =
                    t.contains(&l.name) || n.kept.as_ref().is_some_and(|k| t.contains(k.as_str()));
                if !read {
                    continue;
                }
                n.reads = true;
                let at = format!("({} {round})", head(&n.before));
                t = t.replace(&l.marker, &at);
                if let Some(k) = &n.kept {
                    t = t.replace(k.as_str(), &format!("({} {at})", head(&n.prefix)));
                }
            }
            t
        };
        let mut conds = Vec::new();
        for (cond, _) in &made {
            conds.push(rename(cond, &mut names));
        }
        let mut facts: Vec<String> = self.round_facts.drain(stated..).collect();
        for f in &mut facts {
            *f = rename(f, &mut names);
        }
        self.round_facts.extend(facts);
        // A list before the round read other than by its count and items.
        for (l, cond) in lists.iter().zip(&conds) {
            if cond.contains(&l.marker) {
                return None;
            }
        }
        // What holds of the new names: stated as it is outside other
        // rounds, else for every one of them.
        let binders: Vec<String> = outer.iter().map(|r| format!("({r} Int)")).collect();
        let binders = binders.join(" ");
        let mut out: Vec<(usize, Sym)> = Vec::new();
        let mut pending: Vec<(usize, usize, usize)> = Vec::new();
        for (k, (l, (cond, (_, item)))) in lists.iter().zip(conds.iter().zip(made)).enumerate() {
            self.fresh += 1;
            let rank = quoted(&format!("rank {}", self.fresh));
            let place = quoted(&format!("place {}", self.fresh));
            self.funs.push((rank.clone(), outer.len() + 1, "Int"));
            self.funs.push((place.clone(), outer.len() + 1, "Int"));
            self.fresh += 1;
            let added_name = quoted(&format!("appended {}", self.fresh));
            let added = match outer.is_empty() {
                true => self.constant(&format!("appended {}", self.fresh), "Int", None),
                false => {
                    self.funs.push((added_name.clone(), outer.len(), "Int"));
                    applied(&added_name, "")
                }
            };
            // Inside other rounds, a fact for every one of them: its
            // quantifier, if any, takes them too, and its pattern the
            // count of this list in them (a term wherever the list is
            // read), so that every variable is in it.
            let state = |unit: &mut Self, fact: String| {
                if outer.is_empty() {
                    unit.extra.push(fact);
                    return;
                }
                let flat = match (fact.strip_prefix("(forall ("), fact.find(" :pattern (")) {
                    (Some(rest), Some(at)) => {
                        let at = at - "(forall (".len();
                        let (body, pattern) = rest.split_at(at);
                        let pattern = &pattern[" :pattern (".len()..];
                        format!("(forall ({binders} {body} :pattern ({added} {pattern}")
                    }
                    _ => format!("(forall ({binders}) {fact})"),
                };
                unit.round_facts.push(flat);
            };
            let (rank_h, place_h) = (head(&rank), head(&place));
            // How many: at least 0 and at most the rounds; every round
            // when each appends.
            let rounds = format!("(ite (<= {from} {to}) (+ (- {to} {from}) 1) 0)");
            state(self, format!("(and (<= 0 {added}) (<= {added} {rounds}))"));
            if cond == "true" {
                state(self, format!("(= {added} {rounds})"));
            }
            // The rounds that append and the places 0 to that count less
            // one are one to one: `rank` gives the round of a place, `place` the
            // place of a round.
            let j = self.each_name();
            let at = format!("({rank_h} {j})");
            state(
                self,
                format!(
                    "(forall (({j} Int)) (! (=> (and (<= 0 {j}) (<= {j} (- {added} 1))) (and (<= \
                     {from} {at}) (<= {at} {to}) {} (= ({place_h} {at}) {j}))) :pattern ({at})))",
                    cond.replace(&round, &at)
                ),
            );
            let p = self.each_name();
            let when = cond.replace(&round, &p);
            let of_p = format!("({place_h} {p})");
            let pattern = sums::handle(&when, &p).unwrap_or_else(|| of_p.clone());
            state(
                self,
                format!(
                    "(forall (({p} Int)) (! (=> (and (<= {from} {p}) (<= {p} {to}) {when}) (and \
                     (<= 0 {of_p}) (<= {of_p} (- {added} 1)) (= ({rank_h} {of_p}) {p}))) :pattern \
                     ({pattern})))"
                ),
            );
            // The round that appended the last item, named: so a list
            // known to have items has a round that appended one. For a
            // list of one reading, only once its rounds are read in order
            // ([`Unit::ordered`]): other proofs need not read it.
            if !outer.is_empty() {
                let last = format!("(=> (<= 1 {added}) (<= {from} ({rank_h} (- {added} 1))))");
                self.round_facts.push(format!(
                    "(forall ({binders}) (! {last} :pattern ({added})))"
                ));
            }
            let total = match l.count.as_str() {
                "0" => added.clone(),
                _ => format!("(+ {} {added})", l.count),
            };
            let n = &names[k];
            let info = PickedList {
                from: from.to_string(),
                to: to.to_string(),
                count: l.count.clone(),
                round: round.clone(),
                cond: cond.clone(),
                item: item.clone(),
                element: l.element.clone(),
                rank: rank_h.clone(),
                place: place_h.clone(),
                added: added.clone(),
                before: n.before.clone(),
                prefix: n.prefix.clone(),
                ordered: false,
                with_prefix: false,
                since: l.since,
                body: body.as_ptr() as usize,
            };
            self.family_loops.push(reading);
            self.families.push(vec![
                rank.clone(),
                place.clone(),
                match outer.is_empty() {
                    true => added.clone(),
                    false => added_name.clone(),
                },
                n.before.clone(),
                n.prefix.clone(),
            ]);
            self.loose = true;
            let list = self.derived(
                total.clone(),
                ListDef::Picked {
                    of: l.of,
                    count: l.count.clone(),
                    round: round.clone(),
                    item,
                    rank: rank_h,
                    since: l.since,
                },
            );
            let Sym::Items(_, Some(index)) = list else {
                unreachable!("a derived list")
            };
            // Only lists outside other rounds are compared: one inside is
            // a list for every outer round.
            if outer.is_empty() {
                self.picked_lists.push(info);
                let me = self.picked_lists.len() - 1;
                pending.push((k, me, index));
            } else if names[k].reads {
                return None;
            }
            out.push((l.s, list));
        }
        // The counts before each round, where a round reads them; and the
        // items before a round, where it reads them.
        for &(k, me, index) in &pending {
            let l = &lists[k];
            if !names[k].reads {
                continue;
            }
            self.ordered(me, names[k].kept.is_some());
            let reads_items = conds.iter().any(|c| c.contains(&format!("|{}[", l.name)));
            if reads_items {
                let x = self.each_name();
                let total = self.picked_total(me);
                let mark = self.mark();
                let a = self.item_at(l.since, &l.element, &x);
                let b = self.item_at(index, &l.element, &x);
                let same = self.same(&l.element, &a, &b);
                if !self.kept(&mark) {
                    return None;
                }
                self.extra.push(format!(
                    "(forall (({x} Int)) (=> (and (<= 0 {x}) (<= {x} (- {total} 1))) {same}))"
                ));
            }
        }
        // Lists other loops over the same rounds appended to: the same
        // rounds append, the same lists (SPEC.md §7.46.9).
        if outer.is_empty() {
            for &(_, me, _) in &pending {
                self.merge(me);
            }
        }
        Some(out)
    }

    /// Whether `sym` reads the list before a round, named `name`, whose
    /// number is `marker`: by its name, or by a list made from it.
    fn reads_marker(&self, sym: &Sym, name: &str, marker: usize) -> bool {
        let all = |syms: &[Sym]| syms.iter().any(|s| self.reads_marker(s, name, marker));
        match sym {
            Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => t.contains(name),
            Sym::Record(_, fields) | Sym::Aggregate(fields) => all(fields),
            Sym::Option { some, value } => {
                some.contains(name) || self.reads_marker(value, name, marker)
            }
            Sym::List(items) => all(items),
            Sym::Items(count, list) => {
                count.contains(name) || list.is_some_and(|l| self.list_reads(l, name, marker, 0))
            }
            Sym::Choice { tag, cases } => tag.contains(name) || all(cases),
            Sym::Entity { fields, tags, .. } => {
                all(fields) || tags.iter().any(|t| t.contains(name))
            }
        }
    }

    /// Whether the list `list` is the list `marker` or made from it (or
    /// past a depth, to be safe).
    fn list_reads(&self, list: usize, name: &str, marker: usize, depth: usize) -> bool {
        if list == marker {
            return true;
        }
        if depth > 32 {
            return true;
        }
        let go = |l: usize| self.list_reads(l, name, marker, depth + 1);
        match &self.lists[list] {
            ListDef::Named(n, outer) => n.contains(name) || outer.iter().any(|o| o.contains(name)),
            ListDef::Known(items) => items.iter().any(|i| self.reads_marker(i, name, marker)),
            ListDef::Append { of, count, item } => {
                of.is_some_and(go) || count.contains(name) || self.reads_marker(item, name, marker)
            }
            ListDef::Set { of, position, item } => {
                go(*of) || position.contains(name) || self.reads_marker(item, name, marker)
            }
            ListDef::RemoveAt {
                of,
                position,
                count,
            } => go(*of) || position.contains(name) || count.contains(name),
            ListDef::Map {
                of, params, lets, ..
            } => {
                go(*of)
                    || params.iter().any(|p| self.reads_marker(p, name, marker))
                    || lets
                        .iter()
                        .flatten()
                        .any(|l| self.reads_marker(l, name, marker))
            }
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => cond.contains(name) || go(*then) || go(*otherwise),
            ListDef::Rounded(of) => go(*of),
            ListDef::Picked {
                of, count, item, ..
            } => {
                of.is_some_and(go) || count.contains(name) || self.reads_marker(item, name, marker)
            }
        }
    }

    /// How many items the list `picked_lists[k]` has after its loop.
    fn picked_total(&self, k: usize) -> String {
        let l = &self.picked_lists[k];
        match l.count.as_str() {
            "0" => l.added.clone(),
            _ => format!("(+ {} {})", l.count, l.added),
        }
    }

    /// States `before` of the list `picked_lists[k]` (and `prefix`, the
    /// term for it before a round, with `prefix`), once: the count before
    /// each round, from the old count up by one at each round that
    /// appends; a round that appends puts its item right after them, so
    /// the places follow the rounds in order. [Lean:
    /// `Entia.Sums.picked_before`.]
    fn ordered(&mut self, k: usize, prefix: bool) {
        if prefix && !self.picked_lists[k].with_prefix {
            self.picked_lists[k].with_prefix = true;
            let f = self.picked_lists[k].prefix.clone();
            self.funs.push((f, 1, "Int"));
        }
        if std::mem::replace(&mut self.picked_lists[k].ordered, true) {
            return;
        }
        let l = self.picked_lists[k].clone();
        let (before, from, to, count) = (&l.before, &l.from, &l.to, &l.count);
        if !l.added.starts_with('(') {
            let (rank, added) = (&l.rank, &l.added);
            self.extra.push(format!(
                "(=> (<= 1 {added}) (<= {from} ({rank} (- {added} 1))))"
            ));
        }
        self.funs.push((before.clone(), 1, "Int"));
        let q = self.each_name();
        let next = format!("({before} (+ {q} 1))");
        let step = l.cond.replace(&l.round, &q);
        self.extra.push(format!("(= ({before} {from}) {count})"));
        // Only at rounds the formula names otherwise (a term of the
        // condition at that round): a count before a round is a number
        // `before` is also read at, and from `before(x + 1)` alone the
        // solver would go on to `before(x)` for ever.
        let at_q = format!("({before} {q})");
        let anchor = sums::handle(&step.replace(&at_q, "|before here|"), &q)
            .filter(|h| !h.contains("|before here|"));
        let pattern = match anchor {
            Some(h) => format!("{next} {h}"),
            None => next.clone(),
        };
        self.extra.push(format!(
            "(forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} {to})) (= {next} (+ \
             ({before} {q}) (ite {step} 1 0)))) :pattern ({pattern})))"
        ));
        let q = self.each_name();
        let step = l.cond.replace(&l.round, &q);
        let of_q = format!("({} {q})", l.place);
        self.extra.push(format!(
            "(forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} {to}) {step}) (= {of_q} (- \
             ({before} {q}) {count}))) :pattern ({of_q})))"
        ));
        self.extra.push(format!(
            "(=> (<= {from} {to}) (= {} (- ({before} (+ {to} 1)) {count})))",
            l.added
        ));
    }

    /// Two loops over the same rounds that append to lists that start with
    /// as many items: where the same rounds append, they have as many
    /// items before every round, and the same round appends each item;
    /// where also the same items, they are the same list before every
    /// round. Stated for the list `picked_lists[k]` and every one before it,
    /// as facts that hold where what they ask holds: the solver finds
    /// whether it does. [Lean: `Entia.Sums.picked_same_rounds`.]
    fn merge(&mut self, k: usize) {
        let me = self.picked_lists[k].clone();
        for other in 0..k {
            let them = self.picked_lists[other].clone();
            if them.from != me.from || them.to != me.to || them.count != me.count {
                continue;
            }
            // Lists the same loop made (the same function read twice)
            // are the same by the same call (§7.43.5).
            if them.body == me.body {
                continue;
            }
            // Only lists that may well be the same: of one type, or each
            // appended where a list before the round says so.
            let reads_before = |cond: &str| {
                machinery(cond)
                    .iter()
                    .any(|n| n.starts_with("|before ") || n.starts_with("|kept prefix "))
            };
            if me.element != them.element && !(reads_before(&me.cond) && reads_before(&them.cond)) {
                continue;
            }
            self.ordered(k, false);
            self.ordered(other, false);
            let (from, to) = (&me.from, &me.to);
            let p = self.each_name();
            let mine = me.cond.replace(&me.round, &p);
            let theirs = them.cond.replace(&them.round, &p);
            let rounds = format!(
                "(forall (({p} Int)) (=> (and (<= {from} {p}) (<= {p} {to})) (= {mine} {theirs})))"
            );
            let q = self.each_name();
            // So the same rounds append the items at each place.
            let j = self.each_name();
            let same_counts = format!(
                "(and (= {} {}) (forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} (+ {to} \
                 1))) (= ({b1} {q}) ({b2} {q}))) :pattern (({b1} {q})) :pattern (({b2} {q})))) \
                 (forall (({j} Int)) (! (=> (and (<= 0 {j}) (<= {j} (- {} 1))) (= ({r1} {j}) ({r2} \
                 {j}))) :pattern (({r1} {j})) :pattern (({r2} {j})))))",
                me.added,
                them.added,
                me.added,
                b1 = me.before,
                b2 = them.before,
                r1 = me.rank,
                r2 = them.rank
            );
            // What the lemma may read: what is said of these lists, and of
            // the lists their conditions and items read.
            let mut want: Vec<String> = Vec::new();
            let mut seen = format!("{} {} {:?} {:?}", me.cond, them.cond, me.item, them.item);
            seen.push_str(&format!(
                " {} {} {} {}",
                me.added, them.added, me.before, them.before
            ));
            loop {
                let before = want.len();
                for family in &self.families {
                    if family.iter().any(|f| seen.contains(f.as_str()))
                        && !family.iter().all(|f| want.contains(f))
                    {
                        for f in family {
                            if !want.contains(f) {
                                want.push(f.clone());
                                seen.push(' ');
                                seen.push_str(f);
                            }
                        }
                    }
                }
                if want.len() == before {
                    break;
                }
            }
            self.merges.push(Merge {
                premise: rounds.clone(),
                conclusion: same_counts,
                want: want.clone(),
            });
            // The same items too, for lists that start empty: what the
            // rounds append is compared, not the items the lists start
            // with.
            if me.element != them.element
                || !(me.with_prefix && them.with_prefix)
                || me.count != "0"
            {
                continue;
            }
            let mark = self.mark();
            let x = self.renamed(me.item.clone(), &me.round, &p, me.since);
            let y = self.renamed(them.item.clone(), &them.round, &p, them.since);
            let items = self.same(&me.element, &x, &y);
            if !self.kept(&mark) {
                continue;
            }
            let r = self.each_name();
            self.merges.push(Merge {
                premise: format!(
                    "(and {rounds} (forall (({p} Int)) (=> (and (<= {from} {p}) (<= {p} {to}) \
                     {mine}) {items})))"
                ),
                conclusion: format!(
                    "(forall (({r} Int)) (! (= ({a} {r}) ({b} {r})) :pattern (({a} {r})) :pattern \
                     (({b} {r}))))",
                    a = me.prefix,
                    b = them.prefix
                ),
                want,
            });
        }
    }

    /// Proves, one by one, what the lists loops over the same rounds have
    /// in common (`merge`), each from what is said of those lists alone
    /// (and of the lists they read): where it is proved, it is a fact of
    /// every obligation. Each proof is a script of its own, recorded for
    /// Lean as every other (SPEC.md §7.46.9).
    fn settle_merges(&mut self, assumed: &[String], path: &str, span: Span) {
        // What holds of the parameters is kept whole, with what is said of
        // the lists it reads (a parameter's rule that reads a list a loop
        // builds, such as one each key once).
        let mut given: Vec<String> = Vec::new();
        for a in assumed {
            for n in machinery(a) {
                if let Some(family) = self.families.iter().find(|f| f.contains(&n)) {
                    for f in family {
                        if !given.contains(f) {
                            given.push(f.clone());
                        }
                    }
                }
            }
        }
        let mut merges = std::mem::take(&mut self.merges);
        // Until no more is proved: one may need what another proves.
        loop {
            let mut left = Vec::new();
            let before = self.merged.len();
            for m in merges {
                let proved = self.settle_merge(&m, assumed, &given, path, span);
                if !proved {
                    left.push(m);
                }
            }
            merges = left;
            if self.merged.len() == before || merges.is_empty() {
                break;
            }
        }
    }

    /// `script` with only the facts about the lists its goal reads, and
    /// what those lists are made from: the facts about other lists loops
    /// read exactly give a solver much to try that a proof does not need.
    /// A list's facts are those whose newest loop is the list's (lists of
    /// one loop go together; a loop is read after the loops it reads).
    /// Lists are followed to what they are made from `depth` times.
    /// `None` when that leaves every fact.
    fn focused(&self, script: &str, depth: usize) -> Option<String> {
        if self.families.is_empty() {
            return None;
        }
        // The loop of each name, by the order the loops were read.
        let mut order: Vec<usize> = Vec::new();
        let mut loop_of: HashMap<&str, usize> = HashMap::new();
        for (family, at) in self.families.iter().zip(&self.family_loops) {
            let i = match order.iter().position(|o| o == at) {
                Some(i) => i,
                None => {
                    order.push(*at);
                    order.len() - 1
                }
            };
            for name in family {
                loop_of.insert(name.as_str(), i);
            }
        }
        // Other names a fact may be about: sums, answers, kept lists.
        fn others(line: &str) -> Vec<String> {
            let mut out = Vec::new();
            let mut rest = line;
            while let Some(i) = rest.find('|') {
                let after = &rest[i + 1..];
                let Some(j) = after.find('|') else { break };
                let name = &after[..j];
                let kinds = ["sum ", "first ", "answer ", "kept list "];
                if kinds.iter().any(|k| {
                    name.strip_prefix(k)
                        .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
                }) {
                    let quoted = format!("|{name}|");
                    if !out.contains(&quoted) {
                        out.push(quoted);
                    }
                }
                rest = &after[j + 1..];
            }
            out
        }
        let body = script.trim_end();
        let start = body.rfind("\n(assert (not ").map(|i| i + 1)?;
        let (facts, goal) = (&body[..start], &body[start..]);
        let lines: Vec<&str> = facts.lines().collect();
        // Each fact's loop (the newest it names) and the names it reads.
        let link = |line: &str| {
            self.links.iter().chain(&self.merged).any(|l| {
                line.strip_prefix("(assert ")
                    .and_then(|r| r.strip_suffix(')'))
                    == Some(l.as_str())
            })
        };
        let read: Vec<(Option<usize>, Vec<String>, Vec<String>)> = lines
            .iter()
            .map(|line| {
                let names = machinery(line);
                let owner = names
                    .iter()
                    .filter_map(|n| loop_of.get(n.as_str()).copied())
                    .max();
                (owner, names, others(line))
            })
            .collect();
        let mut loops: Vec<bool> = vec![false; order.len()];
        let mut wanted: Vec<String> = others(goal);
        let mut unowned: Vec<String> = Vec::new();
        for n in machinery(goal) {
            match loop_of.get(n.as_str()) {
                Some(&i) => loops[i] = true,
                None => unowned.push(n),
            }
        }
        for _ in 0..depth {
            let mut more = false;
            for (line, (owner, names, other)) in lines.iter().zip(&read) {
                if !line.starts_with("(assert ") || link(line) {
                    continue;
                }
                let follow = match owner {
                    Some(i) => loops[*i],
                    None => {
                        other.iter().any(|n| wanted.contains(n))
                            || names.iter().any(|n| unowned.contains(n))
                    }
                };
                if !follow {
                    continue;
                }
                for n in names {
                    match loop_of.get(n.as_str()) {
                        Some(&i) if !loops[i] => {
                            loops[i] = true;
                            more = true;
                        }
                        Some(_) => {}
                        None if !unowned.contains(n) => {
                            unowned.push(n.clone());
                            more = true;
                        }
                        None => {}
                    }
                }
                for n in other {
                    if !wanted.contains(n) {
                        wanted.push(n.clone());
                        more = true;
                    }
                }
            }
            if !more {
                break;
            }
        }
        let mut out = String::new();
        let mut dropped = false;
        for (line, (owner, names, other)) in lines.iter().zip(&read) {
            let all_wanted = || {
                names
                    .iter()
                    .all(|n| loop_of.get(n.as_str()).is_none_or(|&i| loops[i]))
            };
            let keep = !line.starts_with("(assert ")
                || (link(line) && all_wanted())
                || !link(line)
                    && match owner {
                        Some(i) => loops[*i],
                        None => {
                            (names.is_empty() && other.is_empty())
                                || other.iter().any(|n| wanted.contains(n))
                                || names.iter().any(|n| unowned.contains(n))
                        }
                    };
            match keep {
                true => {
                    out.push_str(line);
                    out.push('\n');
                }
                false => dropped = true,
            }
        }
        out.push_str(goal);
        out.push('\n');
        dropped.then_some(out)
    }

    /// A proof of `script` (its goal last, asserted not to hold) the
    /// solver did not find with every fact: with the facts about what the
    /// goal reads alone, then with all those are made from, and, failing
    /// that, each part of a goal that is several (`and`) on its own, `split`
    /// times deep. Gives the steps the hardest part took and the scripts
    /// proved (each a theorem for Lean).
    fn prove_parts(&self, script: &str, split: usize) -> Option<(u32, Vec<String>)> {
        self.prove_parts_after(script, split, None)
    }

    /// The proof of `script` with only the facts about what its goal reads
    /// (`focused`, tried as `prove_parts` tries them): the steps it took
    /// and the script proved. One with room to spare if there is one, else
    /// the one near the budget that took fewest steps.
    fn prove_focused(&self, script: &str) -> Option<(u32, String)> {
        let mut best: Option<(u32, String)> = None;
        for depth in [0, usize::MAX] {
            let Some(focused) = self.focused(script, depth) else {
                continue;
            };
            if let Answer::Proved(used, proved) = solve_sums(&focused, &self.sums)
                && best.as_ref().is_none_or(|(u, _)| used < *u)
            {
                best = Some((used, proved.unwrap_or(focused)));
                if !fragile(used) {
                    break;
                }
            }
        }
        best
    }

    /// `prove_parts`; with `focused`, the focused scripts were tried
    /// already (`prove_focused`), with that proof near the budget if one
    /// was found, so only the parts are left.
    fn prove_parts_after(
        &self,
        script: &str,
        split: usize,
        focused: Option<Option<(u32, String)>>,
    ) -> Option<(u32, Vec<String>)> {
        let first_focused = focused.is_some();
        let mut tried: Vec<String> = Vec::new();
        // A proof near the budget is kept only if no other way is found
        // with room to spare.
        let mut fallback: Option<(u32, Vec<String>)> =
            focused.flatten().map(|(used, proved)| (used, vec![proved]));
        let mut found = |used: u32, scripts: Vec<String>| match fragile(used) {
            false => Some((used, scripts)),
            true => {
                if fallback.as_ref().is_none_or(|(u, _)| used < *u) {
                    fallback = Some((used, scripts));
                }
                None
            }
        };
        if split < 2 && !first_focused {
            match solve_sums(script, &self.sums) {
                Answer::Proved(used, proved) => {
                    if let Some(done) =
                        found(used, vec![proved.unwrap_or_else(|| script.to_string())])
                    {
                        return Some(done);
                    }
                }
                _ => tried.push(script.to_string()),
            }
        } else {
            tried.push(script.to_string());
        }
        for depth in [0, usize::MAX] {
            if first_focused {
                break;
            }
            let Some(focused) = self.focused(script, depth) else {
                continue;
            };
            if tried.contains(&focused) {
                continue;
            }
            if let Answer::Proved(used, proved) = solve_sums(&focused, &self.sums)
                && let Some(done) = found(used, vec![proved.unwrap_or_else(|| focused.clone())])
            {
                return Some(done);
            }
            tried.push(focused);
        }
        let split_up = || -> Option<(u32, Vec<String>)> {
            if split == 0 {
                return None;
            }
            let body = script.trim_end();
            let start = body.rfind("\n(assert (not ").map(|i| i + 1)?;
            let goal = body[start..]
                .strip_prefix("(assert (not ")?
                .strip_suffix("))")?;
            let parts = conjuncts(goal);
            if parts.len() < 2 {
                return None;
            }
            let mut most = 0;
            let mut scripts = Vec::new();
            for part in parts {
                let one = format!("{}(assert (not {part}))\n", &body[..start]);
                let (used, proved) = self.prove_parts(&one, split - 1)?;
                most = most.max(used);
                scripts.extend(proved);
            }
            Some((most, scripts))
        };
        match split_up() {
            Some(done) if !fragile(done.0) => Some(done),
            other => match (other, fallback) {
                (Some(a), Some(b)) => Some(if a.0 <= b.0 { a } else { b }),
                (a, b) => a.or(b),
            },
        }
    }

    /// `settle_merges` for one lemma: whether it was proved.
    fn settle_merge(
        &mut self,
        m: &Merge,
        assumed: &[String],
        given: &[String],
        path: &str,
        span: Span,
    ) -> bool {
        {
            let mut out = String::new();
            let mut header = self.script(
                assumed,
                &Obligation {
                    site: 0,
                    goal: Goal::Invariant {
                        value: String::new(),
                        name: String::new(),
                    },
                    path: Vec::new(),
                    term: "true".to_string(),
                    approximate: false,
                },
            );
            // Only declarations and facts about the lists named.
            header.truncate(
                header
                    .rfind("\n(assert (not ")
                    .map_or(header.len(), |i| i + 1),
            );
            for line in header.lines() {
                let keep = match line.starts_with("(assert ") {
                    false => true,
                    true => {
                        let names = machinery(line);
                        let wanted = |n: &String| m.want.contains(n) || given.contains(n);
                        let mine = names.iter().any(|n| m.want.contains(n));
                        (mine && names.iter().all(wanted))
                            || assumed.iter().any(|a| line == format!("(assert {a})"))
                            || (!names.is_empty() && names.iter().all(|n| given.contains(n)))
                    }
                };
                if keep {
                    out.push_str(line);
                    out.push('\n');
                }
            }
            // Each part of the premise on its own: smaller proofs, and a
            // goal Lean can take apart (`¬∀` gives a named position).
            let mut proved = Vec::new();
            for part in conjuncts(&m.premise) {
                let script = format!("{out}(assert (not {part}))\n");
                match solve_lemma(&script, &self.sums) {
                    Answer::Proved(_, done) => proved.push(done.unwrap_or(script)),
                    _ => return false,
                }
            }
            for script in &proved {
                certify::record(
                    path,
                    span,
                    "that loops over the same rounds append in the same rounds",
                    None,
                    script,
                );
            }
            self.merged.push(m.conclusion.clone());
            true
        }
    }

    /// What the round made of the list `list`, which was the list `marker`
    /// before it: when it appended (a condition) and what (`None`: it
    /// appended nothing). `None` when it did more than append one item.
    fn appended(&mut self, list: usize, marker: usize) -> Option<(String, Option<Sym>)> {
        if list == marker {
            return Some(("false".to_string(), None));
        }
        match self.lists[list].clone() {
            ListDef::Append {
                of: Some(of), item, ..
            } if of == marker => Some(("true".to_string(), Some(item))),
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => {
                let (a, x) = self.appended(then, marker)?;
                let (b, y) = self.appended(otherwise, marker)?;
                let when = match (a.as_str(), b.as_str()) {
                    ("true", "false") => cond.clone(),
                    ("false", "true") => format!("(not {cond})"),
                    _ if a == b => a.clone(),
                    _ => format!("(ite {cond} {a} {b})"),
                };
                let item = match (x, y) {
                    (Some(x), Some(y)) => Some(self.choose(&cond, x, y)),
                    (x, None) => x,
                    (None, y) => y,
                };
                Some((when, item))
            }
            _ => None,
        }
    }

    /// The position, from 0, of the first entity of `list` whose field
    /// `field` is `key`; -1 when there is none (SPEC.md §7.45.9).
    fn find(&mut self, list: Sym, element: &Ty, field: Option<usize>, key: &Sym) -> Sym {
        let key_of = |unit: &mut Self, item: Sym| match (field, item) {
            (None, item) => unit.equal(&item, key),
            (Some(field), Sym::Entity { fields, .. }) => unit.equal(&fields[field], key),
            (Some(_), other) => unreachable!("an entity, not {other:?}"),
        };
        match list {
            Sym::List(items) => {
                let mut found = "(- 1)".to_string();
                for (k, item) in items.iter().cloned().enumerate().rev() {
                    let same = key_of(self, item);
                    found = format!("(ite {same} {k} {found})");
                }
                Sym::Int(found)
            }
            Sym::Items(count, Some(list)) => {
                // The same search gives the same position.
                let memo = format!("{list} {count} {field:?} {key:?}");
                if let Some((_, found)) = self.found.iter().find(|(m, _)| *m == memo) {
                    return Sym::Int(found.clone());
                }
                // Inside a reading "for every position" one position is
                // found for each: a function of the positions the search
                // reads.
                let inside = self.bound > 0 && self.position.is_empty();
                self.fresh += 1;
                let name = format!("found {}", self.fresh);
                let constant = match inside {
                    true => None,
                    false => Some(self.constant(&name, "Int", None)),
                };
                let mark = self.mark();
                let each = self.each_name();
                let item = self.item_at(list, element, &each);
                let same_each = key_of(self, item);
                let found = constant.unwrap_or_else(|| {
                    let mut around = sums::outer(&format!("{count} {same_each}"));
                    around.retain(|p| *p != each);
                    self.funs.push((quoted(&name), around.len(), "Int"));
                    match around.is_empty() {
                        true => quoted(&name),
                        false => format!("({} {})", quoted(&name), around.join(" ")),
                    }
                });
                let at = self.item_at(list, element, &found);
                let same_found = key_of(self, at);
                if !self.kept(&mark) {
                    self.approximate = true;
                    return Sym::Int(self.unknown("Int"));
                }
                let first = format!(
                    "(or (and (= {found} (- 1)) (forall (({each} Int)) (=> (and (<= 0 {each}) (< \
                     {each} {count})) (not {same_each})))) (and (<= 0 {found}) (< {found} \
                     {count}) {same_found} (forall (({each} Int)) (=> (and (<= 0 {each}) (< \
                     {each} {found})) (not {same_each})))))"
                );
                match inside {
                    true => self.definitions.push(sums::for_every(first)),
                    false => self.extra.push(first),
                }
                self.found.push((memo, found.clone()));
                Sym::Int(found)
            }
            _ => {
                self.approximate = true;
                Sym::Int(self.unknown("Int"))
            }
        }
    }

    /// `a` where `cond` holds and `b` where it does not.
    fn choose(&mut self, cond: &str, a: Sym, b: Sym) -> Sym {
        // What literals decide is one side (SPEC.md §7.42.6.1).
        match simplified(cond) {
            Folded::Bool(true) => return a,
            Folded::Bool(false) => return b,
            _ => {}
        }
        self.choose_on(cond, a, b)
    }

    /// `if cond then a else b` of terms of the sort `sort`: that term when
    /// either side is the same.
    fn ite(&mut self, cond: &str, a: &str, b: &str, sort: &'static str) -> String {
        match a == b {
            true => a.to_string(),
            false => self.named_term(format!("(ite {cond} {a} {b})"), sort),
        }
    }

    /// `choose` once literals have not decided `cond`.
    fn choose_on(&mut self, cond: &str, a: Sym, b: Sym) -> Sym {
        let named = self.named_term(cond.to_string(), "Bool");
        let cond = named.as_str();
        match (a, b) {
            (Sym::Bool(a), Sym::Bool(b)) => Sym::Bool(self.ite(cond, &a, &b, "Bool")),
            (Sym::Int(a), Sym::Int(b)) => Sym::Int(self.ite(cond, &a, &b, "Int")),
            (Sym::Dec(a), Sym::Dec(b)) => Sym::Dec(self.ite(cond, &a, &b, "Real")),
            (Sym::Text(a), Sym::Text(b)) => Sym::Text(self.ite(cond, &a, &b, "Int")),
            (Sym::Record(value, a), Sym::Record(_, b)) => Sym::Record(
                value,
                a.into_iter()
                    .zip(b)
                    .map(|(a, b)| self.choose_on(cond, a, b))
                    .collect(),
            ),
            (Sym::Option { some: a, value: x }, Sym::Option { some: b, value: y }) => Sym::Option {
                some: self.ite(cond, &a, &b, "Bool"),
                value: Box::new(self.choose_on(cond, *x, *y)),
            },
            (Sym::List(a), Sym::List(b)) if a.len() == b.len() => Sym::List(Rc::new(
                Rc::unwrap_or_clone(a)
                    .into_iter()
                    .zip(Rc::unwrap_or_clone(b))
                    .map(|(a, b)| self.choose_on(cond, a, b))
                    .collect(),
            )),
            (Sym::Items(a, Some(then)), Sym::Items(b, Some(otherwise))) => {
                let count = self.ite(cond, &a, &b, "Int");
                self.derived(
                    count,
                    ListDef::Choose {
                        cond: cond.to_string(),
                        then,
                        otherwise,
                    },
                )
            }
            // A list whose items are known one by one is read by position
            // too, so the items of either are known (an empty one has
            // none to read).
            (a @ (Sym::List(_) | Sym::Items(..)), b @ (Sym::List(_) | Sym::Items(..))) => {
                let count = self.ite(cond, &Self::count(&a), &Self::count(&b), "Int");
                let empty = |s: &Sym| matches!(s, Sym::List(items) if items.is_empty());
                let (x, y) = (self.by_position(&a), self.by_position(&b));
                match (x, y) {
                    (Some(then), Some(otherwise)) => self.derived(
                        count,
                        ListDef::Choose {
                            cond: cond.to_string(),
                            then,
                            otherwise,
                        },
                    ),
                    (Some(only), None) if empty(&b) => self.derived(
                        count,
                        ListDef::Choose {
                            cond: cond.to_string(),
                            then: only,
                            otherwise: only,
                        },
                    ),
                    (None, Some(only)) if empty(&a) => self.derived(
                        count,
                        ListDef::Choose {
                            cond: cond.to_string(),
                            then: only,
                            otherwise: only,
                        },
                    ),
                    _ => Sym::Items(count, None),
                }
            }
            (Sym::Aggregate(a), Sym::Aggregate(b)) => Sym::Aggregate(
                a.into_iter()
                    .zip(b)
                    .map(|(a, b)| self.choose_on(cond, a, b))
                    .collect(),
            ),
            (
                Sym::Entity {
                    entity,
                    fields: a,
                    tags: x,
                },
                Sym::Entity {
                    fields: b, tags: y, ..
                },
            ) => Sym::Entity {
                entity,
                fields: a
                    .into_iter()
                    .zip(b)
                    .map(|(a, b)| self.choose_on(cond, a, b))
                    .collect(),
                tags: x
                    .iter()
                    .zip(&y)
                    .map(|(x, y)| self.ite(cond, x, y, "Int"))
                    .collect(),
            },
            (Sym::Choice { tag: a, cases: x }, Sym::Choice { tag: b, cases: y }) => Sym::Choice {
                tag: self.ite(cond, &a, &b, "Int"),
                cases: x
                    .into_iter()
                    .zip(y)
                    .map(|(x, y)| self.choose_on(cond, x, y))
                    .collect(),
            },
            (a, b) => unreachable!("chose between {a:?} and {b:?}"),
        }
    }

    /// Reads a block: the let slots of `env` are what they are after it,
    /// and the result says what it returns and when. Inside an `if` its
    /// condition is a fact, and after a statement that may return, it did
    /// not (SPEC.md §7.19.3).
    fn block(
        &mut self,
        env: &mut Env<'p>,
        block: &[FnStmt],
        path: Option<&[String]>,
    ) -> Option<Ret> {
        let mut facts: Option<Vec<String>> = path.map(<[String]>::to_vec);
        let with = |facts: &Option<Vec<String>>, new: &[&str]| {
            facts.as_ref().map(|facts| {
                let mut facts = facts.clone();
                facts.extend(new.iter().map(|f| f.to_string()));
                facts
            })
        };
        let guards = self.guards.len();
        // The statements passed that return on some paths.
        let mut earlier: Vec<Ret> = Vec::new();
        let mut last = None;
        for statement in block {
            let partial = match statement {
                FnStmt::Check { .. } => unreachable!("bodies are not proved yet"),
                FnStmt::Let { slot, value } => {
                    let value = self.eval(env, value, facts.as_deref());
                    env.lets[*slot] = Some(value);
                    None
                }
                FnStmt::Return(value) => {
                    last = Some(self.eval(env, value, facts.as_deref()));
                    break;
                }
                // A command (SPEC.md §7.26.4).
                FnStmt::Write(text) => {
                    self.eval(env, text, facts.as_deref());
                    None
                }
                // The arguments of a deferred call are computed at the
                // `defer` (SPEC.md §7.32.3).
                FnStmt::Defer(call) => {
                    if let FnStmt::Write(text) = &**call {
                        self.eval(env, text, facts.as_deref());
                    }
                    None
                }
                FnStmt::Ask { slot, question } => {
                    self.eval(env, question, facts.as_deref());
                    env.lets[*slot] = Some(self.answer(&Ty::String));
                    None
                }
                FnStmt::Stop => {
                    last = Some(Sym::Bool("true".to_string()));
                    break;
                }
                // A constructor of an aggregate (SPEC.md §7.16.4): its
                // rules are false on no run that reaches it, and what it
                // makes is its fields from the arguments, with no two
                // entities of one type that share an identity.
                FnStmt::Create {
                    slot,
                    aggregate,
                    create,
                    args,
                    site,
                } => {
                    let args: Vec<Sym> = args
                        .iter()
                        .map(|a| self.eval(env, a, facts.as_deref()))
                        .collect();
                    let program = self.program;
                    let index = program
                        .aggregates
                        .iter()
                        .position(|a| a.name == *aggregate)
                        .expect("the checker found the aggregate");
                    let decl = &program.aggregates[index];
                    // A constructor that makes an `Unidentified<...>`
                    // sets every field but the identity (SPEC.md §7.34.2),
                    // which is then any value of its type.
                    let (made, unidentified) = match decl
                        .creates
                        .iter()
                        .find(|c| c.name == *create && !c.alternative)
                    {
                        Some(made) => (made, false),
                        None => (
                            decl.drafts
                                .iter()
                                .find(|c| c.name == *create && !c.alternative)
                                .expect("the checker found the constructor"),
                            true,
                        ),
                    };
                    let called = format!("{aggregate}.{create}");
                    let types: Vec<Ty> = decl
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(k, _)| !unidentified || *k != decl.key)
                        .map(|(_, f)| f.ty.clone())
                        .collect();
                    let mut fields = self.made_fields(made, &types, &args);
                    if unidentified {
                        let identity = self.answer(&decl.fields[decl.key].ty);
                        fields.insert(decl.key, identity);
                    }
                    let value = Sym::Aggregate(fields);
                    if let Some(facts) = facts.as_deref() {
                        self.refute_guards(
                            *site,
                            facts,
                            &called,
                            &made.guards,
                            &made.rules,
                            made.data.as_ref(),
                            &args,
                        );
                        self.refute_repeats(*site, facts, &called, &value);
                    }
                    env.lets[*slot] = Some(value);
                    None
                }
                // An action or a deletion (SPEC.md §7.16.4): its rules on
                // data are false on no run that reaches it. What it gives
                // is valid and otherwise unknown.
                FnStmt::Act {
                    slot,
                    aggregate,
                    action,
                    args,
                    site,
                } => {
                    let args: Vec<Sym> = args
                        .iter()
                        .map(|a| self.eval(env, a, facts.as_deref()))
                        .collect();
                    let program = self.program;
                    let called = program
                        .aggregates
                        .iter()
                        .find(|a| a.name == *aggregate)
                        .and_then(|a| a.actions.iter().find(|x| x.name == *action));
                    if let (Some(facts), Some(called), Some(receiver)) =
                        (facts.as_deref(), called, env.lets[*slot].clone())
                    {
                        let name = format!("{aggregate}.{action}");
                        let mut given = vec![receiver];
                        given.extend(args);
                        self.refute_guards(
                            *site,
                            facts,
                            &name,
                            &called.guards,
                            &called.rules,
                            called.data.as_ref(),
                            &given,
                        );
                    }
                    env.lets[*slot] = Some(self.answer(&Ty::Aggregate(aggregate.clone())));
                    None
                }
                // A constructor of an entity (SPEC.md §7.16.4, §7.54), as
                // one of an aggregate: what it makes is the entity with its
                // fields from the arguments, in its start states.
                FnStmt::Make {
                    slot,
                    entity,
                    create,
                    args,
                    site,
                } => {
                    let args: Vec<Sym> = args
                        .iter()
                        .map(|a| self.eval(env, a, facts.as_deref()))
                        .collect();
                    let program = self.program;
                    let index = self.entity_index(entity);
                    let made = program.entity_creates[index]
                        .iter()
                        .find(|c| c.name == *create && !c.alternative)
                        .expect("the checker found the constructor");
                    let called = format!("{entity}.{create}");
                    let fields: Vec<Ty> = program.entities[index]
                        .fields
                        .iter()
                        .map(|f| f.ty.clone())
                        .collect();
                    let value = Sym::Entity {
                        entity: index,
                        fields: self.made_fields(made, &fields, &args),
                        tags: made.start.iter().map(|s| s.state.to_string()).collect(),
                    };
                    if let Some(facts) = facts.as_deref() {
                        self.refute_guards(
                            *site,
                            facts,
                            &called,
                            &made.guards,
                            &made.rules,
                            made.data.as_ref(),
                            &args,
                        );
                        self.refute_repeats(*site, facts, &called, &value);
                    }
                    env.lets[*slot] = Some(value);
                    None
                }
                FnStmt::Identify {
                    slot,
                    aggregate,
                    identity,
                    ..
                } => {
                    self.eval(env, identity, facts.as_deref());
                    env.lets[*slot] = Some(self.answer(&Ty::Aggregate(aggregate.clone())));
                    None
                }
                FnStmt::Store {
                    op,
                    slot,
                    aggregate,
                    id,
                    ..
                } => {
                    if let Some(id) = id {
                        self.eval(env, id, facts.as_deref());
                    }
                    let given = match op {
                        StoreOp::Insert | StoreOp::Delete => None,
                        StoreOp::Get | StoreOp::Assign => Some(Ty::Aggregate(aggregate.clone())),
                        StoreOp::Exists => Some(Ty::Bool),
                        StoreOp::All => Some(Ty::List(Box::new(Ty::Aggregate(aggregate.clone())))),
                    };
                    if let Some(ty) = given {
                        env.lets[*slot] = Some(self.answer(&ty));
                    }
                    None
                }
                FnStmt::Repeat { body } => self.rounds(env, body, facts.as_deref()),
                // A call of a command (SPEC.md §7.52.5): what it gives is
                // some valid value of its type that keeps its `ensures`.
                FnStmt::Command {
                    slot,
                    command,
                    args,
                } => {
                    let args: Vec<Sym> = args
                        .iter()
                        .map(|a| self.eval(env, a, facts.as_deref()))
                        .collect();
                    if let Some(slot) = slot {
                        let program = self.program;
                        let callee = program
                            .commands
                            .iter()
                            .find(|c| c.name == *command)
                            .expect("the checker found the command");
                        let ty = callee.refined.result.as_ref().unwrap_or(&callee.result);
                        let value = match self.rounds.len() == self.bound && self.bound > 0 {
                            true => self.round_answer(callee, ty, args),
                            false => {
                                let value = self.answer(ty);
                                self.promised(callee, args, &value);
                                value
                            }
                        };
                        env.lets[*slot] = Some(value);
                    }
                    None
                }
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let cond = self.boolean(env, cond, facts.as_deref());
                    self.fork(
                        env,
                        &cond,
                        Branch::Block(then),
                        Branch::Block(otherwise),
                        facts.as_deref(),
                    )
                }
                // A chain of tests of the index (SPEC.md §7.29.7).
                // A function type kept in fields that no function is kept
                // in has no values (SPEC.md §7.50.5): its call gives some
                // value of its result, about which nothing is known.
                FnStmt::Match { arms, .. } if arms.is_empty() => {
                    let result = env
                        .function
                        .map(|f| f.refined.result.clone().unwrap_or_else(|| f.result.clone()));
                    let result = result.expect("a `when` without cases is in a function");
                    last = Some(self.opaque(&result, "result"));
                    break;
                }
                // The call of a function kept in a field (SPEC.md §7.50.6):
                // where the function is known (a constant, a value made in
                // sight), the call is read through it; otherwise it gives
                // some valid value of its result, whatever functions the
                // program keeps elsewhere, so a proof neither grows with
                // them nor depends on them.
                FnStmt::Match { of, arms }
                    if env
                        .function
                        .is_some_and(|f| f.name.starts_with("function(")) =>
                {
                    let Sym::Choice { tag, .. } = self.eval(env, of, facts.as_deref()) else {
                        unreachable!("a kept function is a choice");
                    };
                    match tag.parse::<usize>() {
                        Ok(k) if k < arms.len() => self.block(env, &arms[k], facts.as_deref()),
                        _ => {
                            let function = env.function.expect("in a function");
                            let result = function
                                .refined
                                .result
                                .clone()
                                .unwrap_or_else(|| function.result.clone());
                            last = Some(self.opaque(&result, "result"));
                            break;
                        }
                    }
                }
                FnStmt::Match { of, arms } => match self.eval(env, of, facts.as_deref()) {
                    Sym::Choice { tag, .. } => self.branch(
                        env,
                        Branch::Arms(Arms { tag, arms, from: 0 }),
                        facts.as_deref(),
                    ),
                    other => unreachable!("`when` on {other:?}"),
                },
                FnStmt::For {
                    slot,
                    from,
                    to,
                    invariants,
                    body,
                } => {
                    let parts = Loop {
                        slot: *slot,
                        from,
                        to,
                        invariants,
                        body,
                    };
                    self.repeat(env, &parts, facts.as_deref())
                }
            };
            if let Some(ret) = partial {
                if ret.cond == "true" {
                    last = Some(ret.value);
                    break;
                }
                let not = format!("(not {})", ret.cond);
                self.guards.push(not.clone());
                facts = with(&facts, &[&not]);
                earlier.push(ret);
            }
        }
        self.guards.truncate(guards);
        let cond = match (&last, earlier.len()) {
            (Some(_), _) => "true".to_string(),
            (None, 0) => return None,
            (None, _) => {
                let conds: Vec<&str> = earlier.iter().map(|r| r.cond.as_str()).collect();
                format!("(or false {})", conds.join(" "))
            }
        };
        let mut value = match last {
            Some(value) => value,
            None => earlier.pop().expect("a return").value,
        };
        for ret in earlier.into_iter().rev() {
            value = self.choose(&ret.cond, ret.value, value);
        }
        Some(Ret { cond, value })
    }

    /// Reads `then` where `cond` holds and `otherwise` where it does not
    /// (SPEC.md §7.19.3): the slots are what the branch that ran left.
    fn fork(
        &mut self,
        env: &mut Env<'p>,
        cond: &str,
        then: Branch<'_>,
        otherwise: Branch<'_>,
        path: Option<&[String]>,
    ) -> Option<Ret> {
        let facts: Option<Vec<String>> = path.map(<[String]>::to_vec);
        let with = |facts: &Option<Vec<String>>, new: &[&str]| {
            facts.as_ref().map(|facts| {
                let mut facts = facts.clone();
                facts.extend(new.iter().map(|f| f.to_string()));
                facts
            })
        };
        let cond = cond.to_string();
        let not = format!("(not {cond})");
        let before = env.lets.clone();
        self.guards.push(cond.clone());
        let a = self.branch(env, then, with(&facts, &[&cond]).as_deref());
        self.guards.pop();
        let after_then = std::mem::replace(&mut env.lets, before);
        self.guards.push(not.clone());
        let b = self.branch(env, otherwise, with(&facts, &[&not]).as_deref());
        self.guards.pop();
        // A slot is what the block that ran left in it.
        let after_else = std::mem::take(&mut env.lets);
        env.lets = after_then
            .into_iter()
            .zip(after_else)
            .map(|slots| match slots {
                (Some(a), Some(b)) if a == b => Some(a),
                (Some(a), Some(b)) => Some(self.choose(&cond, a, b)),
                (a, b) => a.or(b),
            })
            .collect();
        match (a, b) {
            (None, None) => None,
            (Some(a), None) => Some(Ret {
                cond: and(&cond, &a.cond),
                value: a.value,
            }),
            (None, Some(b)) => Some(Ret {
                cond: and(&not, &b.cond),
                value: b.value,
            }),
            (Some(a), Some(b)) => Some(Ret {
                cond: match (a.cond.as_str(), b.cond.as_str()) {
                    ("true", "true") => "true".to_string(),
                    (a, b) => format!("(ite {cond} {a} {b})"),
                },
                value: self.choose(&cond, a.value, b.value),
            }),
        }
    }

    /// Reads a branch of an `if` or of a `when`.
    fn branch(
        &mut self,
        env: &mut Env<'p>,
        branch: Branch<'_>,
        path: Option<&[String]>,
    ) -> Option<Ret> {
        match branch {
            Branch::Block(block) => self.block(env, block, path),
            Branch::Arms(Arms { arms, from, .. }) if from + 1 == arms.len() => {
                self.block(env, &arms[from], path)
            }
            Branch::Arms(Arms { tag, arms, from }) => {
                let cond = format!("(= {tag} {from})");
                self.fork(
                    env,
                    &cond,
                    Branch::Block(&arms[from]),
                    Branch::Arms(Arms {
                        tag: tag.clone(),
                        arms,
                        from: from + 1,
                    }),
                    path,
                )
            }
        }
    }

    /// Reads a loop (SPEC.md §7.19.7): its body is read once, for a round
    /// about which nothing is known but the range of its number; the
    /// slots it assigns hold unknown valid values in that round and after
    /// the loop.
    fn repeat(
        &mut self,
        env: &mut Env<'p>,
        parts: &Loop<'_>,
        path: Option<&[String]>,
    ) -> Option<Ret> {
        let Loop {
            slot,
            from,
            to,
            invariants,
            body,
        } = *parts;
        let function = env.function.expect("a loop is in a function");
        let int = |sym: Sym| match sym {
            Sym::Int(term) => term,
            other => unreachable!("a loop from or to {other:?}"),
        };
        let from = int(self.eval(env, from, path));
        let to = int(self.eval(env, to, path));
        // Numbers known from where it is called: read round by round
        // (SPEC.md §7.42.6).
        if path.is_none()
            && let Some(ret) = self.unroll(env, slot, &from, &to, body)
        {
            return ret;
        }
        let mut slots = Vec::new();
        assigned(body, &mut slots);
        slots.sort();
        slots.dedup();
        // Only what was declared before the loop lives on after it.
        slots.retain(|s| env.lets[*s].is_some());
        // A loop that assigns none of them is read exactly (SPEC.md
        // §7.43.5); its body is still read as below for what it must
        // prove.
        let exact = match slots.is_empty() {
            true => self.exact(env, slot, &from, &to, body),
            false => None,
        };
        if exact.is_some() && path.is_none() {
            return exact;
        }
        // A loop that only adds to them is read exactly too (SPEC.md
        // §7.46.1).
        let added = match slots.is_empty() {
            true => None,
            false => self
                .added(env, slot, &from, &to, body, &slots)
                // A loop with invariants keeps what they say of it, where
                // they are proved; read in a call, it is read exactly.
                .or_else(|| match invariants.is_empty() || path.is_none() {
                    true => self.picked(env, slot, &from, &to, body, &slots),
                    false => None,
                }),
        };
        if let (Some(added), None) = (&added, path) {
            for (s, value) in added {
                env.lets[*s] = Some(value.clone());
            }
            env.lets[slot] = None;
            return None;
        }
        // What the reading below takes as unknown is known exactly after
        // the loop when it adds: obligations after it are not approximate
        // for that (those in the round keep their own mark).
        let approximate = self.approximate;
        // Before the first round every invariant holds, with the loop's
        // name one below the first number.
        env.lets[slot] = Some(Sym::Int(format!("(- {from} 1)")));
        if let Some(facts) = path {
            for invariant in invariants {
                let term = self.boolean(env, &invariant.expr, None);
                self.obligations.push(Obligation {
                    site: invariant.site,
                    goal: Goal::Loop {
                        function: function.name.clone(),
                        name: invariant.name.clone(),
                        first: true,
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.approximate,
                });
            }
        }
        let before = env.lets.clone();
        for &s in &slots {
            env.lets[s] = Some(self.opaque(&function.refined.lets[s], "in the loop"));
        }
        self.fresh += 1;
        let name = format!("round {}", self.fresh);
        let step = self.constant(&name, "Int", None);
        let mut round = vec![format!("(<= {from} {step})"), format!("(<= {step} {to})")];
        // The round before kept the invariants.
        env.lets[slot] = Some(Sym::Int(format!("(- {step} 1)")));
        for invariant in invariants {
            let term = self.boolean(env, &invariant.expr, None);
            round.push(term);
        }
        env.lets[slot] = Some(Sym::Int(step.clone()));
        let facts = path.map(|facts| {
            let mut facts = facts.to_vec();
            facts.extend(round.iter().cloned());
            facts
        });
        self.guards.extend(round.iter().cloned());
        let returned = self.block(env, body, facts.as_deref());
        // A round that does not return keeps them.
        if let Some(mut facts) = facts {
            if let Some(ret) = &returned {
                facts.push(format!("(not {})", ret.cond));
            }
            for invariant in invariants {
                let term = self.boolean(env, &invariant.expr, None);
                self.obligations.push(Obligation {
                    site: invariant.site,
                    goal: Goal::Loop {
                        function: function.name.clone(),
                        name: invariant.name.clone(),
                        first: false,
                    },
                    path: facts.clone(),
                    term,
                    approximate: true,
                });
            }
        }
        self.guards.truncate(self.guards.len() - round.len());
        env.lets = before;
        // After the loop: unchanged when no round ran.
        let ran = format!("(<= {from} {to})");
        for &s in &slots {
            let after = self.opaque(&function.refined.lets[s], "after the loop");
            let old = env.lets[s].take().expect("declared before the loop");
            env.lets[s] = Some(self.choose(&ran, after, old));
        }
        // After the last round they hold, with the loop's name the last
        // number.
        env.lets[slot] = Some(Sym::Int(to.clone()));
        let reached = and(&format!("(and true {})", self.guards.join(" ")), &ran);
        for invariant in invariants {
            let term = self.boolean(env, &invariant.expr, None);
            self.extra.push(format!("(=> {reached} {term})"));
        }
        env.lets[slot] = None;
        if let Some(added) = added {
            for (s, value) in added {
                env.lets[s] = Some(value);
            }
            self.approximate = approximate;
        }
        if exact.is_some() {
            return exact;
        }
        // A `return` in the body: the loop may return, some valid value.
        returned.map(|_| {
            let unknown = self.unknown("Bool");
            Ret {
                cond: and(&ran, &unknown),
                value: self.opaque(
                    function.refined.result.as_ref().unwrap_or(&function.result),
                    "returned in the loop",
                ),
            }
        })
    }

    /// Reads a loop whose numbers are literals, as a call on known values
    /// gives them (SPEC.md §7.42.6), round by round: each round with its
    /// number, the slots what the round before left, the loop returning
    /// what the first round that returns does. `None` (read it as for any
    /// numbers) when the numbers are not literals, inside a reading "for
    /// every position", or past `UNROLLED` rounds. The proof of the
    /// function itself still reads the loop for any numbers, so its loop
    /// invariants are not needed here.
    fn unroll(
        &mut self,
        env: &mut Env<'p>,
        slot: usize,
        from: &str,
        to: &str,
        body: &[FnStmt],
    ) -> Option<Option<Ret>> {
        if self.bound > 0 || !self.position.is_empty() {
            return None;
        }
        let last_term = to;
        let from = literal(from)?;
        // `to` a literal, or one of a few literals (the count of a list a
        // round before built where unknown values decided whether to
        // append): the rounds past the least of them run only where `to`
        // reaches them (SPEC.md §7.42.6.1).
        let (least, to) = match literal(to) {
            Some(to) => (to, to),
            None => self.bounds(to, 0)?,
        };
        // No round when `to` is below `from`; too many rounds (however
        // far apart the numbers are) read as for any numbers.
        let rounds = (i128::from(to) - i128::from(from) + 1).max(0);
        let rounds = usize::try_from(rounds).ok()?;
        if rounds > UNROLLED - self.unrolled {
            return None;
        }
        self.unrolled += rounds;
        let before: Vec<bool> = env.lets.iter().map(Option::is_some).collect();
        let guards = self.guards.len();
        let mut earlier: Vec<Ret> = Vec::new();
        let mut last = None;
        for number in from..=to {
            env.lets[slot] = Some(Sym::Int(number.to_string()));
            let read = match number > least {
                true => {
                    let runs = format!("(<= {number} {last_term})");
                    self.fork(env, &runs, Branch::Block(body), Branch::Block(&[]), None)
                }
                false => self.block(env, body, None),
            };
            let Some(ret) = read else {
                self.named(env);
                continue;
            };
            if ret.cond == "true" {
                last = Some(self.defined(ret.value));
                break;
            }
            self.named(env);
            let cond = match simplified(&ret.cond) {
                Folded::Bool(true) => {
                    last = Some(self.defined(ret.value));
                    break;
                }
                Folded::Bool(false) => continue,
                _ => match self.defined(Sym::Bool(ret.cond)) {
                    Sym::Bool(cond) => cond,
                    other => unreachable!("a condition is a Bool, not {other:?}"),
                },
            };
            self.guards.push(format!("(not {cond})"));
            let value = self.defined(ret.value);
            earlier.push(Ret { cond, value });
        }
        self.guards.truncate(guards);
        // Only what was declared before the loop lives on after it.
        for (s, declared) in before.into_iter().enumerate() {
            if !declared {
                env.lets[s] = None;
            }
        }
        env.lets[slot] = None;
        let cond = match (&last, earlier.len()) {
            (Some(_), _) => "true".to_string(),
            (None, 0) => return Some(None),
            (None, _) => {
                let conds: Vec<&str> = earlier.iter().map(|r| r.cond.as_str()).collect();
                format!("(or false {})", conds.join(" "))
            }
        };
        let mut value = match last {
            Some(value) => value,
            None => earlier.pop().expect("a return").value,
        };
        for ret in earlier.into_iter().rev() {
            value = self.choose(&ret.cond, ret.value, value);
        }
        Some(Some(Ret { cond, value }))
    }

    /// The least and the greatest number an `Int` term can be, when it is
    /// made of literals, `ite`s of such and names `defined` gave them
    /// (`None` otherwise, or past a depth of 64).
    fn bounds(&self, term: &str, depth: usize) -> Option<(i64, i64)> {
        if let Some(n) = literal(term) {
            return Some((n, n));
        }
        if depth > 64 {
            return None;
        }
        if let Some(defined) = self.named_ints.get(term) {
            return self.bounds(defined, depth + 1);
        }
        match parts(term)?.as_slice() {
            ["ite", _, a, b] => {
                let (a, b) = (self.bounds(a, depth + 1)?, self.bounds(b, depth + 1)?);
                Some((a.0.min(b.0), a.1.max(b.1)))
            }
            ["+", a, b] => {
                let (a, b) = (self.bounds(a, depth + 1)?, self.bounds(b, depth + 1)?);
                Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?))
            }
            _ => None,
        }
    }

    /// Gives every slot that has a value a name of its own, so that the
    /// next round reads the name and not the whole term again.
    fn named(&mut self, env: &mut Env<'p>) {
        for s in 0..env.lets.len() {
            if let Some(sym) = env.lets[s].take() {
                env.lets[s] = Some(self.defined(sym));
            }
        }
    }

    /// `sym` with each part that is not a name or a literal replaced by a
    /// new constant, defined to be that part. Only outside a reading "for
    /// every position", where a constant is one value.
    fn defined(&mut self, sym: Sym) -> Sym {
        let leaf = |this: &mut Self, term: String, sort: &'static str| -> String {
            // Only where the term is integers and truth values: decimals
            // are left as they are.
            let term = match sort {
                "Int" | "Bool" => simplified(&term).term(),
                _ => term,
            };
            if !term.starts_with('(') || literal(&term).is_some() {
                return term;
            }
            this.fresh += 1;
            let name = this.constant(&format!("round value {}", this.fresh), sort, None);
            this.extra.push(format!("(= {name} {term})"));
            if sort == "Int" {
                this.named_ints.insert(name.clone(), term);
            }
            name
        };
        match sym {
            Sym::Bool(t) => Sym::Bool(leaf(self, t, "Bool")),
            Sym::Int(t) => Sym::Int(leaf(self, t, "Int")),
            Sym::Dec(t) => Sym::Dec(leaf(self, t, "Real")),
            Sym::Text(t) => {
                let named = leaf(self, t.clone(), "Int");
                if named != t {
                    self.text_names.push(named.clone());
                }
                Sym::Text(named)
            }
            Sym::Record(value, fields) => {
                Sym::Record(value, fields.into_iter().map(|f| self.defined(f)).collect())
            }
            Sym::Option { some, value } => Sym::Option {
                some: leaf(self, some, "Bool"),
                value: Box::new(self.defined(*value)),
            },
            Sym::Choice { tag, cases } => Sym::Choice {
                tag: leaf(self, tag, "Int"),
                cases: cases.into_iter().map(|c| self.defined(c)).collect(),
            },
            // Items that are names or literals already are kept as they
            // are: a constant's list is read in every round.
            Sym::List(items) if items.iter().all(settled) => Sym::List(items),
            Sym::List(items) => Sym::List(Rc::new(
                Rc::unwrap_or_clone(items)
                    .into_iter()
                    .map(|i| self.defined(i))
                    .collect(),
            )),
            // A list made from others: its count named, and its items named
            // where they are read (`ListDef::Rounded`).
            Sym::Items(count, of) => {
                let count = leaf(self, count, "Int");
                let of = of.map(|of| match self.lists[of] {
                    ListDef::Named(..) | ListDef::Known(_) | ListDef::Rounded(_) => of,
                    _ => {
                        self.lists.push(ListDef::Rounded(of));
                        self.lists.len() - 1
                    }
                });
                Sym::Items(count, of)
            }
            other => other,
        }
    }

    /// `repeat { body }` in a command (SPEC.md §7.51): the body is read
    /// once, for some round, in which every slot the body assigns holds
    /// some valid value of its type. Only a `return` ends the rounds, so
    /// nothing follows: the statement returns on every path, in some round
    /// whose return condition held.
    fn rounds(
        &mut self,
        env: &mut Env<'p>,
        body: &[FnStmt],
        path: Option<&[String]>,
    ) -> Option<Ret> {
        let function = env.function.expect("a loop is in a command");
        let mut slots = Vec::new();
        assigned(body, &mut slots);
        slots.sort();
        slots.dedup();
        slots.retain(|s| env.lets[*s].is_some());
        for &s in &slots {
            env.lets[s] = Some(self.opaque(&function.refined.lets[s], "in the loop"));
        }
        self.block(env, body, path);
        // The round that ends the command: read again, with no
        // obligations, with values of its own. The statement returns when
        // that round's `return` is reached: what gives it is known only of
        // what follows the loop (a promise of `ensures`), never of the
        // round read above.
        for &s in &slots {
            env.lets[s] = Some(self.opaque(&function.refined.lets[s], "in the loop"));
        }
        let returned = self.block(env, body, None);
        Some(match returned {
            Some(ret) => ret,
            // A block that never returns never ends the rounds.
            None => Ret {
                cond: "false".to_string(),
                value: Sym::Bool("true".to_string()),
            },
        })
    }

    /// A marked place: what is built or called there, and with `path` the
    /// obligations it gives.
    fn at(&mut self, env: &Env, site: usize, of: &Expr, path: Option<&[String]>) -> Sym {
        let Some(facts) = path else {
            return self.eval(env, of, None);
        };
        // Here `of` becomes a refinement: its rules are proved (SPEC.md
        // §7.23.3).
        if let Some((_, refinement)) = self.refine_sites.iter().find(|(s, _)| *s == site) {
            let refinement = *refinement;
            let built = self.eval(env, of, path);
            let name = self.program.refinements[refinement].name.clone();
            for (rule, term) in self.rules(refinement, &built) {
                self.obligations.push(Obligation {
                    site,
                    goal: Goal::Invariant {
                        value: name.clone(),
                        name: rule,
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.approximate,
                });
            }
            return built;
        }
        // The rule of `toInt` (SPEC.md §7.27.2): `isInt` is true of its
        // text.
        if let Expr::ToInt(text) = of {
            let value = self.eval(env, of, path);
            let term = self.boolean(env, &Expr::IsInt(text.clone()), None);
            self.obligations.push(Obligation {
                site,
                goal: Goal::Requires {
                    function: "toInt".to_string(),
                    name: entia_check::standard::IS_NUMBER.to_string(),
                },
                path: facts.to_vec(),
                term,
                approximate: self.approximate,
            });
            return value;
        }
        // The rule of `at` (SPEC.md §7.40.2): the position is from 0 to
        // the count of the list less one.
        if let Expr::ListAt {
            of: list, position, ..
        } = of
        {
            let count = Self::count(&self.eval(env, list, path));
            let Sym::Int(position) = self.eval(env, position, path) else {
                unreachable!("an Int position");
            };
            // What the item is may not be known; whether there is one is.
            let approximate = self.approximate;
            let value = self.eval(env, of, None);
            self.obligations.push(Obligation {
                site,
                goal: Goal::Requires {
                    function: "at".to_string(),
                    name: entia_check::standard::IN_RANGE.to_string(),
                },
                path: facts.to_vec(),
                term: format!("(and (>= {position} 0) (< {position} {count}))"),
                approximate,
            });
            return value;
        }
        // The rule of `remainder` (SPEC.md §7.26.7).
        if let Expr::Remainder(_, divisor) = of {
            let value = self.eval(env, of, path);
            let Sym::Int(divisor) = self.eval(env, divisor, None) else {
                unreachable!("an Int divisor");
            };
            self.obligations.push(Obligation {
                site,
                goal: Goal::Requires {
                    function: "remainder".to_string(),
                    name: entia_check::standard::POSITIVE_DIVISOR.to_string(),
                },
                path: facts.to_vec(),
                term: format!("(> {divisor} 0)"),
                approximate: self.approximate,
            });
            return value;
        }
        if let Expr::Call { function, args } = of {
            let args: Vec<Sym> = args.iter().map(|a| self.eval(env, a, path)).collect();
            let callee = self.function(*function);
            for requires in &callee.requires {
                let inner = Env {
                    params: args.clone(),
                    lets: Vec::new(),
                    function: None,
                };
                let term = self.boolean(&inner, &requires.expr, None);
                self.obligations.push(Obligation {
                    site,
                    goal: Goal::Requires {
                        function: callee.name.clone(),
                        name: requires.name.clone(),
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.approximate,
                });
            }
            if self.stack.first() == Some(function) {
                self.self_calls.push(SelfCall {
                    site,
                    path: facts.to_vec(),
                    args: args.clone(),
                });
            }
            return self.call(*function, args);
        }
        let built = self.eval(env, of, path);
        if let Sym::Record(value, fields) = &built {
            let name = self.program.values[*value].name.clone();
            for (invariant, term) in self.invariants(*value, fields) {
                self.obligations.push(Obligation {
                    site,
                    goal: Goal::Invariant {
                        value: name.clone(),
                        name: invariant,
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.approximate,
                });
            }
        }
        built
    }

    /// The SMT-LIB script that is unsatisfiable exactly when the
    /// obligation follows from the facts.
    fn script(&self, assumed: &[String], obligation: &Obligation) -> String {
        let mut out = String::new();
        // What the compiler worked out of the texts written in the program
        // (their length, trim and number, below, or folded where they were
        // read) is taken on faith (SPEC.md §7.59.2): the script says so.
        let stated = self.uses_length || self.uses_trim || self.uses_to_int;
        if self.folded_texts || (stated && !self.texts.is_empty()) {
            let _ = writeln!(out, "{TEXTS_WORKED_OUT}");
        }
        for (name, sort) in &self.consts {
            let _ = writeln!(out, "(declare-const {name} {sort})");
        }
        for (name, arity, sort) in &self.funs {
            let ints = vec!["Int"; *arity].join(" ");
            let _ = writeln!(out, "(declare-fun {name} ({ints}) {sort})");
        }
        for (_, name) in &self.kept_lists {
            let _ = writeln!(out, "(declare-const {name} Int)");
        }
        for (name, positions, sort, term) in self.named.iter().flat_map(|n| &n.definitions) {
            let positions: Vec<String> = positions.iter().map(|p| format!("({p} Int)")).collect();
            let _ = writeln!(
                out,
                "(define-fun {name} ({}) {sort} {term})",
                positions.join(" ")
            );
        }
        for (name, sorts, sort) in &self.kept_funs {
            let _ = writeln!(out, "(declare-fun {name} ({}) {sort})", sorts.join(" "));
        }
        if self.uses_length {
            let _ = writeln!(out, "(declare-fun |length| (Int) Int)");
            let _ = writeln!(out, "{LENGTH_AT_LEAST_0}");
            for (text, code) in &self.texts {
                let n = text.chars().count();
                let _ = writeln!(out, "(assert (= (|length| {code}) {n}))");
            }
        }
        if self.uses_trim {
            let _ = writeln!(out, "(declare-fun |trim| (Int) Int)");
            let _ = writeln!(out, "{TRIM_TWICE}");
            let _ = writeln!(out, "{TRIM_SHORTER}");
            for (text, code) in &self.texts {
                let trimmed = entia_check::run::trim(text);
                match self.texts.get(&trimmed) {
                    Some(to) => {
                        let _ = writeln!(out, "(assert (= (|trim| {code}) {to}))");
                    }
                    None => {
                        let n = trimmed.chars().count();
                        let _ = writeln!(out, "(assert (distinct (|trim| {code}) {code}))");
                        let _ = writeln!(out, "(assert (= (|length| (|trim| {code})) {n}))");
                    }
                }
            }
        }
        if self.uses_to_int {
            let _ = writeln!(out, "(declare-fun |isInt| (Int) Bool)");
            let _ = writeln!(out, "(declare-fun |toInt| (Int) Int)");
            for (text, code) in &self.texts {
                match entia_check::run::to_int(text) {
                    Some(n) => {
                        let n = match n < 0 {
                            true => format!("(- {})", n.unsigned_abs()),
                            false => n.to_string(),
                        };
                        let _ = writeln!(out, "(assert (|isInt| {code}))");
                        let _ = writeln!(out, "(assert (= (|toInt| {code}) {n}))");
                    }
                    None => {
                        let _ = writeln!(out, "(assert (not (|isInt| {code})))");
                    }
                }
            }
        }
        // After every declaration: a sum's monomial may read `length`,
        // `trim` or `toInt` (and `Sums::small` defines its `P` here).
        let mut rest = String::new();
        for fact in assumed
            .iter()
            .chain(&self.extra)
            .chain(&self.definitions)
            .chain(&self.round_facts)
            .chain(&self.merged)
            .chain(&obligation.path)
        {
            let _ = writeln!(rest, "(assert {fact})");
        }
        let _ = writeln!(rest, "(assert (not {}))", obligation.term);
        self.sums.script(&rest, &mut out);
        out.push_str(&rest);
        out
    }
}

impl Unit<'_> {
    /// A function that calls itself ends (SPEC.md §7.17.4): some measure,
    /// an `Int` parameter or the difference of two, is at least 0 at
    /// every call to itself and smaller in the call.
    fn ends(
        &self,
        params: &[Sym],
        assumed: &[String],
        subject: &Subject<'_>,
        name: &str,
        out: &mut Vec<Diagnostic>,
    ) {
        let Some(first) = self.self_calls.first() else {
            return;
        };
        let ints: Vec<usize> = (0..params.len())
            .filter(|&p| matches!(params[p], Sym::Int(_)))
            .collect();
        let int = |syms: &[Sym], p: usize| match &syms[p] {
            Sym::Int(term) => term.clone(),
            other => unreachable!("an Int parameter is {other:?}"),
        };
        // A parameter `p`, or the difference `q - p` of two.
        let mut measures: Vec<(usize, Option<usize>)> = ints.iter().map(|&p| (p, None)).collect();
        for &p in &ints {
            measures.extend(ints.iter().filter(|&&q| q != p).map(|&q| (p, Some(q))));
        }
        let measure = |&(p, q): &(usize, Option<usize>), syms: &[Sym]| match q {
            None => int(syms, p),
            Some(q) => format!("(- {} {})", int(syms, q), int(syms, p)),
        };
        let mut scripts = Vec::new();
        let proved = measures.iter().any(|m| {
            scripts.clear();
            self.self_calls.iter().all(|call| {
                let before = measure(m, params);
                let obligation = Obligation {
                    site: call.site,
                    goal: Goal::Requires {
                        function: String::new(),
                        name: String::new(),
                    },
                    path: call.path.clone(),
                    term: format!(
                        "(and (>= {before} 0) (< {} {before}))",
                        measure(m, &call.args)
                    ),
                    approximate: true,
                };
                let script = self.script(assumed, &obligation);
                match solve(&script) {
                    Answer::Proved(_, proved) => {
                        scripts.push((call.site, proved.unwrap_or(script)));
                        true
                    }
                    _ => false,
                }
            })
        });
        if proved {
            let what = format!("that {} always ends", function_text(name));
            for (site, script) in &scripts {
                certify::record(subject.path, subject.sites[*site], &what, None, script);
            }
        }
        if !proved {
            out.push(Diagnostic::new(
                Code::MayNotEnd,
                subject.path,
                subject.sites[first.site],
                format!(
                    "cannot prove that {} always ends: for the calls to itself, no \
                     `Int` parameter (or difference of two) is shown to be at least 0 and to \
                     get smaller in the call",
                    function_text(name)
                ),
            ));
        }
    }
}

/// What the solver said about one script.
enum Answer {
    /// Proved, with the part of the budget it used, and the script that
    /// was proved when it is not the one asked: what Lean re-checks
    /// (SPEC.md §7.48).
    Proved(u32, Option<String>),
    /// Not valid: the model, as Z3 prints it.
    Broken(String),
    Unknown,
}

/// The resource limit of one proof: the same on every machine.
const BUDGET: u32 = 5_000_000;

/// A backstop in milliseconds for the few procedures of Z3 that do not
/// stop at `BUDGET` (its nonlinear arithmetic, `nlsat`): a proof that takes
/// longer is not known (`E0311`). Far above what any proof within `BUDGET`
/// takes, so a result does not depend on the machine.
pub(crate) const TIMEOUT_MS: u32 = 20_000;

/// The limits of one check: `BUDGET` and the backstop `TIMEOUT_MS`.
pub(crate) fn limits() -> z3::Params {
    limits_of(BUDGET)
}

/// The limits of one check with `budget` steps.
fn limits_of(budget: u32) -> z3::Params {
    let mut params = z3::Params::new();
    params.set_u32("rlimit", budget);
    params.set_u32("timeout", TIMEOUT_MS);
    // Z3 would catch Ctrl+C itself while it solves, give up that one
    // check and let the proofs go on: Ctrl+C stops the tool instead.
    params.set_bool("ctrl_c", false);
    params
}

fn solve(script: &str) -> Answer {
    solve_sums(script, &sums::Sums::default())
}

/// Solves a script that has the sums `sums` in it. A model is an example
/// only when its sums are those of a list (SPEC.md §7.46.4): when there are
/// sums, the script is solved again with the numbers they are taken to kept
/// small and every step of every sum between them stated; a model of that
/// is one.
fn solve_sums(script: &str, sums: &sums::Sums) -> Answer {
    // Each check gets a context of its own, so what Z3 did for earlier
    // checks (its terms, their order) cannot change this answer: a proof
    // gives the same answer whatever else the program holds.
    z3::with_z3_config(&z3::Config::new(), || solve_sums_alone(script, sums))
}

/// Looks for a proof of a lemma only, with a tenth of the budget: first
/// without the first rounds of the sums (SPEC.md §7.46.8), then with them.
fn solve_lemma(script: &str, sums: &sums::Sums) -> Answer {
    z3::with_z3_config(&z3::Config::new(), || {
        if let answer @ Answer::Proved(..) = solve_sums_once(script, sums, false) {
            return answer;
        }
        if let Some(more) = sums.with_firsts_only(script)
            && let Answer::Proved(used, proved) = solve_sums_once(&more, sums, false)
        {
            return Answer::Proved(used, Some(proved.unwrap_or(more)));
        }
        match sums.with_firsts(script) {
            Some(more) => match solve_sums_once(&more, sums, false) {
                Answer::Proved(used, proved) => Answer::Proved(used, Some(proved.unwrap_or(more))),
                answer => answer,
            },
            None => Answer::Unknown,
        }
    })
}

fn solve_sums_alone(script: &str, sums: &sums::Sums) -> Answer {
    // With the first round of each sum for the positions the goal's rules
    // read (SPEC.md §7.46.8) only when it is not proved without them: a
    // proof is not given more to read than it needs. Without them, only
    // a proof is looked for (examples are looked for with them).
    let Some(more) = sums.with_firsts(script) else {
        return solve_sums_once(script, sums, true);
    };
    if let answer @ Answer::Proved(..) = solve_sums_once(script, sums, false) {
        return answer;
    }
    // The first rounds alone, then also two rounds that count (SPEC.md
    // §7.46.9), each only when the proof needs it.
    if let Some(only) = sums.with_firsts_only(script)
        && only != more
        && let Answer::Proved(used, proved) = solve_sums_once(&only, sums, false)
    {
        return Answer::Proved(used, Some(proved.unwrap_or(only)));
    }
    match solve_sums_once(&more, sums, true) {
        Answer::Proved(used, proved) => Answer::Proved(used, Some(proved.unwrap_or(more))),
        answer => answer,
    }
}

fn solve_sums_once(script: &str, sums: &sums::Sums, examples: bool) -> Answer {
    // The rules of `length` and `trim` for all texts first stated for the
    // texts the script names only (SPEC.md §7.23.8): quick, and a model of
    // that is an example. What that leaves open is asked with the rules
    // for all texts.
    if let Some(ground) = grounded(script) {
        match solve_script(&ground, sums, examples) {
            Answer::Unknown => {}
            Answer::Proved(used, _) => return Answer::Proved(used, Some(ground)),
            answer => return answer,
        }
    }
    solve_script(script, sums, examples)
}

/// A fact the proofs assume about an intrinsic for every value (SPEC.md
/// §7.59.2): stated in every script that reads the intrinsic, and taken
/// on faith by a build until `lean` names the theorem of `proofs/` that
/// proves it. A test has Lean check that each theorem named is there and
/// proved without `sorry` (`tests/facts.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fact {
    /// The function of the scripts it is about, as they declare it
    /// (`|length|`).
    pub about: &'static str,
    /// What it says, in plain words.
    pub says: &'static str,
    /// The assertion the scripts have.
    pub smt: &'static str,
    /// The Lean theorem that proves it, by its full name.
    pub lean: Option<&'static str>,
}

/// Every fact the proofs assume about an intrinsic; the scripts state no
/// other fact for all values (`grounded` reads these).
pub const FACTS: [Fact; 3] = [
    Fact {
        about: "|length|",
        says: "a text's length is never negative",
        smt: LENGTH_AT_LEAST_0,
        lean: Some("Entia.Text.length_nonneg"),
    },
    Fact {
        about: "|trim|",
        says: "trimming a text twice is trimming it once",
        smt: TRIM_TWICE,
        lean: Some("Entia.Text.trim_trim"),
    },
    Fact {
        about: "|trim|",
        says: "a text is its own trim, or its trim is shorter",
        smt: TRIM_SHORTER,
        lean: Some("Entia.Text.trim_shorter"),
    },
];

/// The facts that proofs whose scripts are `scripts` assumed: those about
/// a function a script declares.
pub fn facts_assumed<'s>(scripts: impl IntoIterator<Item = &'s str>) -> Vec<&'static Fact> {
    let declared: Vec<&str> = scripts.into_iter().collect();
    FACTS
        .iter()
        .filter(|fact| {
            let declaration = format!("(declare-fun {} ", fact.about);
            declared.iter().any(|script| script.contains(&declaration))
        })
        .collect()
}

/// The first line of a script that relies on what the compiler worked out
/// of texts written in the program: their length, their trim, whether
/// they say a whole number and which (SPEC.md §7.59.2). Not a fact for all
/// values: the compiler computes these, as the runtime does, and Lean does
/// not check them, also with `--certify`.
pub const TEXTS_WORKED_OUT: &str =
    "; the compiler worked out length, trim and number of texts written in the program";

/// Whether the proof whose script is `script` relied on what the compiler
/// worked out of texts written in the program.
pub fn texts_worked_out(script: &str) -> bool {
    script.lines().any(|line| line == TEXTS_WORKED_OUT)
}

/// `length` is at least 0 (SPEC.md §7.23.7).
const LENGTH_AT_LEAST_0: &str = "(assert (forall ((t Int)) (>= (|length| t) 0)))";

/// Trimming twice is trimming once (SPEC.md §7.23.8).
const TRIM_TWICE: &str = "(assert (forall ((t Int)) (! (= (|trim| (|trim| t)) (|trim| t)) \
                          :pattern ((|trim| (|trim| t))))))";

/// Trimming only takes characters away: a text is its own trim or longer
/// than it (SPEC.md §7.23.8).
const TRIM_SHORTER: &str = "(assert (forall ((t Int)) (! (and (<= (|length| (|trim| t)) \
                            (|length| t)) (or (= (|trim| t) t) (< (|length| (|trim| t)) \
                            (|length| t)))) :pattern ((|trim| t)))))";

/// The arguments of the calls of the function `name` (as `|name|`) in
/// `text`, each once, in the order they first appear.
fn call_args(text: &str, name: &str, out: &mut Vec<String>) {
    let head = format!("({name} ");
    let bytes = text.as_bytes();
    let mut bar = false;
    let mut i = 0;
    while i < bytes.len() {
        if !bar && text[i..].starts_with(&head) {
            let start = i + head.len();
            let (mut depth, mut inner_bar, mut end) = (0usize, false, None);
            for (j, c) in text[start..].char_indices() {
                match c {
                    '|' => inner_bar = !inner_bar,
                    '(' if !inner_bar => depth += 1,
                    ')' if !inner_bar && depth == 0 => {
                        end = Some(start + j);
                        break;
                    }
                    ')' if !inner_bar => depth -= 1,
                    _ => {}
                }
            }
            if let Some(end) = end {
                let arg = text[start..end].trim().to_string();
                if !out.contains(&arg) {
                    out.push(arg);
                }
            }
            // On past the opening `(`; the name's own bars toggle below.
        } else if bytes[i] == b'|' {
            bar = !bar;
        }
        i += 1;
    }
}

/// `script` with its rules of `length` and `trim` for all texts replaced
/// by those rules for each text it names (SPEC.md §7.23.8), or `None` when
/// there is nothing to replace or the script has quantifiers of its own
/// (whose texts are not named).
///
/// What that proves follows from the rules for all texts, as each of these
/// is one of them. And a model of it is one of the rules for all texts
/// too, so it is an example: where a named text `x` is trimmed, the rules
/// hold for `x` by its own instances; a text written in the program keeps
/// its stated trim and length, which are true of the real text, so the
/// rules hold for it without instances; every other text is its own trim,
/// for which both rules hold, and has the length the model gives it, or 0
/// (`ground_model_extends` in `proofs/Entia/Text/Trim.lean`, with the texts
/// written in the program among `trimmed` and `measured`).
fn grounded(script: &str) -> Option<String> {
    let rules = FACTS.map(|fact| fact.smt);
    let lines: Vec<&str> = script.lines().collect();
    if !lines.iter().any(|l| rules.contains(l)) {
        return None;
    }
    let rest: Vec<&str> = lines
        .iter()
        .copied()
        .filter(|l| !rules.contains(l))
        .collect();
    let body = rest.join("\n");
    if body.contains("forall") || body.contains("exists") {
        return None;
    }
    // A text written in the program whose trim (a text written in the
    // program too) and length the script states needs no instance: what
    // the script states of it is true of the text, so the rules hold.
    let number = |t: &str| t.parse::<i128>().is_ok();
    let stated = |name: &str| -> Vec<String> {
        let head = format!("(assert (= ({name} ");
        rest.iter()
            .filter_map(|l| l.strip_prefix(head.as_str())?.strip_suffix("))"))
            .filter_map(|l| l.split_once(") "))
            .filter(|(x, y)| number(x) && number(y))
            .map(|(x, _)| x.to_string())
            .collect()
    };
    let (trim_stated, length_stated) = (stated("|trim|"), stated("|length|"));
    let trims = lines.contains(&TRIM_TWICE);
    let mut trimmed = Vec::new();
    if trims {
        call_args(&body, "|trim|", &mut trimmed);
    }
    trimmed.retain(|x| !trim_stated.contains(x));
    let mut measured = Vec::new();
    call_args(&body, "|length|", &mut measured);
    measured.retain(|x| !length_stated.contains(x));
    for x in &trimmed {
        for t in [x.clone(), format!("(|trim| {x})")] {
            if !measured.contains(&t) && !length_stated.contains(&t) {
                measured.push(t);
            }
        }
    }
    // The instances come after every declaration, at the end.
    let mut out = String::new();
    for line in &rest {
        let _ = writeln!(out, "{line}");
    }
    if lines.contains(&LENGTH_AT_LEAST_0) {
        for x in &measured {
            let _ = writeln!(out, "(assert (>= (|length| {x}) 0))");
        }
    }
    for x in &trimmed {
        let _ = writeln!(out, "(assert (= (|trim| (|trim| {x})) (|trim| {x})))");
        let _ = writeln!(
            out,
            "(assert (and (<= (|length| (|trim| {x})) (|length| {x})) (or (= (|trim| {x}) {x}) \
             (< (|length| (|trim| {x})) (|length| {x})))))"
        );
    }
    Some(out)
}

fn solve_script(script: &str, sums: &sums::Sums, examples: bool) -> Answer {
    let full = script.to_string();
    let solver = z3::Solver::new();
    // Looking only for a proof that may also be found with more facts: a
    // tenth of the budget (that check comes after).
    let params = match examples {
        true => limits(),
        false => limits_of(BUDGET / 10),
    };
    if solver.set_params(&params).is_err() || solver.load_smtlib2(full.clone()).is_err() {
        return Answer::Unknown;
    }
    // Z3 counts its steps for the whole context, so what one proof took
    // is the count after its check less the count before it.
    let before = steps(&solver);
    match solver.check() {
        z3::SatResult::Unsat => return Answer::Proved(steps(&solver).saturating_sub(before), None),
        // An example may be found where the rounds of loops are written
        // more simply (`count`, not `count - 1 - 0 + 1`); the script means
        // the same, so its model is an example. Only looked for here: the
        // proofs keep the form the Lean re-check reads.
        z3::SatResult::Unknown => {
            return match sums::simple_rounds(&full) {
                Some(simple) if examples && sums.prefixes.is_empty() => {
                    let solver = z3::Solver::new();
                    if solver.set_params(&params).is_err() || solver.load_smtlib2(simple).is_err() {
                        return Answer::Unknown;
                    }
                    match (solver.check(), solver.get_model()) {
                        (z3::SatResult::Sat, Some(model)) => Answer::Broken(model.to_string()),
                        _ => Answer::Unknown,
                    }
                }
                _ => Answer::Unknown,
            };
        }
        z3::SatResult::Sat if sums.prefixes.is_empty() => {
            return match solver.get_model() {
                Some(model) => Answer::Broken(model.to_string()),
                None => Answer::Unknown,
            };
        }
        z3::SatResult::Sat if !examples => return Answer::Unknown,
        z3::SatResult::Sat => {}
    }
    for limit in sums::SMALL {
        let small = sums.small(&full, limit);
        let solver = z3::Solver::new();
        if solver.set_params(&params).is_err() || solver.load_smtlib2(small).is_err() {
            return Answer::Unknown;
        }
        if let z3::SatResult::Sat = solver.check() {
            return match solver.get_model() {
                Some(model) => Answer::Broken(model.to_string()),
                None => Answer::Unknown,
            };
        }
    }
    Answer::Unknown
}

/// Z3's count of the steps it has taken (its `rlimit count`).
fn steps(solver: &z3::Solver) -> u32 {
    match solver.get_statistics().value("rlimit count") {
        Some(z3::StatisticsValue::UInt(n)) => n,
        Some(z3::StatisticsValue::Double(n)) => n as u32,
        None => 0,
    }
}

/// A proof that used more than half of its budget may stop being found
/// after a small change elsewhere (SPEC.md §7.44.8, `W0310`).
fn fragile(used: u32) -> bool {
    used > BUDGET / 2
}

/// The warning for a proof close to its budget, with the rule it is about.
fn fragile_warning(path: &str, span: Span, used: u32, rule: Rule) -> Diagnostic {
    Diagnostic::new(
        Code::FragileProof,
        path,
        span,
        format!(
            "the {} `{}` of `{}` is proved, but the proof took {used} of the {BUDGET} steps it may \
             take, so a small change elsewhere may make it unprovable; state what it \
             needs as an invariant or a `requires` rule of its own",
            rule.kind, rule.name, rule.of
        ),
    )
    .with_rule(rule, Vec::new())
}

/// The value the model gives a constant: Z3 prints `name -> value` lines.
fn model_value<'m>(model: &'m str, constant: &str) -> Option<&'m str> {
    let name = constant.trim_matches('|');
    model
        .lines()
        .find_map(|line| line.trim().strip_prefix(name)?.strip_prefix(" -> "))
        .map(str::trim)
}

/// A model value as Entia writes it: `(- 5)` is `-5`, `(/ 1.0 2.0)` is
/// `0.5`, `2.0` is `2.0`.
fn shown_value(value: &str) -> String {
    let flat: String = value.split_whitespace().collect::<Vec<_>>().join(" ");
    if let Some(inner) = flat.strip_prefix("(- ").and_then(|v| v.strip_suffix(')')) {
        return format!("-{}", shown_value(inner));
    }
    if let Some(inner) = flat.strip_prefix("(/ ").and_then(|v| v.strip_suffix(')'))
        && let Some((n, d)) = inner.split_once(' ')
        && let (Ok(n), Ok(d)) = (n.parse::<f64>(), d.parse::<f64>())
        && d != 0.0
    {
        return format!("{}", n / d);
    }
    flat
}

impl Unit<'_> {
    /// The parameters of a model, as `name = value`, at most
    /// `MOST_SHOWN`.
    fn example(&self, model: &str) -> Vec<ExampleValue> {
        self.example_up_to(model, MOST_SHOWN)
    }

    /// The parameters of a model, as `name = value`, at most `limit`.
    fn example_up_to(&self, model: &str, limit: usize) -> Vec<ExampleValue> {
        let mut parts = Vec::new();
        for (constant, name) in &self.shown {
            let Some(value) = model_value(model, constant) else {
                continue;
            };
            let sort = self
                .consts
                .iter()
                .find(|(c, _)| c == constant)
                .map_or("Int", |(_, s)| s);
            let text = self.texts.iter().find(|(_, id)| id.to_string() == value);
            // A function kept in a field is named (SPEC.md §7.50.6).
            let kept = self
                .kept_tags
                .iter()
                .find(|(tag, _)| tag == constant)
                .and_then(|(_, names)| names.get(value.trim().parse::<usize>().ok()?));
            let state = self
                .state_tags
                .iter()
                .find(|(tag, _)| tag == constant)
                .and_then(|(_, names)| names.get(value.trim().parse::<usize>().ok()?));
            if let Some(state) = state {
                parts.push(ExampleValue {
                    name: name.clone(),
                    value: state.clone(),
                });
                if parts.len() == limit {
                    break;
                }
                continue;
            }
            if let Some(function) = kept {
                parts.push(ExampleValue {
                    name: name.clone(),
                    value: format!("the function `{function}`"),
                });
                if parts.len() == limit {
                    break;
                }
                continue;
            }
            let value = match (sort, name.ends_with(" is set")) {
                (_, true) => value.to_string(),
                ("Int", false) if self.is_text(constant) => match text {
                    Some((text, _)) => format!("\"{text}\""),
                    None => format!("\"text {}\"", shown_value(value)),
                },
                _ => shown_value(value),
            };
            parts.push(ExampleValue {
                name: name.clone(),
                value,
            });
            if parts.len() == limit {
                break;
            }
        }
        parts
    }

    /// An example of a goal about the entities of owned lists that can be
    /// false (SPEC.md §7.45.5): the goal is asked again of the entity at a
    /// position of each list on the way, so that a model says which
    /// entity breaks the rule. Shown are the aggregate and the arguments,
    /// the entity before the action, and of the entities around it what
    /// the goal reads; of more than six values, those the goal reads
    /// first, then the entity's. With the names among them that are a state. `None` when that
    /// gives no model.
    fn entity_example(
        &mut self,
        env: &Env<'_>,
        at: &EntityGoal<'_>,
        assumed: &[String],
        ok: &str,
    ) -> Option<(Vec<String>, Vec<ExampleValue>)> {
        let mut assumed = assumed.to_vec();
        // The entity at a position of the list, before and after.
        let mut field = at.aggregate.lists[at.path[0]];
        let Some(Sym::Aggregate(fields)) = env.params.first() else {
            unreachable!("the aggregate before the step is the first parameter")
        };
        let mut name = at.aggregate.fields[field].name.clone();
        let mut ty = at.aggregate.fields[field].ty.clone();
        let mut before = fields[field].clone();
        let mut after = at.after.clone();
        let mut around = Vec::new();
        for (depth, list) in at.path.iter().skip(1).map(Some).chain([None]).enumerate() {
            let Ty::List(element) = &ty else {
                unreachable!("an owned list is {ty:?}")
            };
            let position = format!("position {depth}");
            let position = self.constant(&position, "Int", None);
            let count = Self::count(&after);
            assumed.push(format!("(and (<= 0 {position}) (< {position} {count}))"));
            let (was, is) = (self.by_position(&before)?, self.by_position(&after)?);
            let was = self.item_at(was, element, &position);
            let is = self.item_at(is, element, &position);
            let (Sym::Entity { entity, fields, .. }, Sym::Entity { fields: made, .. }) =
                (&was, &is)
            else {
                unreachable!("an item of an owned list is {was:?}")
            };
            let Some(list) = list else {
                let term = self.entity_rule_on(at.rules, at.rule, &is);
                around.push((name, was, true));
                let goal = format!("(=> {ok} {term})");
                return self.entity_model(at, assumed, goal, around);
            };
            let decl = &self.program.entities[*entity];
            field = owned_fields(decl)[*list];
            before = fields[field].clone();
            after = made[field].clone();
            ty = decl.fields[field].ty.clone();
            let inner = format!("{name}.{}", decl.fields[field].name);
            around.push((name, was, false));
            name = inner;
        }
        unreachable!("the path ends at an entity")
    }

    /// The values of a model of the assumptions where `goal` is false,
    /// with those of the entities `around`: the names of the lists to
    /// each, what it is, and whether it is the one the goal is about.
    fn entity_model(
        &mut self,
        at: &EntityGoal<'_>,
        mut assumed: Vec<String>,
        goal: String,
        around: Vec<(String, Sym, bool)>,
    ) -> Option<(Vec<String>, Vec<ExampleValue>)> {
        // The constants the goal reads.
        let mut read: Vec<String> = names_in(&goal).into_iter().map(String::from).collect();
        let own_from = self.shown.len();
        for (list, item, own) in around {
            let Sym::Entity {
                entity,
                fields,
                tags,
            } = item
            else {
                unreachable!("an item of an owned list is an entity")
            };
            let decl = &self.program.entities[entity];
            let owned = owned_fields(decl);
            let parts = decl
                .fields
                .iter()
                .zip(fields)
                .enumerate()
                .filter(|(k, _)| *k != decl.key && !owned.contains(k))
                .map(|(_, (f, sym))| (&f.name, sym, None))
                .chain(
                    decl.dims
                        .iter()
                        .zip(tags)
                        .map(|(d, tag)| (&d.name, Sym::Int(tag), Some(d))),
                );
            for (part, sym, dim) in parts {
                let (consts, facts) = (self.shown.len(), assumed.len());
                self.probe(&sym, &format!("{list}.{part}"), &mut assumed);
                // Each is `(= constant term)`.
                let reads = assumed[facts..].iter().any(|fact| {
                    fact.split_once("| ")
                        .and_then(|(_, term)| term.strip_suffix(')'))
                        .is_some_and(|term| goal.contains(term))
                });
                if !own && !reads {
                    self.shown.truncate(consts);
                    continue;
                }
                if reads {
                    read.extend(self.shown[consts..].iter().map(|(c, _)| c.clone()));
                }
                if let (Some(dim), Some((tag, _))) = (dim, self.shown.last()) {
                    let names = dim.states.iter().map(|s| s.name.clone()).collect();
                    self.state_tags.push((tag.clone(), names));
                }
            }
        }
        let obligation = Obligation {
            site: 0,
            goal: Goal::Invariant {
                value: at.aggregate.name.clone(),
                name: at.rules[at.rule].name.clone(),
            },
            path: Vec::new(),
            term: goal,
            approximate: false,
        };
        let script = self.script(&assumed, &obligation);
        let Answer::Broken(model) = solve_sums(&script, &self.sums) else {
            return None;
        };
        // An owned list is not shown. Those the goal reads come first, then
        // the entity's, all in the order they are shown.
        let entity = self.shown[own_from..].to_vec();
        self.shown
            .retain(|(c, _)| !at.counts.contains(c) && model_value(&model, c).is_some());
        let mut order: Vec<usize> = (0..self.shown.len()).collect();
        order.sort_by_key(|k| {
            let shown = &self.shown[*k];
            (!read.contains(&shown.0), !entity.contains(shown))
        });
        order.truncate(MOST_SHOWN);
        let mut k = 0;
        self.shown.retain(|_| {
            k += 1;
            order.contains(&(k - 1))
        });
        let states = self
            .shown
            .iter()
            .filter(|(c, _)| self.state_tags.iter().any(|(tag, _)| tag == c))
            .map(|(_, name)| name.clone())
            .collect();
        Some((states, self.example(&model)))
    }

    fn is_text(&self, constant: &str) -> bool {
        self.text_names.iter().any(|c| c == constant)
    }
}

/// How many values an example shows at most.
const MOST_SHOWN: usize = 6;

/// A goal about the entities of an owned list of `aggregate` at any depth
/// (SPEC.md §7.45.3): the path of the lists to them, the list of the
/// aggregate after the action, and the rule each keeps.
struct EntityGoal<'g> {
    aggregate: &'g entia_check::run::Aggregate,
    path: &'g [usize],
    /// How many entities each owned list of the aggregate has before the
    /// action.
    counts: Vec<String>,
    after: Sym,
    rules: &'g [entia_check::run::DataInvariant],
    rule: usize,
}

/// The fields of an entity that hold its owned lists.
fn owned_fields(decl: &entia_check::core::EntityDecl) -> Vec<usize> {
    let owned = |ty: &Ty| matches!(ty, Ty::List(of) if matches!(of.as_ref(), Ty::EntityRef(_)));
    (0..decl.fields.len())
        .filter(|&k| owned(&decl.fields[k].ty))
        .collect()
}

/// One function or invariant to prove: its file, the places of its marks,
/// its parameters (name and type), what is assumed, and its expressions.
struct Subject<'p> {
    path: &'p str,
    sites: &'p [Span],
    params: Vec<(&'p str, &'p Ty)>,
    requires: &'p [Requires],
    refine_sites: &'p [(usize, usize)],
    body: Body<'p>,
}

enum Body<'p> {
    /// An invariant.
    Expr(&'p Expr),
    /// The function with this index.
    Function(usize),
    /// The command with this index (SPEC.md §7.26.4).
    Command(usize),
    /// The data of a change action (SPEC.md §7.12.11).
    Action(&'p Function),
    /// A rule that is itself to be proved, at this site: an operator
    /// agrees with the one written for a shape (SPEC.md §7.24.4).
    Agrees {
        expr: &'p Expr,
        site: usize,
        function: &'p str,
        shape: &'p str,
    },
}

fn prove_subject(program: &Program, subject: &Subject<'_>, out: &mut Vec<Diagnostic>) {
    let mut unit = Unit::new(program, subject.refine_sites);
    let params: Vec<Sym> = subject
        .params
        .iter()
        .map(|(name, ty)| unit.any(ty, name, true))
        .collect();
    // Values are always valid, and `requires` holds inside the function
    // (SPEC.md §7.19.4).
    let mut assumed = Vec::new();
    for (param, (_, ty)) in params.iter().zip(&subject.params) {
        unit.valid(ty, param, &mut assumed);
    }
    let mut env = Env {
        params,
        lets: match subject.body {
            Body::Expr(_) | Body::Agrees { .. } => Vec::new(),
            Body::Function(k) => vec![None; program.functions[k].let_types.len()],
            Body::Command(k) => vec![None; program.commands[k].let_types.len()],
            Body::Action(function) => vec![None; function.let_types.len()],
        },
        function: match subject.body {
            Body::Expr(_) | Body::Agrees { .. } => None,
            Body::Function(k) => Some(&program.functions[k]),
            Body::Command(k) => Some(&program.commands[k]),
            Body::Action(function) => Some(function),
        },
    };
    // What `requires` itself builds or calls is proved without it.
    let about_parameters = assumed.len();
    for requires in subject.requires {
        let term = unit.boolean(&env, &requires.expr, Some(&[]));
        assumed.push(term);
    }
    let in_requires = unit.obligations.len();
    match subject.body {
        Body::Expr(body) => {
            unit.eval(&env, body, Some(&[]));
        }
        Body::Agrees {
            expr,
            site,
            function,
            shape,
        } => {
            let term = unit.boolean(&env, expr, Some(&[]));
            unit.obligations.push(Obligation {
                site,
                goal: Goal::Agrees {
                    function: function.to_string(),
                    shape: shape.to_string(),
                },
                path: Vec::new(),
                term,
                approximate: unit.approximate,
            });
        }
        Body::Function(k) => {
            unit.stack.push(k);
            let function = &program.functions[k];
            let returned = unit.block(&mut env, &function.body, Some(&[]));
            // What it promises holds of what it returns (SPEC.md §7.43.3).
            if let (Some(returned), false) = (returned, function.refined.ensures.is_empty()) {
                let mut params = env.params.clone();
                params.push(returned.value);
                let inner = Env {
                    params,
                    lets: Vec::new(),
                    function: None,
                };
                for rule in &function.refined.ensures {
                    let term = unit.boolean(&inner, &rule.expr, Some(&[]));
                    unit.obligations.push(Obligation {
                        site: rule.site,
                        goal: Goal::Ensures {
                            function: function.name.clone(),
                            name: rule.name.clone(),
                        },
                        path: Vec::new(),
                        term,
                        approximate: unit.approximate,
                    });
                }
            }
            unit.ends(
                &env.params,
                &assumed,
                subject,
                &program.functions[k].name,
                out,
            );
        }
        Body::Command(k) => {
            let command = &program.commands[k];
            let returned = unit.block(&mut env, &command.body, Some(&[]));
            // What a command that gives a value promises of it (SPEC.md
            // §7.52.2), as for a function.
            if let (Some(returned), false) = (returned, command.refined.ensures.is_empty()) {
                let mut params = env.params.clone();
                params.push(returned.value);
                let inner = Env {
                    params,
                    lets: Vec::new(),
                    function: None,
                };
                // A `return` inside a `repeat` is reached where its
                // round's condition held (SPEC.md §7.51.3).
                let path = match returned.cond.as_str() {
                    "true" => Vec::new(),
                    cond => vec![cond.to_string()],
                };
                for rule in &command.refined.ensures {
                    let term = unit.boolean(&inner, &rule.expr, Some(&[]));
                    unit.obligations.push(Obligation {
                        site: rule.site,
                        goal: Goal::Ensures {
                            function: command.name.clone(),
                            name: rule.name.clone(),
                        },
                        path: path.clone(),
                        term,
                        approximate: unit.approximate,
                    });
                }
            }
        }
        Body::Action(function) => {
            unit.block(&mut env, &function.body, Some(&[]));
        }
    }

    // What lists loops over the same rounds have in common, from what
    // holds of the parameters (SPEC.md §7.46.9).
    if let (false, Some(span)) = (unit.merges.is_empty(), subject.sites.first()) {
        unit.settle_merges(&assumed[..about_parameters], subject.path, *span);
    }
    for (index, obligation) in unit.obligations.iter().enumerate() {
        let assumed = match index < in_requires {
            true => &assumed[..about_parameters],
            false => &assumed[..],
        };
        let script = unit.script(assumed, obligation);
        let what = match &obligation.goal {
            Goal::Invariant { value, name } => {
                format!("the invariant `{name}` of `{value}`")
            }
            Goal::Requires { function, name } => {
                format!("the rule `{name}` of {}", function_text(function))
            }
            Goal::Ensures { function, name } => {
                format!("the promise `{name}` of {}", function_text(function))
            }
            Goal::Loop {
                function,
                name,
                first: true,
            } => format!(
                "before the first round, the invariant `{name}` of the loop in {}",
                function_text(function)
            ),
            Goal::Loop {
                function,
                name,
                first: false,
            } => format!(
                "after a round, the invariant `{name}` of the loop in {}",
                function_text(function)
            ),
            Goal::Agrees { function, shape } => format!(
                "{} gives what the standard library gives for every `{shape}`",
                function_text(function)
            ),
        };
        let rule = match &obligation.goal {
            Goal::Invariant { value, name } => Rule {
                kind: "invariant",
                name: name.clone(),
                of: value.clone(),
            },
            Goal::Requires { function, name } => Rule {
                kind: "requires",
                name: name.clone(),
                of: declared_name(function).to_string(),
            },
            Goal::Ensures { function, name } => Rule {
                kind: "ensures",
                name: name.clone(),
                of: declared_name(function).to_string(),
            },
            Goal::Loop { function, name, .. } => Rule {
                kind: "loop-invariant",
                name: name.clone(),
                of: declared_name(function).to_string(),
            },
            Goal::Agrees { function, shape } => Rule {
                kind: "agrees",
                name: shape.clone(),
                of: declared_name(function).to_string(),
            },
        };
        let agrees = matches!(obligation.goal, Goal::Agrees { .. });
        let ensures = matches!(obligation.goal, Goal::Ensures { .. });
        let span = subject.sites[obligation.site];
        // Where some facts are about loops the goal does not read, a
        // proof is first looked for quickly (a tenth of the budget) with
        // every fact, then with only the facts about what the goal reads:
        // a solver given every fact may spend its whole budget on what the
        // proof does not need (SPEC.md §7.46.9).
        let early = match unit.focused(&script, 0).is_some()
            || unit.focused(&script, usize::MAX).is_some()
        {
            false => None,
            true => match solve_lemma(&script, &unit.sums) {
                Answer::Proved(used, proved) => {
                    Some(Some((used, proved.unwrap_or(script.clone()))))
                }
                Answer::Broken(_) => None,
                Answer::Unknown => Some(unit.prove_focused(&script)),
            },
        };
        let answer = match early {
            Some(Some((used, proved))) if !fragile(used) => {
                certify::record(subject.path, span, &what, Some(&rule), &proved);
                Answer::Proved(used, None)
            }
            _ => match solve_sums(&script, &unit.sums) {
                // Not known with every fact: each part of the goal on its own,
                // with the facts about what it reads (SPEC.md §7.46.9); those
                // with only the facts it reads were tried above when `early`.
                Answer::Unknown => match unit.prove_parts_after(&script, 2, early.clone()) {
                    Some((used, scripts)) => {
                        for script in &scripts {
                            certify::record(subject.path, span, &what, Some(&rule), script);
                        }
                        Answer::Proved(used, Some(String::new()))
                    }
                    None => Answer::Unknown,
                },
                Answer::Proved(used, proved) => match fragile(used) {
                    // Near the budget: the parts may be proved with room to
                    // spare, so a small change elsewhere does not break it.
                    true if let Some((parts, scripts)) = unit.prove_parts(&script, 2)
                        && !fragile(parts) =>
                    {
                        for script in &scripts {
                            certify::record(subject.path, span, &what, Some(&rule), script);
                        }
                        Answer::Proved(parts, None)
                    }
                    _ => {
                        let script = proved.unwrap_or_else(|| script.clone());
                        certify::record(subject.path, span, &what, Some(&rule), &script);
                        Answer::Proved(used, None)
                    }
                },
                answer => answer,
            },
        };
        match answer {
            Answer::Proved(used, _) => {
                if fragile(used) {
                    out.push(fragile_warning(subject.path, span, used, rule));
                }
            }
            Answer::Broken(model)
                if !obligation.approximate && !unit.kept_called && !unit.lists_compared =>
            {
                let values = unit.example(&model);
                let example = values
                    .iter()
                    .map(|v| format!("{} = {}", v.name, v.value))
                    .collect::<Vec<_>>()
                    .join(", ");
                let message = match (agrees, example.is_empty()) {
                    (true, true) => what.replacen(" gives ", " does not give ", 1),
                    (true, false) => format!(
                        "{} when {example}",
                        what.replacen(" gives ", " does not give ", 1)
                    ),
                    (false, true) if ensures => {
                        format!("{what} does not hold of what the function returns")
                    }
                    (false, false) if ensures => {
                        format!("{what} does not hold of what the function returns when {example}")
                    }
                    (false, true) => format!("{what} does not hold here"),
                    (false, false) => format!("{what} does not hold here when {example}"),
                };
                let mut diagnostic = Diagnostic::new(Code::RuleBroken, subject.path, span, message);
                if !example.is_empty() {
                    diagnostic = diagnostic.with_found(example);
                }
                out.push(diagnostic.with_rule(rule, values));
            }
            Answer::Broken(_) | Answer::Unknown if agrees => out.push(
                Diagnostic::new(
                    Code::CannotProve,
                    subject.path,
                    span,
                    format!(
                        "cannot prove that {what}; an operator that is also written once \
                         for a shape must give the same"
                    ),
                )
                .with_rule(rule, Vec::new()),
            ),
            Answer::Broken(_) | Answer::Unknown if ensures => out.push(
                Diagnostic::new(
                    Code::CannotProve,
                    subject.path,
                    span,
                    match subject.body {
                        // A command has no `requires` (SPEC.md §7.52.2).
                        Body::Command(_) => format!(
                            "cannot prove that {what} holds of what the command returns; test \
                             it before the `return`, or state what makes it true in the \
                             `ensures` of a function or command it calls"
                        ),
                        _ => format!(
                            "cannot prove that {what} holds of what the function returns; state \
                             what makes it true in its `requires`, in the `ensures` of a \
                             function it calls, or in the `invariants` of a loop before the \
                             `return`"
                        ),
                    },
                )
                .with_rule(rule, Vec::new()),
            ),
            Answer::Broken(_) | Answer::Unknown => out.push(
                Diagnostic::new(
                    Code::CannotProve,
                    subject.path,
                    span,
                    format!(
                        "cannot prove that {what} holds here; state what makes it true in a \
                         `requires`, in an invariant of a value it reads, or in the \
                         `invariants` of a loop before it"
                    ),
                )
                .with_rule(rule, Vec::new()),
            ),
        }
    }
    // A call in a command that fails on every run that reaches it (SPEC.md
    // §7.16.4): what makes it fail is proved where it is reached, and that
    // place can be reached.
    let mut reported: Vec<(usize, Code)> = Vec::new();
    for refutation in std::mem::take(&mut unit.refutations) {
        if reported.contains(&(refutation.site, refutation.code)) {
            continue;
        }
        // Whether `term` is proved where the call is reached.
        let proved = |unit: &mut Unit<'_>, term: String| {
            let obligation = Obligation {
                site: refutation.site,
                goal: Goal::Requires {
                    function: String::new(),
                    name: String::new(),
                },
                path: refutation.path.clone(),
                term,
                approximate: false,
            };
            let script = unit.script(&assumed, &obligation);
            matches!(solve_sums(&script, &unit.sums), Answer::Proved(..))
        };
        // A place no run reaches is no error.
        if !proved(&mut unit, refutation.failing.clone()) || proved(&mut unit, "false".to_string())
        {
            continue;
        }
        reported.push((refutation.site, refutation.code));
        let span = subject.sites[refutation.site];
        let diagnostic = Diagnostic::new(refutation.code, subject.path, span, refutation.message);
        out.push(match refutation.rule {
            Some(rule) => diagnostic.with_rule(rule, Vec::new()),
            None => diagnostic,
        });
    }
}

impl Unit<'_> {
    /// An invariant that reads data, at the values `at` gives it in `env`
    /// (SPEC.md §7.44.3).
    fn rule_at(&mut self, env: &Env, rules: &[DataInvariant], at: &RuleAt) -> String {
        let params = at
            .args
            .iter()
            .map(|arg| self.eval(env, arg, None))
            .collect();
        let inner = Env {
            params,
            lets: Vec::new(),
            function: None,
        };
        self.boolean(&inner, &rules[at.rule].expr, None)
    }
}

/// Proves that one constructor or one change action keeps the invariants
/// of its aggregate that read data (SPEC.md §7.44.3): for every aggregate
/// that keeps them before the step and every argument, each holds after
/// it. `E0310` with the values before the step that break one, `E0311`
/// when one is neither proved nor shown broken.
/// Whose invariants a step proves: an aggregate's, or an entity's
/// (SPEC.md §7.45.3), with the aggregate whose action it is.
struct Owner<'p> {
    name: &'p str,
    /// The invariants are an entity's.
    entity: bool,
    rules: &'p [DataInvariant],
    aggregate: Option<&'p Aggregate>,
    /// For the invariants of an entity in an action of an aggregate: the
    /// owned list the entity is in (SPEC.md §7.45.3).
    list: &'p [usize],
}

fn prove_step(program: &Program, owner: &Owner<'_>, step: &ProofStep, out: &mut Vec<Diagnostic>) {
    let mut unit = Unit::new(program, &[]);
    let taken = |name: &str| step.shown.iter().any(|shown| shown == name);
    let mut assumed = Vec::new();
    let mut params = Vec::new();
    for ((param, ty), shown) in step.params.iter().zip(&step.refined).zip(&step.shown) {
        let sym = match ty {
            // The aggregate before the step: its fields by their names,
            // told apart from a parameter of the same name.
            Ty::Aggregate(_) if param.name.is_empty() => {
                let aggregate = owner
                    .aggregate
                    .expect("a step of an action of an aggregate");
                let index = program
                    .aggregates
                    .iter()
                    .position(|a| a.name == aggregate.name)
                    .expect("the aggregate of the step");
                let fields = aggregate
                    .fields
                    .iter()
                    .zip(&program.aggregate_fields[index])
                    .map(|(field, ty)| {
                        let name = match taken(&field.name) {
                            true => format!("{} before", field.name),
                            false => field.name.clone(),
                        };
                        unit.any(ty, &name, true)
                    })
                    .collect();
                Sym::Aggregate(fields)
            }
            _ if shown.is_empty() => unit.any(ty, &param.name, false),
            _ => unit.any(ty, shown, true),
        };
        // What a change the steps do not follow leaves is not known to keep
        // the invariants of its entities.
        unit.unknown_entities = param.name.starts_with("#unknown");
        unit.valid(ty, &sym, &mut assumed);
        unit.unknown_entities = false;
        params.push(sym);
    }
    let mut env = Env {
        params,
        lets: vec![None; step.let_types.len()],
        function: None,
    };
    for requires in &step.requires {
        let term = unit.boolean(&env, requires, None);
        assumed.push(term);
    }
    for held in &step.holds {
        let term = unit.rule_at(&env, owner.rules, held);
        assumed.push(term);
    }
    // The invariants of the entities of owned lists at any depth (SPEC.md
    // §7.45.3).
    let entity_rule = |at: &entia_check::run::EntityRuleAt| {
        let aggregate = owner
            .aggregate
            .expect("a step of an action of an aggregate");
        let top: Vec<usize> = aggregate
            .lists
            .iter()
            .map(|&f| match &aggregate.fields[f].ty {
                Ty::List(element) => match element.as_ref() {
                    Ty::EntityRef(name) => program
                        .entities
                        .iter()
                        .position(|e| &e.name == name)
                        .expect("a declared entity"),
                    _ => unreachable!("an owned list"),
                },
                _ => unreachable!("an owned list"),
            })
            .collect();
        let rules = &program
            .entity_rules
            .iter()
            .find(|r| r.entity == at.entity)
            .expect("the rules of the entity of a goal")
            .rules;
        entia_check::steps::entity_rule_holds(&program.entities, rules, &top, at)
    };
    for held in &step.entity_holds {
        let term = unit.boolean(&env, &entity_rule(held), None);
        assumed.push(term);
    }
    unit.block(&mut env, &step.body, None);
    let ok = match &env.lets[step.ok] {
        Some(Sym::Bool(term)) => term.clone(),
        other => unreachable!("whether the step is made is {other:?}"),
    };
    let action_of = owner.aggregate.map_or(owner.name, |a| a.name.as_str());
    let of = format!("`{action_of}.{}`", step.action);
    // The entities' invariants are proved as theirs, in the list at their
    // path (SPEC.md §7.45.3).
    let entity_owners: Vec<Owner<'_>> = step
        .entity_goals
        .iter()
        .map(|g| Owner {
            name: &program.entities[g.entity].name,
            entity: true,
            rules: &program
                .entity_rules
                .iter()
                .find(|r| r.entity == g.entity)
                .expect("the rules of the entity of a goal")
                .rules,
            aggregate: owner.aggregate,
            list: &g.path,
        })
        .collect();
    let goals = step
        .goals
        .iter()
        .map(|g| (owner, g.rule, Some(g), None))
        .chain(
            step.entity_goals
                .iter()
                .zip(&entity_owners)
                .map(|(g, o)| (o, g.rule, None, Some((g, entity_rule(g))))),
        );
    for (owner, rule_index, goal, entities) in goals {
        let term = match (goal, &entities) {
            (Some(goal), _) => unit.rule_at(&env, owner.rules, goal),
            (None, Some((_, holds))) => unit.boolean(&env, holds, None),
            (None, None) => unreachable!("a goal"),
        };
        let name = &owner.rules[rule_index].name;
        // What a change the steps do not say leaves is unknown: a model
        // that gives it a value is not an example (SPEC.md §7.44.5).
        let approximate = unit.approximate || term.contains("#unknown");
        let obligation = Obligation {
            site: 0,
            goal: Goal::Invariant {
                value: owner.name.to_string(),
                name: name.clone(),
            },
            path: Vec::new(),
            term: format!("(=> {ok} {term})"),
            approximate,
        };
        let rule = Rule {
            kind: "invariant",
            name: name.clone(),
            of: owner.name.to_string(),
        };
        let what = format!("the invariant `{name}` of `{}`", owner.name);
        let script = unit.script(&assumed, &obligation);
        match solve_sums(&script, &unit.sums) {
            Answer::Proved(used, proved) => {
                let script = proved.unwrap_or(script);
                let after = format!("{what}, after {of}");
                certify::record(&step.path, step.site, &after, Some(&rule), &script);
                if fragile(used) {
                    out.push(fragile_warning(&step.path, step.site, used, rule));
                }
            }
            Answer::Broken(model) if !approximate && !unit.kept_called && !unit.lists_compared => {
                let ahead_of = |example: &str| match example.is_empty() {
                    true => String::new(),
                    false => format!(" when {example}"),
                };
                // An action's example starts from an aggregate no run may
                // make: show a run that breaks it, or what rules it out
                // (SPEC.md §7.47).
                let aggregate = owner.aggregate.filter(|_| !owner.entity && !step.create);
                let mut searched = false;
                // The entities of an owned list: a run that breaks the
                // invariant of one of them (SPEC.md §7.47.5).
                if let Some(owning) = owner.aggregate.filter(|_| owner.entity && !step.create) {
                    let search = reach::search_entity(
                        program,
                        owning,
                        &step.action,
                        owner.list,
                        owner.rules,
                        rule_index,
                    );
                    if let reach::Search::Run(run) = search {
                        let calls: Vec<String> = run.calls.iter().map(shown_call).collect();
                        let mut diagnostic = Diagnostic::new(
                            Code::RuleBroken,
                            &step.path,
                            step.site,
                            format!(
                                "{what} does not hold after {of} for an entity of `{}`; this \
                                     run gets there: {}{}",
                                owning.name,
                                calls.join(", "),
                                negative_note(&run.calls)
                            ),
                        );
                        diagnostic.calls = run.calls;
                        out.push(diagnostic.with_rule(rule, Vec::new()));
                        continue;
                    }
                    let (at, _) = entities.expect("a goal of the entities of a list");
                    let after = unit.eval(&env, &at.list, None);
                    let counts = match env.params.first() {
                        Some(Sym::Aggregate(fields)) => owning
                            .lists
                            .iter()
                            .map(|&f| Unit::count(&fields[f]))
                            .collect(),
                        _ => Vec::new(),
                    };
                    let at = EntityGoal {
                        aggregate: owning,
                        path: &at.path,
                        counts,
                        after,
                        rules: owner.rules,
                        rule: rule_index,
                    };
                    // Asked of a copy, so that the goals after this one are
                    // read as if it had not been.
                    let (states, example) = unit
                        .clone()
                        .entity_example(&env, &at, &assumed, &ok)
                        .unwrap_or_else(|| (Vec::new(), unit.example(&model)));
                    let (values, example) = described(step, &states, example);
                    let ahead = ahead_of(&example);
                    let message = match search {
                        reach::Search::None { complete: true, .. } => format!(
                            "{what} does not hold after {of}{ahead}; no run of up to {} calls \
                             that keeps the invariants until its last call gets there, so if no \
                             `{}` can be like that, state why as one more invariant",
                            reach::MIDDLE + 2,
                            owner.name
                        ),
                        _ => format!(
                            "{what} does not hold after {of}{ahead}; the proofs found no run of \
                             up to {} calls that keeps the invariants until its last call and \
                             gets there, so if no `{}` can be like that, state why as one more \
                             invariant",
                            reach::MIDDLE + 2,
                            owner.name
                        ),
                    };
                    let mut diagnostic =
                        Diagnostic::new(Code::RuleBroken, &step.path, step.site, message);
                    if !example.is_empty() {
                        diagnostic = diagnostic.with_found(example);
                    }
                    out.push(diagnostic.with_rule(rule, values));
                    continue;
                }
                let (values, example) = described(step, &[], unit.example(&model));
                let ahead = ahead_of(&example);
                let Some(aggregate) = aggregate else {
                    let mut diagnostic = Diagnostic::new(
                        Code::RuleBroken,
                        &step.path,
                        step.site,
                        format!("{what} does not hold after {of}{ahead}"),
                    );
                    if !example.is_empty() {
                        diagnostic = diagnostic.with_found(example);
                    }
                    out.push(diagnostic.with_rule(rule, values));
                    continue;
                };
                let mut lemmas = Vec::new();
                let mut never = false;
                let complete = match reach::search(
                    program,
                    aggregate,
                    step,
                    goal.expect("a goal of the aggregate"),
                ) {
                    reach::Search::Run(run) => Some(run),
                    reach::Search::Longer { complete } => {
                        let message = match complete {
                            true => format!(
                                "{what} does not hold after {of}{ahead}; a run that keeps the \
                                 invariants until its last call gets there, but it is longer than \
                                 {} calls",
                                reach::LONG + 2
                            ),
                            false => format!(
                                "{what} does not hold after {of}{ahead}; a run that keeps the \
                                 invariants until its last call gets there, but the proofs found \
                                 none of up to {} calls to show",
                                reach::LONG + 2
                            ),
                        };
                        let mut diagnostic =
                            Diagnostic::new(Code::RuleBroken, &step.path, step.site, message);
                        if !example.is_empty() {
                            diagnostic = diagnostic.with_found(example);
                        }
                        out.push(diagnostic.with_rule(rule, values));
                        continue;
                    }
                    reach::Search::None {
                        complete,
                        never: none_at_all,
                        lemmas: found,
                    } => {
                        searched = complete;
                        never = none_at_all;
                        lemmas = found;
                        None
                    }
                };
                if let Some(run) = complete {
                    let (values, example) = described(step, &[], run.example);
                    let calls: Vec<String> = run.calls.iter().map(shown_call).collect();
                    let message = format!(
                        "{what} does not hold after {of}{}; this run gets there: {}{}",
                        match example.is_empty() {
                            true => String::new(),
                            false => format!(" when {example}"),
                        },
                        calls.join(", "),
                        negative_note(&run.calls)
                    );
                    let mut diagnostic =
                        Diagnostic::new(Code::RuleBroken, &step.path, step.site, message);
                    if !example.is_empty() {
                        diagnostic = diagnostic.with_found(example);
                    }
                    diagnostic.calls = run.calls;
                    out.push(diagnostic.with_rule(rule, values));
                    continue;
                }
                let mut diagnostic = match reach::helper(
                    program,
                    aggregate,
                    step,
                    goal.expect("a goal of the aggregate"),
                    &lemmas,
                ) {
                    Some(helpers) => {
                        let listed: Vec<String> =
                            helpers.iter().map(|h| format!("`{h}`")).collect();
                        let mut d = Diagnostic::new(
                            Code::CannotProve,
                            &step.path,
                            step.site,
                            format!(
                                "cannot prove that {what} holds after {of}: it would not hold{ahead}, \
                                 but no `{}` that keeps its invariants can be like that; with {} \
                                 among them this action is proved",
                                aggregate.name,
                                match listed.len() {
                                    1 => format!("the invariant {}", listed[0]),
                                    _ => format!("the invariants {}", listed.join(" and ")),
                                }
                            ),
                        );
                        d.suggested = helpers;
                        d
                    }
                    // No run of any length gets there (SPEC.md §7.47.4),
                    // but no invariant Entia can write was found to say
                    // why.
                    None if never => Diagnostic::new(
                        Code::CannotProve,
                        &step.path,
                        step.site,
                        format!(
                            "cannot prove that {what} holds after {of}: it would not hold{ahead}, \
                             but no run of any length that keeps the invariants until its last \
                             call gets there; state why as one more invariant of `{}`",
                            aggregate.name
                        ),
                    ),
                    // It can be false: the example is shown, though no
                    // short run was found to get there.
                    None => {
                        let mut d = Diagnostic::new(
                            Code::RuleBroken,
                            &step.path,
                            step.site,
                            format!(
                                "{what} does not hold after {of}{ahead}; {}, so if no `{}` \
                                 can be like that, state why as one more invariant",
                                match searched {
                                    true => format!(
                                        "no run of up to {} calls that keeps the invariants until \
                                         its last call gets there",
                                        reach::MIDDLE + 2
                                    ),
                                    false => format!(
                                        "the proofs found no run of up to {} calls that keeps the \
                                         invariants until its last call and gets there",
                                        reach::MIDDLE + 2
                                    ),
                                },
                                aggregate.name
                            ),
                        );
                        d.example = values;
                        d
                    }
                };
                if !example.is_empty() {
                    diagnostic = diagnostic.with_found(example);
                }
                let example = std::mem::take(&mut diagnostic.example);
                out.push(diagnostic.with_rule(rule, example));
            }
            Answer::Broken(_) | Answer::Unknown => {
                let how = match step.create {
                    true => "give the parameters types whose rules make it true",
                    false => {
                        "state what makes it true in a `requires` of the action or in \
                         another invariant of the aggregate"
                    }
                };
                out.push(
                    Diagnostic::new(
                        Code::CannotProve,
                        &step.path,
                        step.site,
                        format!("cannot prove that {what} holds after {of}; {how}"),
                    )
                    .with_rule(rule, Vec::new()),
                );
            }
        }
    }
}

/// A call of a run as a message shows it: as a command writes it, with
/// the parts of an argument that has no one-line literal.
/// Commands have no literal below 0 yet (SPEC.md §7.16.3): a run that
/// needs one says so.
fn negative_note(calls: &[entia_diagnostics::Call]) -> &'static str {
    match calls
        .iter()
        .flat_map(|c| &c.arguments)
        .any(|a| a.value.starts_with('-'))
    {
        true => " (a command cannot write a number below 0 yet)",
        false => "",
    }
}

fn shown_call(call: &entia_diagnostics::Call) -> String {
    let parts: Vec<String> = call
        .arguments
        .iter()
        .filter(|a| a.name.contains('.') || a.name.starts_with("count("))
        .map(|a| format!("{} = {}", a.name, a.value))
        .collect();
    match parts.is_empty() {
        true => format!("`{}`", call.text),
        false => format!("`{}` with {}", call.text, parts.join(", ")),
    }
}

/// The values of an example of a step as an example shows them (SPEC.md
/// §7.44.4): the state of a dimension by its name.
fn described(
    step: &ProofStep,
    entity_states: &[String],
    mut values: Vec<ExampleValue>,
) -> (Vec<ExampleValue>, String) {
    let mut texts = Vec::new();
    for value in &mut values {
        let states = step
            .states
            .iter()
            .find_map(|(param, states)| (step.shown[*param] == value.name).then_some(states));
        match states.and_then(|s| s.get(value.value.parse::<usize>().ok()?)) {
            Some(state) => {
                value.value = state.clone();
                texts.push(format!("{} is {}", value.name, value.value));
            }
            None if entity_states.contains(&value.name) => {
                texts.push(format!("{} is {}", value.name, value.value));
            }
            None => texts.push(format!("{} = {}", value.name, value.value)),
        }
    }
    let example = texts.join(", ");
    (values, example)
}

/// Proves every obligation of an accepted program, as [`prove`], and gives
/// every obligation the solver proved, for Lean to re-check (SPEC.md
/// §7.48).
pub fn prove_certified(program: &Program) -> (Vec<Diagnostic>, Vec<certify::Proved>) {
    prove_part_certified(program, Part::All)
}

/// `prove_part`, with every obligation the solver proved.
pub fn prove_part_certified(
    program: &Program,
    part: Part<'_>,
) -> (Vec<Diagnostic>, Vec<certify::Proved>) {
    prove_part_with(program, part, &|_| {})
}

/// Which obligations of a program to prove.
#[derive(Debug, Clone, Copy)]
pub enum Part<'a> {
    All,
    /// All but the bodies of these functions, by index: the constants,
    /// whose run checks their rules (SPEC.md §7.42.6.2).
    Except(&'a [usize]),
    /// Only the bodies of these functions: constants whose run is too
    /// long to check their rules.
    Only(&'a [usize]),
}

/// Proves every obligation of an accepted program (SPEC.md §7.19.4). The
/// diagnostics are `E0310` (it can be false, with an example) and `E0311`
/// (not proved).
pub fn prove(program: &Program) -> Vec<Diagnostic> {
    prove_part(program, Part::All)
}

/// `prove`, of the obligations `part` names.
pub fn prove_part(program: &Program, part: Part<'_>) -> Vec<Diagnostic> {
    prove_part_with(program, part, &|_| {}).0
}

/// How far the proofs are: `done` of `total` declarations proved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Progress {
    pub done: usize,
    pub total: usize,
}

/// How many proofs run at once, at most.
const MOST_PROVERS: usize = 8;

/// The proofs of one declaration (a function, an invariant, a step...).
type Job<'p> = Box<dyn Fn(&mut Vec<Diagnostic>) + Send + Sync + 'p>;

/// `prove_part`, on every processor, telling `progress` after each
/// declaration, with every obligation the solver proved.
/// Each proof has its own solver and a budget that does not depend on the
/// machine, so what is proved is the same however many run at once; the
/// diagnostics come in the order of their places and the proved
/// obligations in the order of their declarations.
pub fn prove_part_with(
    program: &Program,
    part: Part<'_>,
    progress: &(dyn Fn(Progress) + Sync),
) -> (Vec<Diagnostic>, Vec<certify::Proved>) {
    let jobs = jobs(program, part);
    let total = jobs.len();
    progress(Progress { done: 0, total });
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::atomic::AtomicUsize::new(0);
    type Outcome = (Vec<Diagnostic>, Vec<certify::Proved>);
    let results: std::sync::Mutex<Vec<Option<Outcome>>> =
        std::sync::Mutex::new((0..total).map(|_| None).collect());
    // At most `MOST_PROVERS`: each has a solver of its own, and memory
    // grows with each.
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(MOST_PROVERS)
        .min(total.max(1));
    // Set when a proof panicked: the others stop taking new ones.
    let stopped = std::sync::atomic::AtomicBool::new(false);
    let work = || {
        loop {
            if stopped.load(std::sync::atomic::Ordering::Relaxed) {
                break;
            }
            let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some(job) = jobs.get(k) else { break };
            // Stops the others when this proof panics.
            struct Guard<'a>(&'a std::sync::atomic::AtomicBool);
            impl Drop for Guard<'_> {
                fn drop(&mut self) {
                    if std::thread::panicking() {
                        self.0.store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                }
            }
            let _guard = Guard(&stopped);
            let run = || {
                let mut out = Vec::new();
                job(&mut out);
                out
            };
            // What the solver proved: re-checked by Lean with `--certify`,
            // and counted among what a build takes on faith without it
            // (SPEC.md §7.59.2).
            let outcome = certify::collect(run);
            results.lock().expect("no proof panicked")[k] = Some(outcome);
            let done = done.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
            progress(Progress { done, total });
        }
    };
    if workers <= 1 {
        work();
    } else {
        std::thread::scope(|scope| {
            let running: Vec<_> = (0..workers)
                .map(|_| {
                    std::thread::Builder::new()
                        // Proofs go deep (nested terms, the solver's own
                        // recursion): as much stack as the main thread.
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(scope, work)
                        .expect("a proof thread starts")
                })
                .collect();
            for worker in running {
                if let Err(panic) = worker.join() {
                    std::panic::resume_unwind(panic);
                }
            }
        });
    }
    let mut out = Vec::new();
    let mut proved = Vec::new();
    for outcome in results.into_inner().expect("no proof panicked") {
        let (diagnostics, more) = outcome.expect("every proof ran");
        out.extend(diagnostics);
        proved.extend(more);
    }
    (finished(out), proved)
}

/// The proofs of the obligations `part` names, one per declaration, in
/// the order they were always proved in.
fn jobs<'p>(program: &'p Program, part: Part<'p>) -> Vec<Job<'p>> {
    let mut jobs: Vec<Job<'p>> = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        let wanted = match part {
            Part::All => true,
            Part::Except(skip) => !skip.contains(&index),
            Part::Only(only) => only.contains(&index),
        };
        if !wanted {
            continue;
        }
        jobs.push(Box::new(move |out| {
            let subject = Subject {
                path: &function.path,
                sites: &function.sites,
                // With their refinements (SPEC.md §7.23.5).
                params: function
                    .params
                    .iter()
                    .zip(&function.refined.params)
                    .map(|(p, ty)| (p.name.as_str(), ty))
                    .collect(),
                requires: &function.requires,
                refine_sites: &function.refined.sites,
                body: Body::Function(index),
            };
            prove_subject(program, &subject, out);
        }));
    }
    if let Part::Only(_) = part {
        return jobs;
    }
    // The commands: their parameters and answers are valid
    // (SPEC.md §7.26.4).
    for (index, command) in program.commands.iter().enumerate() {
        jobs.push(Box::new(move |out| {
            let subject = Subject {
                path: &command.path,
                sites: &command.sites,
                params: command
                    .params
                    .iter()
                    .zip(&command.refined.params)
                    .map(|(p, ty)| (p.name.as_str(), ty))
                    .collect(),
                requires: &[],
                refine_sites: &command.refined.sites,
                body: Body::Command(index),
            };
            prove_subject(program, &subject, out);
        }));
    }
    // The data of change actions: the rules on data hold, as `requires`
    // (SPEC.md §7.12.11).
    for function in program
        .aggregates
        .iter()
        .flat_map(|a| &a.actions)
        .filter_map(|a| a.data.as_ref())
        .chain(
            program
                .aggregates
                .iter()
                .flat_map(|a| a.creates.iter().chain(&a.drafts))
                // A constructor with `if`: its whole body, once (SPEC.md
                // §7.57); its other returns only work values out.
                .filter(|c| !c.alternative)
                .filter_map(|c| c.checked.as_ref().or(c.data.as_ref())),
        )
    {
        jobs.push(Box::new(move |out| {
            let subject = Subject {
                path: &function.path,
                sites: &function.sites,
                params: function
                    .params
                    .iter()
                    .zip(&function.refined.params)
                    .map(|(p, ty)| (p.name.as_str(), ty))
                    .collect(),
                requires: &function.requires,
                refine_sites: &function.refined.sites,
                body: Body::Action(function),
            };
            prove_subject(program, &subject, out);
        }));
    }
    for invariant in &program.invariants {
        jobs.push(Box::new(move |out| {
            let subject = Subject {
                path: &invariant.path,
                sites: &invariant.sites,
                params: match invariant.refinement {
                    true => vec![("value", &program.refinements[invariant.value].base)],
                    false => program.values[invariant.value]
                        .fields
                        .iter()
                        .zip(&program.value_fields[invariant.value])
                        .map(|(f, ty)| (f.name.as_str(), ty))
                        .collect(),
                },
                requires: &[],
                refine_sites: &invariant.refined.sites,
                body: Body::Expr(&invariant.expr),
            };
            prove_subject(program, &subject, out);
        }));
    }
    // The invariants of aggregates that read data (SPEC.md §7.44): what
    // their own expressions build and call, then that every constructor
    // and every change action keeps them.
    for aggregate in &program.aggregates {
        for rule in &aggregate.rules {
            jobs.push(Box::new(move |out| {
                let tests: Vec<String> =
                    (0..rule.tests.len()).map(|k| format!("#test{k}")).collect();
                let subject = Subject {
                    path: &rule.path,
                    sites: &rule.sites,
                    params: aggregate
                        .fields
                        .iter()
                        .map(|f| f.name.as_str())
                        .chain(tests.iter().map(String::as_str))
                        .zip(&rule.refined.params)
                        .collect(),
                    requires: &[],
                    refine_sites: &rule.refined.sites,
                    body: Body::Expr(&rule.expr),
                };
                prove_subject(program, &subject, out);
            }));
        }
        for step in &aggregate.steps {
            jobs.push(Box::new(move |out| {
                let owner = Owner {
                    name: &aggregate.name,
                    entity: false,
                    rules: &aggregate.rules,
                    aggregate: Some(aggregate),
                    list: &[],
                };
                prove_step(program, &owner, step, out);
            }));
        }
    }
    // The invariants of entities that read data: what their own
    // expressions build and call, then that every constructor keeps them
    // (SPEC.md §7.45).
    for rules in &program.entity_rules {
        let entity = &program.entities[rules.entity];
        for rule in &rules.rules {
            jobs.push(Box::new(move |out| {
                let tests: Vec<String> =
                    (0..rule.tests.len()).map(|k| format!("#test{k}")).collect();
                let subject = Subject {
                    path: &rule.path,
                    sites: &rule.sites,
                    params: entity
                        .fields
                        .iter()
                        .map(|f| f.name.as_str())
                        .chain(tests.iter().map(String::as_str))
                        .zip(&rule.refined.params)
                        .collect(),
                    requires: &[],
                    refine_sites: &rule.refined.sites,
                    body: Body::Expr(&rule.expr),
                };
                prove_subject(program, &subject, out);
            }));
        }
        for step in &rules.steps {
            jobs.push(Box::new(move |out| {
                let owner = Owner {
                    name: &entity.name,
                    entity: true,
                    rules: &rules.rules,
                    aggregate: None,
                    list: &[],
                };
                prove_step(program, &owner, step, out);
            }));
        }
    }
    for agreement in &program.agreements {
        let names: Vec<String> = (0..agreement.params.len())
            .map(|k| agreement.names.get(k).cloned().unwrap_or_default())
            .collect();
        jobs.push(Box::new(move |out| {
            let subject = Subject {
                path: &agreement.path,
                sites: &agreement.sites,
                params: names
                    .iter()
                    .map(String::as_str)
                    .zip(&agreement.params)
                    .collect(),
                requires: &[],
                refine_sites: &[],
                body: Body::Agrees {
                    expr: &agreement.expr,
                    site: agreement.site,
                    function: &agreement.name,
                    shape: &agreement.shape,
                },
            };
            prove_subject(program, &subject, out);
        }));
    }
    jobs
}

/// The diagnostics in the order of their places, each once.
fn finished(mut out: Vec<Diagnostic>) -> Vec<Diagnostic> {
    out.sort_by(|a, b| (&a.file, a.span.start).cmp(&(&b.file, b.span.start)));
    // A generic function is proved once for each list of
    // types it is used with (SPEC.md §7.22.6): what does not hold in
    // several of them is reported once.
    out.dedup_by(|b, a| {
        a.code == b.code
            && a.file == b.file
            && a.span == b.span
            && a.rule.as_ref().map(|r| (&r.name, &r.of))
                == b.rule.as_ref().map(|r| (&r.name, &r.of))
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A goal is split at `and` and at `if` with a `false` branch
    /// (SPEC.md §7.46.9); anything else is one part.
    #[test]
    fn goals_split_into_their_parts() {
        assert_eq!(conjuncts("(and a (and b c))"), ["a", "b", "c"]);
        assert_eq!(conjuncts("(ite c false x)"), ["(not c)", "x"]);
        assert_eq!(conjuncts("(ite c (and x y) false)"), ["c", "x", "y"]);
        assert_eq!(conjuncts("(or a b)"), ["(or a b)"]);
    }

    /// `>`, `<=` and `>=` on `Int` and on `Decimal` are the compiler's,
    /// and give what the standard library writes once for every
    /// `Ordered` (SPEC.md §7.24.4).
    #[test]
    fn the_operators_of_the_standard_library_agree() {
        let program = entia_check::standard_agreements();
        let names: Vec<&str> = program.agreements.iter().map(|a| a.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "atLeast.operator.Decimal.Decimal",
                "atLeast.operator.Int.Int",
                "atMost.operator.Decimal.Decimal",
                "atMost.operator.Int.Int",
                "greaterThan.operator.Decimal.Decimal",
                "greaterThan.operator.Int.Int",
            ]
        );
        let diagnostics = prove(&program);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    }

    /// The facts about `length` and `trim` are stated for the texts a
    /// script names (SPEC.md §7.23.8): the rules for every text are
    /// replaced by their instances, at the end, once per text.
    #[test]
    fn text_facts_are_stated_for_the_texts_named() {
        let script = format!(
            "(declare-const |a| Int)\n(declare-const |b c| Int)\n\
             (declare-fun |length| (Int) Int)\n{LENGTH_AT_LEAST_0}\n\
             (assert (= (|length| 0) 3))\n(declare-fun |trim| (Int) Int)\n\
             {TRIM_TWICE}\n{TRIM_SHORTER}\n(assert (= (|trim| 0) 0))\n\
             (assert (= (|trim| |a|) (|trim| (+ |b c| 1))))\n\
             (assert (not (> (|length| |a|) 0)))\n"
        );
        let ground = grounded(&script).expect("grounded");
        assert!(!ground.contains("forall"), "{ground}");
        for x in ["|a|", "(+ |b c| 1)"] {
            assert!(
                ground.contains(&format!("(assert (= (|trim| (|trim| {x})) (|trim| {x})))")),
                "{x}: {ground}"
            );
        }
        for x in ["|a|", "(|trim| |a|)", "(+ |b c| 1)"] {
            let fact = format!("(assert (>= (|length| {x}) 0))");
            assert_eq!(ground.matches(&fact).count(), 1, "{x}: {ground}");
        }
        // A text written in the program whose trim and length are stated
        // needs no instance.
        assert!(!ground.contains("(|trim| (|trim| 0))"), "{ground}");
        assert!(!ground.contains("(>= (|length| 0) 0)"), "{ground}");
        // Every instance comes after the declarations.
        let declared = ground.rfind("declare-").unwrap();
        assert!(ground.find("(|trim| (|trim|").unwrap() > declared);
        // Proved and broken as with the rules for every text.
        assert!(matches!(
            solve(&script),
            Answer::Proved(..) | Answer::Broken(_)
        ));
        assert!(matches!(solve(&ground), Answer::Broken(_)));
        let trimmed_twice = script.replace(
            "(assert (not (> (|length| |a|) 0)))",
            "(assert (not (= (|trim| (|trim| |a|)) (|trim| |a|))))",
        );
        assert!(matches!(solve(&trimmed_twice), Answer::Proved(_, Some(_))));
    }

    /// A script with a quantifier of its own keeps the rules for every
    /// text, and one without those rules is not changed.
    #[test]
    fn text_facts_stay_for_every_text_under_a_quantifier() {
        let script = format!(
            "(declare-fun |length| (Int) Int)\n{LENGTH_AT_LEAST_0}\n\
             (assert (forall ((p Int)) (>= (|length| p) 1)))\n"
        );
        assert!(grounded(&script).is_none());
        assert!(grounded("(declare-const x Int)\n(assert (> x 0))\n").is_none());
    }

    /// A proof reports the part of the budget it used, and one that used
    /// more than half of it is fragile (SPEC.md §7.44.8).
    #[test]
    fn proofs_report_what_they_used() {
        let script = "(declare-const x Int)(assert (not (=> (> x 2) (> (* x x) 4))))";
        let Answer::Proved(used, _) = solve(script) else {
            panic!("not proved");
        };
        assert!(used > 0 && !fragile(used), "{used}");
        assert!(fragile(BUDGET / 2 + 1) && !fragile(BUDGET / 2));
        let warning = fragile_warning(
            "a.entia",
            Span {
                start: entia_diagnostics::Position { line: 1, column: 1 },
                end: entia_diagnostics::Position { line: 1, column: 1 },
            },
            BUDGET - 1,
            Rule {
                kind: "invariant",
                name: "lateCounts".into(),
                of: "Ticket".into(),
            },
        );
        assert_eq!(warning.code, "W0310");
        assert!(
            warning
                .message
                .starts_with("the invariant `lateCounts` of `Ticket` is proved")
        );
    }

    #[test]
    fn literal_numbers_are_read() {
        assert_eq!(literal("3"), Some(3));
        assert_eq!(literal("(- 3)"), Some(-3));
        assert_eq!(literal("(- 5 1)"), Some(4));
        assert_eq!(literal("(+ 1 (* 2 3))"), Some(7));
        assert_eq!(literal("(- (+ 2 2) 1 1)"), Some(2));
        assert_eq!(literal("|count(items)|"), None);
        assert_eq!(literal("(+ 1 |n|)"), None);
        assert_eq!(literal("(ite true 1 2)"), None);
    }

    #[test]
    fn model_values_are_read() {
        let model = "a.amount -> (- 1.0)\nn -> 7\nh -> (/ 1.0 2.0)\n";
        assert_eq!(model_value(model, "|a.amount|"), Some("(- 1.0)"));
        assert_eq!(model_value(model, "|n|"), Some("7"));
        assert_eq!(shown_value("(- 1.0)"), "-1.0");
        assert_eq!(shown_value(model_value(model, "|h|").unwrap()), "0.5");
    }
}
