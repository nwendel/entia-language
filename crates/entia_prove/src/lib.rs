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

use entia_check::core::Ty;
use entia_check::decided::{self, Asked, Given};
use entia_check::run::{
    ArithOp, Boxed, Expr, FnStmt, Function, Invariant, LoopInvariant, Need, Needed, OrderOp,
    OwnRule, Program, Requires, Role, declared_name, function_text, not_standard,
};
use entia_check::standard::StoreOp;
use entia_diagnostics::{Code, Diagnostic, ExampleValue, Rule, Severity, Span};
use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{Hash as _, Hasher as _};
use std::rc::Rc;
use std::slice::from_ref;
use std::sync::Arc;

mod apart;
mod boxed;
pub mod certify;
mod changes;
pub mod constants;
mod contradict;
mod digits;
mod example;
mod failing;
mod guess;
mod inside;
mod joins;
mod missing;
mod near;
mod open;
mod owners;
mod positions;
mod reach;
mod rounds;
mod shared;
mod steps;
mod sums;
mod turned;

pub use contradict::{Contradictions, contradictions};

use boxed::Told;
use changes::{Before, Cell, Changes, Ending, Left, Shared, site_of};
use contradict::RuleId;
use failing::What;
use guess::{Guess, Items, Proving, Reads};
use owners::Owner;

/// The Z3 version linked in.
pub fn solver_version() -> String {
    z3::full_version().to_string()
}

/// Items that are known one by one.
#[derive(Debug, Clone, Default)]
struct Written {
    items: Vec<Sym>,
    /// How many of the first are seen to be names or literals already ([`settled`]), so
    /// that a list that gets an item more in every round is not looked through again
    /// after each.
    settled: std::cell::Cell<usize>,
}

impl Written {
    fn push(&mut self, item: Sym) {
        self.items.push(item);
    }

    /// The items not looked at yet, or not settled.
    fn rest(&self) -> &[Sym] {
        &self.items[self.settled.get()..]
    }

    fn settled(&self) -> bool {
        let more = self.rest().iter().take_while(|item| settled(item)).count();
        self.settled.set(self.settled.get() + more);
        self.rest().is_empty()
    }
}

impl std::ops::Deref for Written {
    type Target = [Sym];

    fn deref(&self) -> &[Sym] {
        &self.items
    }
}

impl PartialEq for Written {
    fn eq(&self, other: &Self) -> bool {
        self.items == other.items
    }
}

impl FromIterator<Sym> for Written {
    fn from_iter<I: IntoIterator<Item = Sym>>(items: I) -> Self {
        Vec::from_iter(items).into()
    }
}

impl From<Vec<Sym>> for Written {
    fn from(items: Vec<Sym>) -> Self {
        let settled = std::cell::Cell::new(0);
        Written { items, settled }
    }
}

impl IntoIterator for Written {
    type Item = Sym;
    type IntoIter = std::vec::IntoIter<Sym>;

    fn into_iter(self) -> Self::IntoIter {
        self.items.into_iter()
    }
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
    List(Rc<Written>),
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
    /// An entity or an aggregate (SPEC.md §7.45.8), by its index among the
    /// owners (`owner`): its fields, the index of the state each dimension
    /// is in, and the fields of every state of every dimension, in order,
    /// of which only those of the states it is in mean something.
    Entity {
        entity: usize,
        fields: Vec<Sym>,
        tags: Vec<String>,
        held: Vec<Sym>,
    },
}

/// The lists that were found to be so: of a value that a loop puts inside another
/// in each round, what it holds is looked at once. They are known by where they are
/// in memory, and held weakly so that no other list gets that place.
#[derive(Clone, Default)]
struct Checked(HashMap<*const Written, std::rc::Weak<Written>>);

impl Checked {
    /// Whether every item is so, as `is` says and as each settled one is.
    fn every(&mut self, items: &Rc<Written>, is: impl Fn(&Sym, &mut Checked) -> bool) -> bool {
        let place = Rc::as_ptr(items);
        if self.0.contains_key(&place) {
            return true;
        }
        let every = items.rest().iter().all(|item| is(item, self));
        if every && !items.is_empty() {
            self.0.insert(place, Rc::downgrade(items));
        }
        every
    }
}

/// What an obligation is about, for the message.
#[derive(Clone, Debug)]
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
    /// What a constructor, action or deletion needs where it is called
    /// (SPEC.md §7.15.1).
    Needs(Needs),
    /// The invariants hold where this call begins, and those of the entities
    /// it is given: then all that is proved of the action on its own is so
    /// there (SPEC.md §7.13.5). Not proving it is no error.
    Begins(usize),
    /// Something ends well: one of `Failing::doubts` (SPEC.md §7.62).
    Ends(usize),
    /// What a command changes is not what another name holds that is used
    /// after it (SPEC.md §7.28.2).
    Apart(Said),
}

/// What is reported where something is not proved.
#[derive(Clone, Debug)]
struct Said(Arc<Vec<Diagnostic>>);

/// A [`Need`] to prove, and what the messages say of it.
#[derive(Clone, Debug)]
struct Needs {
    /// What it is, for the message, and what is said of it when it holds
    /// and when it does not.
    what: String,
    holds: String,
    fails: String,
    /// What is said of it where it holds on no run.
    never: String,
    rule: Rule,
    /// Which it is (`need_id`), when it is tried in the body it is
    /// written in, where not proving it is no error.
    tried: Option<usize>,
    /// Where it is written: the file and the place in it, and what a report
    /// says of that.
    written: (String, Span, &'static str),
    /// The call it is to hold after, of an invariant (`Needed::Kept`).
    after: Option<usize>,
}

/// What a report says of an action where another one calls it.
const CALLED: &str = "the action that is called";

/// What a report at a call says of the place in what is called.
const THERE: &str = "it is here";

/// The needs that follow from the body they are in, for every run of it
/// that is given what its `requires` say: no caller proves them.
type Settled = std::sync::Mutex<Follows>;

#[derive(Default)]
struct Follows {
    /// Each by its `need_id`.
    needs: HashSet<usize>,
    /// For what an action needs, by its file and the place in the program it is
    /// needed at ([`place_of`]):
    /// whether all that is needed there follows.
    places: HashMap<(String, String), bool>,
    /// The places that never have what is needed there: it is reported where it
    /// is written, and not again of those that call the action (SPEC.md §7.64.6).
    never: HashSet<(String, String)>,
    /// What was reported of each thing that a body needs or promises, where that is
    /// more than that it cannot be proved ([`Answered`]).
    answered: HashMap<AnswerOf, (usize, Vec<Diagnostic>)>,
}

/// One thing that is asked of a body: the body, what is asked, and which of those
/// that ask the same.
type AnswerOf = (usize, String, usize);

/// What is known already of what is asked of a body, where it is read again with
/// guesses: only what could not be proved is asked again.
struct Answered {
    body: usize,
    /// How often each is asked.
    all: HashMap<String, usize>,
    /// How often it was asked up to here.
    so_far: HashMap<String, usize>,
}

impl Answered {
    fn of(subject: &Subject<'_>, program: &Program, obligations: &[Obligation]) -> Self {
        let body = match subject.body {
            Body::Expr(e) | Body::Rule(e) | Body::Agrees { expr: e, .. } => {
                std::ptr::from_ref(e) as usize
            }
            Body::Function(k) => guess::place_in_memory(&program.functions[k]),
            Body::Command(k) => guess::place_in_memory(&program.commands[k]),
            Body::Action(function) => guess::place_in_memory(function),
        };
        let mut all = HashMap::new();
        for obligation in obligations.iter().filter(|o| !o.aside) {
            *all.entry(joins::goal_key(obligation)).or_default() += 1;
        }
        Answered {
            body,
            all,
            so_far: HashMap::new(),
        }
    }

    /// Which one `obligation` is, the next one, and how many ask the same.
    fn next(&mut self, obligation: &Obligation) -> (AnswerOf, usize) {
        let key = joins::goal_key(obligation);
        let k = self.so_far.entry(key.clone()).or_default();
        *k += 1;
        let all = self.all[&key];
        ((self.body, key, *k), all)
    }
}

/// `need`, one of those of the action `function`, as one that calls the action
/// has it too.
fn place_of(function: &Function, need: &Need) -> String {
    let (file, at) = (function.file(need.site), function.sites[need.site]);
    format!("{file} {at:?} {:?} {:?}", need.what, need.of)
}

/// The needs of `body`, in the order they are written.
fn checks_in<'b>(body: &'b [FnStmt], out: &mut Vec<&'b Need>) {
    for s in body {
        if let FnStmt::Check { need, .. } = s {
            out.push(need);
        }
        s.blocks().into_iter().for_each(|b| checks_in(b, out));
    }
}

/// The name of `need` among [`Settled`]: its address in the program.
fn need_id(need: &Need) -> usize {
    std::ptr::from_ref(need) as usize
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
    /// It is proved elsewhere: read only for what is called there
    /// (`Unit::read_calls_of`).
    aside: bool,
    /// Of a function that is written in the body (`inside`): which of the calls that
    /// were asked (`inside::Written::calls`).
    called_with: Option<usize>,
}

/// `term` as something known, where it is so under `path`: for every position that
/// is bound around the two, as it was for any one of them.
fn known_where(path: &[String], term: &str) -> String {
    sums::for_every(match path {
        [] => term.to_string(),
        path => format!("(=> (and true {}) {term})", path.join(" ")),
    })
}

/// Something stated while a body is read.
#[derive(Clone)]
struct Stated {
    said: String,
    /// The first obligation it may help to prove. What is said of a value
    /// may rest on what was proved before it was said (that a call was
    /// allowed, that identities are new): those proofs do without it.
    from: usize,
    /// It says what is so of a value, and does not only define a name.
    learned: bool,
    /// The proofs that say it, of those where `if`s end
    /// (`joins::Joins::proved`): empty when it is so without any.
    settled: Vec<usize>,
}

/// A call in a command whose body is being read (`Unit::called`).
#[derive(Clone)]
struct Calling {
    site: usize,
    facts: Vec<String>,
    called: String,
    /// How many conditions there were where the call is, and how much the
    /// checks passed said.
    guards: usize,
    passed: usize,
}

/// Where what is inside a `(` ends: after its `)`.
fn closing(text: &str) -> usize {
    let (mut depth, mut name) = (1, false);
    for (at, c) in text.char_indices() {
        match c {
            '|' => name = !name,
            '(' if !name => depth += 1,
            ')' if !name => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return at + 1;
        }
    }
    unreachable!("a `(` that is closed")
}

/// The entities that one place in an aggregate gives (`Unit::held_in`).
#[derive(Clone, Default)]
struct Held {
    /// The type, by its index among the owners, and the identity.
    entity: Option<(usize, Sym)>,
    /// The positions in the lists around it that are not known, each with
    /// the count of its list.
    at: Vec<(String, String)>,
    /// What says that it is there: of an option, and of a case of a choice.
    when: Vec<String>,
    /// All of it, of an aggregate in a command (`Unit::aggregates`).
    whole: Option<Sym>,
}

/// Where `e` is an aggregate with an entity appended to a list in it: the
/// aggregate as it was, the entity, and how many items of lists it is
/// written inside of, each `Param 0` there (SPEC.md §7.14.10).
fn appended_to(e: &Expr) -> Option<(&Expr, &Expr, usize)> {
    fn item(e: &Expr, inside: usize) -> Option<(&Expr, usize)> {
        match e {
            Expr::ListAppend { item, .. } => Some((item, inside)),
            Expr::EntityWith { fields, .. } => match &fields[..] {
                [(_, value)] => item(value, inside),
                _ => None,
            },
            Expr::ListUpdate { item: at, .. } => item(at, inside + 1),
            _ => None,
        }
    }
    let Expr::EntityWith { of, .. } = e else {
        return None;
    };
    let (item, inside) = item(e, 0)?;
    Some((of, item, inside))
}

/// How a report says that a value is this one of its cases: a state by its
/// name, anything else by its type.
fn case_name(case: &Ty) -> String {
    match entia_check::run::state_of_case(case) {
        Some(state) => state.to_string(),
        None => case.text(),
    }
}

/// `name`, a part of what `cases` say the cases of, without them:
/// `to as Closed.by` is `to.by` where `to` is `Closed`, and `None` where it is
/// another one.
fn in_its_case(name: &str, cases: &[(String, String)]) -> Option<String> {
    let mut name = name.to_string();
    loop {
        let within = cases.iter().find_map(|(of, case)| {
            let part = name.strip_prefix(of.as_str())?.strip_prefix(" as ")?;
            let part = part.strip_prefix(case.as_str());
            let part = part.filter(|p| !p.starts_with(|c: char| c.is_alphanumeric() || c == '<'));
            Some(part.map(|part| format!("{of}{part}")))
        });
        match within {
            Some(inner) => name = inner?,
            None => return Some(name),
        }
    }
}

/// Whether `name`, as an example shows it, is `of` or a part of it.
fn part_of(name: &str, of: &str) -> bool {
    let part = name.strip_prefix("count(").unwrap_or(name);
    (part.strip_prefix(of)).is_some_and(|rest| !rest.starts_with(|c: char| c.is_alphanumeric()))
}

/// A call of the function being proved to itself (SPEC.md §7.17.4).
#[derive(Clone)]
struct SelfCall {
    site: usize,
    path: Vec<String>,
    args: Vec<Sym>,
}

/// What one read of a list has read so far (`Unit::item_at`): per list,
/// position and the positions around it, the item and whether reading it
/// needed a value about which nothing is known.
#[derive(Clone, Default)]
struct Reading {
    items: HashMap<(usize, String, Vec<String>), (Sym, bool)>,
    depth: usize,
}

/// The symbolic evaluation of one function or invariant.
#[derive(Clone)]
struct Unit<'p> {
    program: &'p Proving<'p>,
    /// The values whose invariants `valid` is stating, inside out: a value
    /// that holds itself (in a list) is not gone into again.
    validating: Vec<usize>,
    /// Whether what is read is inside such a part already.
    in_one: bool,
    /// While `valid` says what is taken to be so: when it is.
    valid_when: Option<Vec<String>>,
    /// Whether what it states of a value goes on into one of a type around it.
    cut: bool,
    /// What is known of the items of lists that are not written out, and where that
    /// is by the name of the list.
    to_tell: Vec<Told>,
    told_by: HashMap<String, Vec<usize>>,
    /// The same by what is known too: of a list equal to another, by the name of that.
    same_told: HashMap<boxed::SameTold, Vec<usize>>,
    /// What the names of long conditions stand for ([`Self::among`]).
    there: HashMap<String, Vec<String>>,
    /// The short names of lists in lists in lists ([`Self::items_name`]).
    short_names: HashMap<String, String>,
    /// Where that was stated.
    stated_at: HashMap<String, usize>,
    /// The items to state that of, once the reading they are in is over.
    wanted: Vec<boxed::Wanted>,
    /// Whether that is being stated, and how far from the body's reading.
    stating: bool,
    far: usize,
    /// The items that rules read on to, of which it is not stated, and what makes them
    /// the last ones ([`Self::say_ends`]), each with whether that is not known of one:
    /// where lists are short, and where those in one another are not deep.
    further: Vec<boxed::Wanted>,
    /// The items of which it is stated: at which positions, or `None` for any.
    said_at: HashMap<String, BTreeSet<Vec<Option<String>>>>,
    short_ends: BTreeSet<String>,
    no_short_end: bool,
    flat_ends: [BTreeSet<String>; 2],
    no_end: bool,
    /// Whether what is read now is not to be stated.
    unnoted: bool,
    /// The lists that hold nothing long ([`Unit::joined`]).
    short: Checked,
    /// Every constant declared, with its sort, in order.
    consts: Declared<()>,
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
    /// The shown constants that say which case something is, with the names of
    /// its cases (`case_name`).
    case_tags: Vec<(String, Vec<String>)>,
    /// The constants that stand for a text.
    text_names: Vec<String>,
    /// Text literals and the integers that stand for them.
    texts: BTreeMap<String, usize>,
    /// A constant about which nothing is known was needed: a model is then
    /// not a counterexample.
    approximate: bool,
    /// A command was called before this place: what the run needs for the
    /// call to end well is known only as far as its `ensures` says, so an
    /// example may be of a run that never comes here.
    called_command: bool,
    /// A command was called somewhere in the body.
    calls_command: bool,
    /// Entities read as valid keep their types' rules, but not those of
    /// their invariants that read data: what a change the steps do not
    /// follow leaves (SPEC.md §7.45.3).
    unknown_entities: bool,
    /// The entities `valid` is asked of are new (SPEC.md §7.14.3).
    new_entities: bool,
    /// Whether this is the body of an action, a constructor or a deletion.
    changes_owner: bool,
    /// Per function asked for, `relies_on_rules`.
    relies: BTreeMap<usize, bool>,
    fresh: usize,
    obligations: Vec<Obligation>,
    /// The call in a command whose body is being read.
    calling: Option<Calling>,
    /// Which of what is to be proved a rule needs itself, of a `requires`, an
    /// `ensures` or an `invariants`.
    in_rules: Vec<std::ops::Range<usize>>,
    /// What the commands called on the way here must not change.
    inside: Vec<apart::Kept>,
    /// The calls read for that.
    read: apart::Read,
    /// What has to hold for two aggregates to be different, by where one of
    /// them was changed: known where what is got again is told.
    told: HashMap<apart::Told, Vec<String>>,
    /// Whether this is the body of an action, a constructor or a deletion
    /// itself: what it needs is tried there first (SPEC.md §7.15.1).
    tries: bool,
    /// While what the rounds of an action's loops keep is looked for: each
    /// obligation about it, with the loop's slot and which invariant.
    keeping: Option<Vec<(usize, usize, usize)>>,
    /// The lists, with the function each is in, whose rounds are read exactly, of which
    /// it is guessed that they have some of the items of another.
    needless: HashSet<(usize, usize)>,
    /// Whether a guess about a loop is being read: the loops of what it calls are
    /// read without their guesses.
    guessing: bool,
    /// Whether what the invariants say after the actions a body calls is not
    /// read: an example is found more easily without it.
    unkept: bool,
    /// The aggregates of which every invariant holds in the runs that come to
    /// the place being read: what the action is given, and what an action
    /// called before left (SPEC.md §7.13.5). Also the new entities it is given.
    known: Vec<Sym>,
    /// Whether `valid` left out something that it says of other values of the
    /// type: what it gives is then no proof that a value is valid.
    unsaid: bool,
    /// Those the block read last added, where every run comes to its end.
    left: Vec<Sym>,
    settled: Option<&'p Settled>,
    /// Per function that asks what a constructor needs, what it does.
    asked: HashMap<usize, Rc<Vec<FnStmt>>>,
    /// The conditions under which the place being read is reached.
    guards: Vec<String>,
    /// What the checks passed so far say (SPEC.md §7.15.1): it holds of
    /// every run that did not fail.
    passed: Vec<String>,
    /// The calls of a command that may not end well, each `(name, k)`: the
    /// name says that it did, which it did where obligation `k` or a later
    /// one is (SPEC.md §7.60.7, `ended_before`). What a call gives is known only where it ended well: one
    /// that always fails promises what nothing keeps.
    ended: Vec<(String, usize)>,
    /// In the call after `try`: that it ended well.
    trying: Option<String>,
    /// What is known of the results of calls that are not read through:
    /// they are valid, where the call is reached.
    extra: Vec<Stated>,
    /// The functions being read: the one proved, then the ones called.
    stack: Vec<Entered>,
    /// What is asked of the functions that are written in the body.
    written: Option<inside::Written>,
    /// How many calls were read inside themselves because what they are given
    /// has fewer parts (`Unit::parts`).
    inside_themselves: usize,
    self_calls: Vec<SelfCall>,
    /// The places of the subject where a refinement is proved, with the
    /// refinement.
    refine_sites: &'p [(usize, usize)],
    /// `length` of a text is read (SPEC.md §7.23.7).
    uses_length: bool,
    /// `trim` of a text is read (SPEC.md §7.23.8).
    uses_trim: bool,
    /// The orders of texts the unit reads (SPEC.md §7.17.7).
    orders: BTreeSet<Order>,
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
    funs: Declared<usize>,
    /// What stands for the functions kept in fields that are not known
    /// (SPEC.md §7.50.6): for a part of the result of each kept type, a
    /// function of the arguments and of the function kept, with the sorts
    /// it takes and the sort it gives.
    kept_funs: Vec<(String, Vec<&'static str>, &'static str)>,
    /// The lists inside items of lists made so far, by name and the
    /// positions of the item they are in.
    inner_lists: HashMap<(String, Vec<String>), usize>,
    /// The lists made from others, by the parts they are made of (`one_list`).
    made_lists: HashMap<ListParts, Vec<usize>>,
    /// How many items each of those has.
    made_counts: HashMap<usize, String>,
    /// The lists `renamed_list` made: of which, what for what, since when.
    renamed_lists: HashMap<(usize, String, String, usize), usize>,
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
    /// The sums of `Decimal`s that loops left, each with what was added as the
    /// loop wrote it, which its digits follow from (`Unit::summed`); none where
    /// two loops left one term.
    sums_added: HashMap<String, Option<String>>,
    /// Of the functions that are not known and were read as another type, by
    /// their tag: the function that calls one, and what it was.
    read_functions: HashMap<String, (usize, Sym)>,
    /// The functions that call one read as another type.
    calls_read: HashSet<usize>,
    /// What a function read where it was written is being named (`any`).
    inside_function: bool,
    /// How many calls were read by their arguments alone ([`Self::alone_call`]).
    alone_calls: usize,
    /// Whether what calls give is read for every item of a list ([`Self::every_item`]).
    calls_in_items: bool,
    /// How many calls around this one are read apart (`APART`).
    apart: usize,
    /// What stands for a list given to an unknown kept function, by its
    /// number among `lists`: the same list, the same term.
    kept_lists: Vec<(usize, String)>,
    /// What stands for each list that something stands for.
    list_terms: HashMap<usize, String>,
    /// Names for the long ones of those, each a function of the positions it reads: a
    /// list that is one of two made from the same list is told with that one's name.
    long_lists: Vec<(String, Vec<String>, String)>,
    /// The call that made a list that a loop makes, and where in what it gave
    /// the list is: that tells it apart.
    made_by: HashMap<usize, MadeBy>,
    /// What each unknown kept function was given, where there is a list in it.
    lists_given: HashMap<String, Vec<Vec<Sym>>>,
    /// Two of `lists` that were compared, by their numbers, and the formula that
    /// says that they are equal: a function that is not known gives the same
    /// for both then (SPEC.md §7.46.14).
    same_lists: Vec<(usize, usize, String)>,
    /// What the lists being compared hold, the outermost first: a value may hold
    /// a list of its own type, at any depth.
    items_compared: Vec<Ty>,
    /// What the items of lists were made into, for `list_term`.
    items_made: Vec<Expr>,
    /// The calls of functions read through so far, outside any reading
    /// "for every position", with their arguments and results: the same
    /// function on the same arguments gives the same result (SPEC.md
    /// §7.43.5).
    calls: Vec<Call>,
    /// What is one value with what an earlier call gave, by that.
    one_value: OneValue,
    /// Those of `calls` that may be the same, by `glance`.
    calls_by: HashMap<u64, Vec<usize>>,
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
    found: Vec<(String, String, (String, String))>,
    /// The lists read as an aggregate's or an entity's own, each with the
    /// conditions it was read under: no two of their entities have one
    /// identity there (SPEC.md §7.14.1).
    own: Vec<(usize, String)>,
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
    /// In a run on an example, how many loops were read for any number of rounds, as too
    /// many were run before them.
    not_run: usize,
    /// The items of lists read again after those rounds, at most `UNROLLED_ITEMS`.
    unrolled_items: usize,
    /// In how many loops that are read this way it is.
    unrolling: usize,
    /// The items of `ListDef::Rounded` lists named so far, by list and
    /// position, with whether reading them needed a value about which
    /// nothing is known.
    rounded: HashMap<(usize, String), (Sym, bool)>,
    reading: Reading,
    /// The `Int` terms that `defined` gave a name of its own, by name, so
    /// that the numbers a name can be are known (`bounds`).
    named_ints: HashMap<String, String>,
    /// The name of each part of what a line left, with the term it stands for, by
    /// that term with one name for what is one value, and the rounds it is read in.
    round_values: HashMap<(String, Vec<String>), (String, String)>,
    /// The rounds of the loops read exactly that are going on (§7.46.7),
    /// outermost first: what a command answers in one of them is a
    /// function of them (SPEC.md §7.46.9).
    rounds: Vec<String>,
    /// Facts stated for every such round: they hold in each.
    round_facts: Vec<Stated>,
    /// The names every reading of a loop shares.
    shared: Shared,
    /// The lists loops read exactly appended to, outside other rounds.
    picked_lists: Vec<PickedList>,
    /// Those of which there is one for each round of the loops they are in, with what
    /// binds those rounds.
    lists_in_rounds: Vec<(PickedList, String)>,
    /// Those of them that were compared.
    seen: rounds::Seen,
    /// What compares lists for every position, to be compared once all it reads is
    /// named, and how many obligations there were.
    later: Vec<(String, usize)>,
    /// How many items the longest list has that is written out and compared with
    /// one that is not.
    written_out: usize,
    /// The names each list a loop read exactly has (`rank`, `place`,
    /// `appended`, `before`, `kept prefix`).
    families: Vec<Vec<String>>,
    /// Whether what the body is given may be anything, or is an example.
    inputs: example::Inputs,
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
    merged: Vec<(String, usize)>,
    /// Those not proved of lists that are compared, where their premise holds:
    /// what is known on the way to a comparison may say it does.
    merged_where: Vec<(String, usize, bool)>,
    /// The long terms given a name of their own, in the search for a run
    /// (SPEC.md §7.47): there each call reads every part of the aggregate
    /// the call before it left several times, so the terms written out
    /// would grow by a factor with every call. `None` in a proof: its
    /// script is what Lean re-checks.
    named: Option<Named>,
    /// What is found of what always fails, when the body is read for that
    /// (SPEC.md §7.62).
    failing: Option<Box<failing::Failing>>,
    /// Which rules are stated, for whether some contradict each other.
    rules: contradict::Rules,
    /// The places of a rule that is read for that.
    rule_sites: Option<(&'p str, &'p [Span])>,
    /// The tests of the `if`s read in the rounds of loops, each with the round.
    tests: Vec<(String, String)>,
    /// Whether what follows an `if` is read to see what it needs, and not as
    /// a part of the run: then nothing that comes later is known to hold.
    foresees: bool,
    /// What is known where `if`s end, when each is settled before the next
    /// (SPEC.md §7.19.8).
    joins: Option<joins::Joins<'p>>,
    /// What calls in rounds gave that says something of whole lists, each with
    /// what names it: the function on its arguments.
    named_calls: Vec<NamedCall>,
    read_calls: Vec<ReadCall>,
    /// The functions, each the first that is alike, that were called for every
    /// round of a loop or item of a list, and what they gave could not be said by
    /// their arguments: what any call of one gave is to be known. With whether one was
    /// met on its arguments alone.
    met: HashMap<usize, bool>,
    /// Whether each call of a function outside any round is compared with those of it
    /// before: other terms may stand for the same values (`if a = b`). That is much to
    /// know, so only what is not proved without it is read so ([`Compared`]).
    compares_calls: bool,
    /// Whether there were two to compare.
    compared_calls: bool,
    /// The body that is read where what a function it calls calls in its turn is a value
    /// of which only its arguments are known, if that has a loop
    /// ([`joins::Reading::Kept`]).
    keeps_calls: Option<&'p Function>,
    /// Whether one was kept so in a reading "for every position".
    kept_for_every: bool,
    /// What is known of what the program's constants hold.
    constants: Constants,
    /// Those met of which nothing is known ([`Constants::Values`]).
    unknown_constants: Vec<usize>,
    /// What the body is given, and what its constants hold, by their names.
    given: open::Given,
}

/// The terms named so far, by what they say, and their definitions in
/// order: a name, the positions it is a function of, its sort and the term.
#[derive(Clone, Default)]
struct Named {
    terms: HashMap<String, String>,
    definitions: Vec<(String, Vec<String>, &'static str, String)>,
}

/// The terms that `sym` is made of; of a list whose items are not all known, how
/// many it has.
fn terms_of<'a>(sym: &'a Sym, out: &mut Vec<&'a str>) {
    match sym {
        Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) | Sym::Items(t, _) => out.push(t),
        Sym::Record(_, parts) => parts.iter().for_each(|p| terms_of(p, out)),
        Sym::List(items) => items.iter().for_each(|p| terms_of(p, out)),
        Sym::Option { some, value } => {
            out.push(some);
            terms_of(value, out);
        }
        Sym::Choice { tag, cases } => {
            out.push(tag);
            cases.iter().for_each(|p| terms_of(p, out));
        }
        Sym::Entity {
            fields, tags, held, ..
        } => {
            out.extend(tags.iter().map(String::as_str));
            fields.iter().chain(held).for_each(|p| terms_of(p, out));
        }
    }
}

/// How long a term is at least that is given a name (`Unit::named_term`).
const LONG_TERM: usize = 100;

/// What the names of tests in rounds begin with (`Unit::tested`).
const TESTED: &str = "the test";

/// How long a term may be: a longer one is read as some value.
const MAX_TERM: usize = 50_000;

/// The same where only what is quick to prove is looked for (`Sums::quick`).
const QUICK_TERM: usize = 5_000;

/// How long a term a line left is at least that its parts are given names
/// (`Unit::joined`).
const LONG_JOINED: usize = 400;

/// How many names for one of several numbers an end of a loop's rounds is
/// spelled out by at most
/// (`Unit::spelled`).
const MOST_ENDS: usize = 4;

/// From how many changes of a list on a line leaves it named.
const LONG_CHANGES: usize = 4;

/// The names written `|name|` in `text`, each once, in order.
fn names_in(text: &str) -> Vec<&str> {
    let mut seen: HashSet<&str> = HashSet::new();
    names_of(text).filter(|name| seen.insert(name)).collect()
}

/// The names written `|name|` in `text`, as often as they are, in order.
fn names_of(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    std::iter::from_fn(move || {
        let from = rest.find('|')?;
        let to = from + rest[from + 1..].find('|')? + 2;
        let name = &rest[from..to];
        rest = &rest[to..];
        Some(name)
    })
}

/// A call of a function read through, outside any reading "for every
/// position" (`Prover::calls`).
#[derive(Clone)]
struct Call {
    function: usize,
    args: Vec<Sym>,
    result: Sym,
    /// The conditions under which it was read (`guards`), and in which rounds of
    /// loops (`rounds`): every fact its reading stated holds where those do. There a
    /// later call of the same function on the same arguments is its result again,
    /// without reading the body once more.
    guards: Vec<String>,
    rounds: Vec<String>,
    /// Whether reading the body needed a value about which nothing is
    /// known, and whether it left something open (`approximate`, `loose`).
    approximate: bool,
    loose: bool,
}

/// A lemma about two lists loops over the same rounds appended to: where
/// `premise` holds, `conclusion` does, proved from the facts that name
/// only `want`. Obligation `from` and later ones may use it: the calls in
/// those loops ended well there (SPEC.md §7.60.7).
#[derive(Clone)]
struct Merge {
    from: usize,
    premise: String,
    conclusion: String,
    want: Vec<String>,
    /// Whether the lists are compared with `=`.
    compared: bool,
}

/// The parts of `goal` that must each hold: of `and`, and of `if c then
/// false else x` (`(not c)` and `x`) and `if c then x else false`, as the
/// formulas are written (SPEC.md §7.46.9). One part when it is not several;
/// `true` is no part, as it asks nothing.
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
        if !matches!(s, S::Atom(a) if a == "true") {
            out.push(sums::print(s));
        }
    }
    let Some(parsed) = sums::parse(goal) else {
        return vec![goal.to_string()];
    };
    let mut out = Vec::new();
    walk(&parsed, &mut out);
    out
}

/// The names of lists loops read exactly made (`rank`, `place`, `appended`,
/// `before`, `kept prefix`) that `text` reads.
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

/// Whether `text` reads a name that stands for what a loop made or found.
fn made_by_loops(text: &str) -> bool {
    const KINDS: [&str; 9] = [
        "rank ",
        "place ",
        "appended ",
        "before ",
        "kept prefix ",
        "found ",
        "spot ",
        "sum ",
        "first ",
    ];
    (text.split('|').skip(1).step_by(2)).any(|name| KINDS.iter().any(|k| name.starts_with(k)))
}

/// The most rounds of loops one proof reads one by one (SPEC.md §7.42.6):
/// past that, a loop is read as for any numbers.
const UNROLLED: usize = 100_000;

/// The most items of lists that are read again after those rounds: a list that grows with
/// every round makes each of them longer than the one before.
const UNROLLED_ITEMS: usize = 2_000_000;

/// How many loops may be read for any number of rounds in a run on an example.
const NOT_RUN: usize = 1000;

/// How many items are copied, where a list keeps what another was, in the time that one
/// is read again.
const COPIED: usize = 32;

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
    let mut at = 0;
    match folded(term, &mut at) {
        Some(part) if at == term.len() => match part {
            Piece::Int(n) => Folded::Int(n),
            Piece::Bool(b) => Folded::Bool(b),
            Piece::Term(t) => Folded::Term(t.into_owned()),
        },
        _ => Folded::Term(term.to_string()),
    }
}

/// A part of a term, folded: a term nothing was worked out in is still the
/// text it was read from.
enum Piece<'t> {
    Int(i128),
    Bool(bool),
    Term(Cow<'t, str>),
}

/// The end of the name, literal or parenthesized term at `at` of `text`;
/// `None` where its parentheses do not match.
fn end_of(text: &str, at: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let (mut i, mut depth) = (at, 0usize);
    while let Some(b) = bytes.get(i) {
        match b {
            b'|' => i += 1 + text[i + 1..].find('|')?,
            b'(' => depth += 1,
            b')' if depth == 0 => break,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            b' ' if depth == 0 => break,
            _ => {}
        }
        i += 1;
    }
    (depth == 0 && i > at).then_some(i)
}

/// The term of `text` at `at`, folded, `at` moved past it: read once, from
/// its start to its end. `None` where its parentheses do not match.
fn folded<'t>(text: &'t str, at: &mut usize) -> Option<Piece<'t>> {
    let start = *at;
    if !text[start..].starts_with('(') {
        *at = end_of(text, start)?;
        let name = &text[start..*at];
        return Some(match name {
            "true" => Piece::Bool(true),
            "false" => Piece::Bool(false),
            _ => match name.parse::<i128>() {
                Ok(n) => Piece::Int(n),
                Err(_) => Piece::Term(Cow::Borrowed(name)),
            },
        });
    }
    let spaces = |at: &mut usize| *at += text[*at..].len() - text[*at..].trim_start().len();
    *at += 1;
    spaces(at);
    let after = end_of(text, *at)?;
    let op = &text[*at..after];
    *at = after;
    let mut args: Vec<Piece<'t>> = Vec::new();
    // Whether each argument is the text it was read from.
    let mut same = true;
    loop {
        spaces(at);
        if text[*at..].starts_with(')') {
            *at += 1;
            break;
        }
        let from = *at;
        let arg = folded(text, at)?;
        same &= match &arg {
            Piece::Term(Cow::Borrowed(t)) => *t == &text[from..*at],
            Piece::Term(Cow::Owned(_)) => false,
            Piece::Int(_) | Piece::Bool(_) => !text[from..].starts_with('('),
        };
        args.push(arg);
    }
    let whole = &text[start..*at];
    if op == "ite"
        && args.len() == 3
        && let Piece::Bool(b) = args[0]
    {
        return args.into_iter().nth(if b { 1 } else { 2 });
    }
    let ints: Option<Vec<i128>> = args
        .iter()
        .map(|f| match f {
            Piece::Int(n) => Some(*n),
            _ => None,
        })
        .collect();
    let bools: Option<Vec<bool>> = args
        .iter()
        .map(|f| match f {
            Piece::Bool(b) => Some(*b),
            _ => None,
        })
        .collect();
    let decided = match (op, ints.as_deref(), bools.as_deref()) {
        ("+", Some(n), _) if !n.is_empty() => n
            .iter()
            .try_fold(0i128, |a, b| a.checked_add(*b))
            .map(Piece::Int),
        ("-", Some([a]), _) => a.checked_neg().map(Piece::Int),
        ("-", Some([a, rest @ ..]), _) if !rest.is_empty() => rest
            .iter()
            .try_fold(*a, |acc, b| acc.checked_sub(*b))
            .map(Piece::Int),
        ("*", Some(n), _) if !n.is_empty() => n
            .iter()
            .try_fold(1i128, |a, b| a.checked_mul(*b))
            .map(Piece::Int),
        ("=", Some([a, b]), _) => Some(Piece::Bool(a == b)),
        ("=", _, Some([a, b])) => Some(Piece::Bool(a == b)),
        ("distinct", Some([a, b]), _) => Some(Piece::Bool(a != b)),
        ("<", Some([a, b]), _) => Some(Piece::Bool(a < b)),
        ("<=", Some([a, b]), _) => Some(Piece::Bool(a <= b)),
        (">", Some([a, b]), _) => Some(Piece::Bool(a > b)),
        (">=", Some([a, b]), _) => Some(Piece::Bool(a >= b)),
        ("not", _, Some([a])) => Some(Piece::Bool(!a)),
        ("=>", _, Some([a, b])) => Some(Piece::Bool(!a || *b)),
        _ => None,
    };
    if let Some(decided) = decided {
        return Some(decided);
    }
    // `and` / `or`: decided by one operand, or by all of them.
    let all_bool = |f: &Piece<'_>, v: bool| matches!(f, Piece::Bool(b) if *b == v);
    match op {
        "and" if args.iter().any(|f| all_bool(f, false)) => return Some(Piece::Bool(false)),
        "and" if args.iter().all(|f| all_bool(f, true)) => return Some(Piece::Bool(true)),
        "or" if args.iter().any(|f| all_bool(f, true)) => return Some(Piece::Bool(true)),
        "or" if args.iter().all(|f| all_bool(f, false)) => return Some(Piece::Bool(false)),
        _ => {}
    }
    if same {
        return Some(Piece::Term(Cow::Borrowed(whole)));
    }
    let mut out = format!("({op}");
    for arg in args {
        out.push(' ');
        out.push_str(&match arg {
            Piece::Int(n) => Folded::Int(n).term(),
            Piece::Bool(b) => b.to_string(),
            Piece::Term(t) => t.into_owned(),
        });
    }
    out.push(')');
    Some(Piece::Term(Cow::Owned(out)))
}

/// A function where nothing reads it. One without cases is a term of its own,
/// its tag (`Unit::one_term`).
fn no_function() -> Sym {
    Sym::Choice {
        tag: "0".to_string(),
        cases: Vec::new(),
    }
}

/// A call in a round of a loop, by what it gave and by its arguments
/// (SPEC.md §7.43.5).
#[derive(Debug, Clone)]
struct NamedCall {
    /// The first function that is alike.
    function: usize,
    /// The rounds it was read in.
    rounds: Vec<String>,
    /// The first obligation it may help to prove.
    from: usize,
    /// What its body gives and the function on its arguments, where it is a test
    /// of whole lists in a round.
    test: Option<(String, String)>,
    /// That the two are the same.
    tie: String,
    /// Its arguments as terms, with their sorts, where it is in no round.
    args: Vec<(&'static str, String)>,
    /// What its body gives, as its arguments are.
    gives: Vec<(&'static str, String)>,
}

/// That the parts of two values of a type are the same; `None` where they have others.
fn same_parts(a: &[(&str, String)], b: &[(&str, String)]) -> Option<String> {
    let parts = || a.iter().zip(b);
    (a.len() == b.len() && parts().all(|(a, b)| a.0 == b.0)).then(|| {
        let same: String = (parts().filter(|(a, b)| a != b))
            .map(|(a, b)| format!(" (= {} {})", a.1, b.1))
            .collect();
        format!("(and true{same})")
    })
}

/// The terms, the names in them and the lists of what a call gave that an earlier
/// call, of the same function on the same arguments, gave as others: each by the
/// first.
#[derive(Debug, Clone, Default)]
struct OneValue {
    terms: HashMap<String, String>,
    lists: HashMap<usize, usize>,
}

impl OneValue {
    /// Notes that the term `later` is `first`: name by name where the two are
    /// written the same but for their names, since the second reading of a body names
    /// what the first did.
    fn note_term(&mut self, first: &str, later: &str) {
        if first == later || !later.contains('|') {
            return;
        }
        let first = self.term(first);
        let shape = |term: &str| {
            term.split('|')
                .step_by(2)
                .map(str::to_string)
                .collect::<Vec<_>>()
        };
        if names_of(later).next() != Some(later) && shape(&first) == shape(later) {
            for (first, later) in names_of(&first).zip(names_of(later)) {
                if first != later {
                    (self.terms.entry(later.to_string())).or_insert_with(|| first.to_string());
                }
            }
        } else {
            self.terms.entry(later.to_string()).or_insert(first);
        }
    }

    /// `term` with each name in it by the first that is one with it.
    fn term(&self, term: &str) -> String {
        if let Some(first) = self.terms.get(term) {
            return first.clone();
        }
        if self.terms.is_empty() || !names_of(term).any(|name| self.terms.contains_key(name)) {
            return term.to_string();
        }
        let mut out = String::new();
        let mut rest = term;
        for name in names_of(term) {
            let at = rest.find('|').expect("the name is there");
            out += &rest[..at];
            out += self.terms.get(name).map_or(name, |first| first);
            rest = &rest[at + name.len()..];
        }
        out + rest
    }

    fn list(&self, list: usize) -> usize {
        *self.lists.get(&list).unwrap_or(&list)
    }

    /// How a list is made, with each part of it by the first that is one with it.
    fn made(&self, def: &ListDef) -> ListDef {
        match def.clone() {
            ListDef::Append { of, count, item } => ListDef::Append {
                of: of.map(|of| self.list(of)),
                count: self.term(&count),
                item: self.first(&item),
            },
            ListDef::Set { of, position, item } => ListDef::Set {
                of: self.list(of),
                position: self.term(&position),
                item: self.first(&item),
            },
            ListDef::RemoveAt {
                of,
                position,
                count,
            } => ListDef::RemoveAt {
                of: self.list(of),
                position: self.term(&position),
                count: self.term(&count),
            },
            ListDef::Map { of, element, item } => ListDef::Map {
                of: self.list(of),
                element,
                item,
            },
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => ListDef::Choose {
                cond: self.term(&cond),
                then: self.list(then),
                otherwise: self.list(otherwise),
            },
            ListDef::Rounded(of) => ListDef::Rounded(self.list(of)),
            ListDef::First(of) => ListDef::First(self.list(of)),
            ListDef::Known(items) => {
                ListDef::Known(Rc::new(items.iter().map(|i| self.first(i)).collect()))
            }
            own @ (ListDef::Named(..) | ListDef::Walked { .. } | ListDef::Picked { .. }) => own,
        }
    }

    /// Notes that `later` is `first`. `digits` tells which terms of a `Decimal`
    /// are always a number with the same digits.
    fn note(&mut self, first: &Sym, later: &Sym, digits: &impl Fn(&str) -> bool) {
        let mut term = |first: &str, later: &str| self.note_term(first, later);
        let mut each: Vec<(&Sym, &Sym)> = Vec::new();
        match (first, later) {
            (Sym::Bool(a), Sym::Bool(b))
            | (Sym::Int(a), Sym::Int(b))
            | (Sym::Text(a), Sym::Text(b)) => term(a, b),
            (Sym::Dec(a), Sym::Dec(b)) if digits(a) && digits(b) => term(a, b),
            (Sym::List(x), Sym::List(y)) if x.len() == y.len() => {
                each.extend(x.iter().zip(y.iter()));
            }
            (
                Sym::Entity {
                    entity: e,
                    fields: x,
                    tags: a,
                    held: h,
                },
                Sym::Entity {
                    entity: f,
                    fields: y,
                    tags: b,
                    held: i,
                },
            ) if e == f => {
                a.iter().zip(b).for_each(|(a, b)| term(a, b));
                each.extend(x.iter().chain(h).zip(y.iter().chain(i)));
            }
            (Sym::Record(v, x), Sym::Record(w, y)) if v == w => each.extend(x.iter().zip(y)),
            (Sym::Option { some: a, value: x }, Sym::Option { some: b, value: y }) => {
                term(a, b);
                each.push((x, y));
            }
            (Sym::Choice { tag: a, cases: x }, Sym::Choice { tag: b, cases: y })
                if x.len() == y.len() =>
            {
                term(a, b);
                each.extend(x.iter().zip(y));
            }
            (Sym::Items(a, Some(k)), Sym::Items(b, Some(l))) => {
                term(a, b);
                if k != l {
                    let k = self.list(*k);
                    self.lists.entry(*l).or_insert(k);
                }
            }
            _ => {}
        }
        each.into_iter().for_each(|(a, b)| self.note(a, b, digits));
    }

    /// `sym` with each part of it by the first that is one with it.
    fn first(&self, sym: &Sym) -> Sym {
        let term = |t: &String| self.term(t);
        let all = |of: &[Sym]| of.iter().map(|s| self.first(s)).collect();
        match sym {
            _ if self.terms.is_empty() && self.lists.is_empty() => sym.clone(),
            Sym::Bool(t) => Sym::Bool(term(t)),
            Sym::Int(t) => Sym::Int(term(t)),
            Sym::Text(t) => Sym::Text(term(t)),
            Sym::Items(count, list) => Sym::Items(term(count), list.map(|l| self.list(l))),
            Sym::Record(value, parts) => Sym::Record(*value, all(parts)),
            Sym::Option { some, value } => Sym::Option {
                some: term(some),
                value: Box::new(self.first(value)),
            },
            Sym::Choice { tag, cases } => Sym::Choice {
                tag: term(tag),
                cases: all(cases),
            },
            Sym::Dec(t) => Sym::Dec(term(t)),
            Sym::List(items) => match all(items) {
                same if same == items.items => sym.clone(),
                others => Sym::List(Rc::new(others.into())),
            },
            Sym::Entity {
                entity,
                fields,
                tags,
                held,
            } => Sym::Entity {
                entity: *entity,
                fields: all(fields),
                tags: tags.iter().map(term).collect(),
                held: all(held),
            },
        }
    }
}

/// Where a list was made (`Unit::made_by`): by the call of `function` on `args`,
/// at `place` in the fields of what it gave.
#[derive(Debug, Clone)]
struct MadeBy {
    function: usize,
    args: Vec<Sym>,
    place: Vec<usize>,
}

/// A call read outside any round, to be named where its function is met in one
/// (`Unit::met`).
#[derive(Debug, Clone)]
struct ReadCall {
    function: usize,
    args: Vec<Sym>,
    result: Sym,
    from: usize,
}

/// A number for a call of `function` on `args`: the same for two that are the
/// same (`Unit::identical`), and mostly another for two that are not. Of a list
/// written out it reads the first and the last item, so that a call costs no
/// more for a longer one, and of a value only its first [`PARTS`] parts.
fn glance(function: usize, args: &[Sym]) -> u64 {
    fn of(sym: &Sym, to: &mut DefaultHasher, left: &mut usize) {
        let Some(after) = left.checked_sub(1) else {
            return;
        };
        *left = after;
        let text = |t: &str, to: &mut DefaultHasher| {
            t.len().hash(to);
            let bytes = t.as_bytes();
            bytes[..bytes.len().min(GLANCE)].hash(to);
            bytes[bytes.len().saturating_sub(GLANCE)..].hash(to);
        };
        match sym {
            Sym::Bool(t) | Sym::Int(t) | Sym::Text(t) | Sym::Items(t, _) => text(t, to),
            Sym::Dec(_) => {}
            Sym::Option { some, value } => {
                text(some, to);
                of(value, to, left);
            }
            Sym::Choice { tag, cases } => {
                text(tag, to);
                cases.iter().for_each(|c| of(c, to, left));
            }
            Sym::Record(value, parts) => {
                value.hash(to);
                parts.iter().for_each(|p| of(p, to, left));
            }
            Sym::Entity { tags, fields, .. } => {
                tags.iter().for_each(|t| text(t, to));
                fields.iter().for_each(|f| of(f, to, left));
            }
            Sym::List(items) => {
                items.len().hash(to);
                (items.first().into_iter())
                    .chain(items[..].get(1..).and_then(<[Sym]>::last))
                    .for_each(|i| of(i, to, left));
            }
        }
    }
    let mut to = DefaultHasher::new();
    function.hash(&mut to);
    args.iter().for_each(|a| of(a, &mut to, &mut PARTS.clone()));
    to.finish()
}

/// How many parts of a value `glance` reads: one that holds the same part twice, and
/// that the same, has twice as many for each.
const PARTS: usize = 500;

/// How much of the start and the end of a term `glance` reads.
const GLANCE: usize = 64;

/// `script` with each part of what it asserts that is what one of `calls`
/// gave, in any round, written as that call. `None` where there is none.
fn with_calls(script: &str, calls: &[NamedCall]) -> Option<String> {
    use sums::S;
    type Rounds<'a> = HashMap<&'a str, &'a S>;
    fn same<'a>(of: &'a S, is: &'a S, call: &'a NamedCall, rounds: &mut Rounds<'a>) -> bool {
        match (of, is) {
            (S::Atom(a), _) if call.rounds.contains(a) => match rounds.get(a.as_str()) {
                Some(round) => *round == is,
                None => rounds.insert(a, is).is_none(),
            },
            (S::Atom(a), S::Atom(b)) => a == b,
            (S::List(a), S::List(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b, call, rounds))
            }
            _ => false,
        }
    }
    type Test<'a> = (S, S, &'a NamedCall);
    /// `name` with what each round of the call is here, all at once; `None` where
    /// the body does not say what one is.
    fn there(name: &S, call: &NamedCall, rounds: &Rounds<'_>) -> Option<S> {
        Some(match name {
            S::Atom(a) if call.rounds.contains(a) => (*rounds.get(a.as_str())?).clone(),
            S::Atom(_) => name.clone(),
            S::List(items) => {
                let items = items.iter().map(|s| there(s, call, rounds));
                S::List(items.collect::<Option<_>>()?)
            }
        })
    }
    fn within(s: &S, calls: &[Test<'_>], found: &mut bool) -> String {
        for (body, name, call) in calls {
            let mut rounds = HashMap::new();
            if same(body, s, call, &mut rounds)
                && let Some(name) = there(name, call, &rounds)
            {
                *found = true;
                return sums::print(&name);
            }
        }
        match s {
            S::Atom(a) => a.clone(),
            S::List(items) => {
                let items: Vec<String> = items.iter().map(|s| within(s, calls, found)).collect();
                format!("({})", items.join(" "))
            }
        }
    }
    let calls: Vec<Test<'_>> = (calls.iter())
        .filter_map(|call| {
            let (body, name) = call.test.as_ref()?;
            Some((sums::parse(body)?, sums::parse(name)?, call))
        })
        .collect();
    let mut found = false;
    let mut out = String::with_capacity(script.len());
    for line in script.lines() {
        let named = (line
            .starts_with("(assert ")
            .then(|| sums::parse(line))
            .flatten())
        .map(|line| within(&line, &calls, &mut found));
        out.push_str(named.as_deref().unwrap_or(line));
        out.push('\n');
    }
    found.then_some(out)
}

/// How a reading reads what is made of nothing (a constant, a function without
/// parameters) and holds a list: that may be large.
#[derive(Debug, Clone, Default)]
enum Constants {
    /// As a value of its type that is the same each time: these, by their place
    /// among the functions, and nothing of any other.
    Values(Vec<usize>),
    /// As what it holds.
    #[default]
    Read,
}

/// A function being read, and what it is given; nothing for the one that is
/// proved.
#[derive(Debug, Clone)]
struct Entered {
    function: usize,
    args: Vec<Sym>,
}

impl Entered {
    fn whole(function: usize) -> Self {
        let args = Vec::new();
        Entered { function, args }
    }
}

/// How many calls a proof reads inside themselves for values written out
/// part by part.
const READ_INSIDE_THEMSELVES: usize = 1000;

/// How often a function that is a value, or a lambda, is read inside itself: a
/// function made of functions (`twice(twice(f))`) ends, but may be large.
const CALLS_THROUGH_FUNCTIONS: usize = 16;

/// How deep the calls of one of several known functions are read apart, each
/// inside the one before: every one doubles what is read.
const APART: usize = 6;

/// How many parts a function may hold that is read as what it is. One that may
/// be one of two functions, each of which holds one that may be one of two,
/// and so on, has more with every step.
const LARGE_FUNCTION: usize = 2000;

/// Whether `sym` has no more parts than are `left`.
fn within(sym: &Sym, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match sym {
        Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) | Sym::Items(..) => true,
        Sym::Option { value, .. } => within(value, left),
        Sym::List(items) => items.iter().all(|s| within(s, left)),
        Sym::Record(_, parts) | Sym::Choice { cases: parts, .. } => {
            parts.iter().all(|s| within(s, left))
        }
        Sym::Entity { fields, held, .. } => fields.iter().chain(held).all(|s| within(s, left)),
    }
}

/// The condition and the two sides of a tag that is one of several numbers by
/// tests alone; `None` for one that anything else is part of.
fn one_of_known(tag: &str) -> Option<(String, String, String)> {
    let known = |t: &str| t.parse::<usize>().is_ok() || one_of_known(t).is_some();
    let inner = tag.strip_prefix("(ite ")?.strip_suffix(')')?;
    let mut parts = Vec::new();
    let (mut depth, mut quoted, mut from) = (0, false, 0);
    for (i, c) in inner.char_indices() {
        match c {
            '|' => quoted = !quoted,
            _ if quoted => {}
            '(' => depth += 1,
            ')' => depth -= 1,
            ' ' if depth == 0 => {
                parts.push(&inner[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&inner[from..]);
    let [cond, then, otherwise] = parts[..] else {
        return None;
    };
    (known(then) && known(otherwise))
        .then(|| (cond.to_string(), then.to_string(), otherwise.to_string()))
}

/// Whether every part of `sym` is a name or a literal, so that `defined`
/// leaves it as it is.
fn settled(sym: &Sym) -> bool {
    let leaf = |t: &String| !t.starts_with('(') || literal(t).is_some();
    match sym {
        Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => leaf(t),
        Sym::Record(_, parts) => parts.iter().all(settled),
        Sym::Option { some, value } => leaf(some) && settled(value),
        Sym::List(items) => items.settled(),
        Sym::Items(count, of) => leaf(count) && of.is_none(),
        Sym::Choice { tag, cases } => leaf(tag) && cases.iter().all(settled),
        Sym::Entity {
            fields, tags, held, ..
        } => fields.iter().chain(held).all(settled) && tags.iter().all(leaf),
    }
}

/// The lists a list whose items are known by position is one of, each with
/// items known one by one, and the conditions that say which.
enum OneOf {
    List(Rc<Written>),
    Choice(String, Box<OneOf>, Box<OneOf>),
}

/// The most lists a search is read in one by one.
const MOST_LISTS: usize = 16;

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
    Known(Rc<Written>),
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
    /// Every item of `of`, each an `element`, made into `item`, which reads
    /// the item as parameter 0 and nothing else.
    Map {
        of: usize,
        element: Ty,
        item: Box<Expr>,
    },
    /// Every item what a round of a loop over them made of it (SPEC.md
    /// §7.46.10): the one at a position is `item` with `round` that
    /// position. `since`: the lists made before the loop.
    Walked {
        round: String,
        item: Sym,
        since: usize,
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
    /// The first items of `of`, as many as the count of this one says: what a
    /// loop over them has walked so far (SPEC.md §7.46.16).
    First(usize),
    /// `of` (`None`: no items, or items not known) and after its `count`
    /// items, in order, `item` for each round of a loop that appended it
    /// (SPEC.md §7.46.7): the one at place `j` (from 0) is `item` with
    /// `round` the round `rank(j)` ([`round_at`]). `since`: the lists made
    /// before the loop.
    Picked {
        of: Option<usize>,
        count: String,
        round: String,
        item: Sym,
        rank: String,
        /// Where a round may append several items.
        spot: Option<Spot>,
        /// How many the rounds appended.
        added: String,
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
    /// How many items a round appends.
    size: String,
    /// When it appends one, where that is at most one.
    cond: Option<String>,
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
    /// What `item` reads for its spot, where a round may append several.
    spot: Option<String>,
    /// The loop's body, by where it is: the same loop read again.
    body: usize,
}

/// What tells two lists made from others apart at a glance: how each is made,
/// from which lists, and the terms that say where and how many items it has.
type ListParts = (&'static str, Vec<usize>, Vec<String>);

impl ListDef {
    /// The parts of a list made from others or known one by one; `None` for one
    /// that is a list of its own: by its name, by the rounds of one reading of a
    /// loop, or because some of its items are not known. `size` is how many items
    /// it has.
    fn parts(&self, size: &str) -> Option<ListParts> {
        let (how, of, mut terms) = match self {
            ListDef::Known(items) => ("known", vec![items.len()], Vec::new()),
            ListDef::Append { of, count, item: _ } => {
                if of.is_none() && count != "0" {
                    return None;
                }
                ("append", of.iter().copied().collect(), vec![count.clone()])
            }
            ListDef::Set { of, position, .. } => ("set", vec![*of], vec![position.clone()]),
            ListDef::RemoveAt {
                of,
                position,
                count,
            } => ("remove", vec![*of], vec![position.clone(), count.clone()]),
            ListDef::Map { of, .. } => ("map", vec![*of], Vec::new()),
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => ("choose", vec![*then, *otherwise], vec![cond.clone()]),
            ListDef::Rounded(of) => ("rounded", vec![*of], Vec::new()),
            ListDef::First(of) => ("first", vec![*of], Vec::new()),
            ListDef::Named(..) | ListDef::Walked { .. } | ListDef::Picked { .. } => return None,
        };
        terms.push(size.to_string());
        Some((how, of, terms))
    }
}

/// Which of the items of its round, from 0, each item of a list is, where a
/// round may append several (SPEC.md §7.46.13).
#[derive(Debug, Clone)]
struct Spot {
    /// What the item of a round reads for it.
    name: String,
    /// The function that gives it for a place of the list, as `rank` gives the
    /// round.
    of: String,
}

/// What a round appended to a list (SPEC.md §7.46.13).
struct Appended {
    /// How many items, not below 0.
    size: String,
    /// The one at a spot, from 0, which it reads by its name; `None` where there
    /// are none.
    item: Option<Sym>,
    /// The spots at which one item was appended on its own.
    at: Vec<String>,
}

/// `size` and `more`, neither below 0.
fn plus(size: &str, more: &str) -> String {
    match size {
        "0" => more.to_string(),
        _ => format!("(+ {size} {more})"),
    }
}

/// When something of size `size` has an item, where its text says that it has at
/// most one: a condition.
fn at_most_one(size: &str) -> Option<String> {
    match size {
        "0" => return Some("false".to_string()),
        "1" => return Some("true".to_string()),
        _ => {}
    }
    let parts = parts(size)?;
    let ["ite", cond, a, b] = parts.as_slice() else {
        return None;
    };
    let (a, b) = (at_most_one(a)?, at_most_one(b)?);
    Some(match (a.as_str(), b.as_str()) {
        ("true", "false") => cond.to_string(),
        ("false", "true") => format!("(not {cond})"),
        _ if a == b => a,
        _ => format!("(ite {cond} {a} {b})"),
    })
}

/// The round that appended the item at place `j` of a list (from 0): `rank`
/// applied to it. Where every round appends, `rank` is `+ from`.
fn round_at(rank: &str, j: &str) -> String {
    match rank {
        "+ 0" => j.to_string(),
        _ => format!("({rank} {j})"),
    }
}

/// Whether `term` is how many of something there are, so not below 0, by how
/// it is written: a number of the program may be below 0. `counts`: names
/// that stand for such a term.
fn is_count(term: &str, counts: &HashSet<String>) -> bool {
    let also = |term: &str| is_count(term, counts);
    match parts(term).as_deref() {
        None => {
            let kinds = ["|count(", "|appended "];
            kinds.iter().any(|kind| term.starts_with(kind))
                || counts.contains(term)
                || literal(term).is_some_and(|n| n >= 0)
        }
        Some(["+", all @ ..]) => all.iter().all(|term| also(term)),
        Some(["ite", _, a, b]) => also(a) && also(b),
        Some([head, ..]) => head.starts_with('|') && also(head),
        _ => false,
    }
}

/// The terms of `sym`, those of the lists in it but their counts left out.
fn texts(sym: &Sym) -> Vec<String> {
    match sym {
        Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => vec![t.clone()],
        Sym::Record(_, all) => all.iter().flat_map(texts).collect(),
        Sym::List(all) => all.iter().flat_map(texts).collect(),
        Sym::Option { some, value } => [vec![some.clone()], texts(value)].concat(),
        Sym::Items(count, _) => vec![count.clone()],
        Sym::Choice { tag, cases } => {
            [vec![tag.clone()], cases.iter().flat_map(texts).collect()].concat()
        }
        Sym::Entity { fields, tags, .. } => {
            [tags.clone(), fields.iter().flat_map(texts).collect()].concat()
        }
    }
}

/// How many items the list has that the rounds from 0 to `to` go through
/// (`count - 1`); `None` where that may be a number below 0.
fn counted_to(to: &str, counts: &HashSet<String>) -> Option<String> {
    match parts(to)?.as_slice() {
        ["-", count, "1"] if is_count(count, counts) => Some(count.to_string()),
        _ => None,
    }
}

/// The same for the rounds from `from`: `to - (from - 1)`.
fn counted_from(from: i64, to: &str, counts: &HashSet<String>) -> Option<String> {
    let more = 1_i64.checked_sub(from)?;
    let op = if more < 0 { "-" } else { "+" };
    let count = sums::simplest(&format!("({op} {to} {})", more.unsigned_abs()));
    is_count(&count, counts).then_some(count)
}

/// The names a proof declares, in order, each once.
#[derive(Clone)]
struct Declared<T> {
    list: Vec<(String, T, &'static str)>,
    names: HashMap<String, &'static str>,
}

impl<T> Default for Declared<T> {
    fn default() -> Self {
        Declared {
            list: Vec::new(),
            names: HashMap::new(),
        }
    }
}

impl<T> Declared<T> {
    fn has(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    fn sort_of(&self, name: &str) -> Option<&'static str> {
        self.names.get(name).copied()
    }

    fn add(&mut self, name: String, takes: T, sort: &'static str) {
        self.names.insert(name.clone(), sort);
        self.list.push((name, takes, sort));
    }

    fn truncate(&mut self, len: usize) {
        for (name, ..) in self.list.drain(len..) {
            self.names.remove(&name);
        }
    }
}

/// Where a reading "for every position" began: what was declared and
/// assumed then.
struct Mark {
    round_facts: usize,
    ended: usize,
    consts: usize,
    sums: sums::Stated,
    shown: usize,
    extra: usize,
    found: usize,
    later: usize,
    definitions: usize,
    named: usize,
    named_calls: usize,
    read_calls: usize,
    approximate: bool,
    kept_called: bool,
    calls: usize,
    long_lists: usize,
    same_lists: usize,
    to_tell: usize,
}

struct Env<'p> {
    params: Vec<Sym>,
    /// The let slots that have a value so far.
    lets: Vec<Option<Sym>>,
    /// The function whose statements are read, if any.
    function: Option<&'p Function>,
    /// Whether a run does what is read with it, and not only a proof
    /// (`failing`).
    runs: bool,
}

impl<'p> Env<'p> {
    fn copy(&self) -> Env<'p> {
        Env {
            params: self.params.clone(),
            lets: self.lets.clone(),
            function: self.function,
            runs: self.runs,
        }
    }
}

/// The parts of a `for each`.
struct Loop<'a> {
    slot: usize,
    from: &'a Expr,
    to: &'a Expr,
    invariants: &'a [LoopInvariant],
    /// What every round is proved to keep, without anyone writing it (SPEC.md
    /// §7.46.16).
    keeps: &'a [Guess],
    body: &'a [FnStmt],
}

/// What a block returns, and when: `cond` is `true` for a block that
/// returns on every path.
struct Ret {
    cond: String,
    value: Sym,
}

/// The facts on the way to a place, and `new` ones; none where none are kept.
fn with(facts: &Option<Vec<String>>, new: &[&str]) -> Option<Vec<String>> {
    let mut facts = facts.clone()?;
    facts.extend(new.iter().map(|f| f.to_string()));
    Some(facts)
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
        (statement.blocks().into_iter()).for_each(|inner| assigned(inner, out));
        out.extend(statement.sets());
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
    fn new(program: &'p Proving<'p>, refine_sites: &'p [(usize, usize)]) -> Unit<'p> {
        Unit {
            program,
            written: None,
            validating: Vec::new(),
            in_one: false,
            valid_when: None,
            cut: false,
            to_tell: Vec::new(),
            told_by: HashMap::new(),
            same_told: HashMap::new(),
            there: HashMap::new(),
            short_names: HashMap::new(),
            stated_at: HashMap::new(),
            wanted: Vec::new(),
            stating: false,
            far: 0,
            further: Vec::new(),
            said_at: HashMap::new(),
            short_ends: BTreeSet::new(),
            no_short_end: false,
            flat_ends: Default::default(),
            no_end: false,
            unnoted: false,
            short: Checked::default(),
            consts: Declared::default(),
            shown: Vec::new(),
            kept_tags: Vec::new(),
            state_tags: Vec::new(),
            case_tags: Vec::new(),
            text_names: Vec::new(),
            texts: BTreeMap::new(),
            approximate: false,
            called_command: false,
            calls_command: false,
            unknown_entities: false,
            new_entities: false,
            changes_owner: false,
            relies: BTreeMap::new(),
            loose: false,
            fresh: 0,
            obligations: Vec::new(),
            calling: None,
            in_rules: Vec::new(),
            inside: Vec::new(),
            read: apart::Read::default(),
            told: HashMap::new(),
            tries: false,
            keeping: None,
            needless: HashSet::new(),
            guessing: false,
            unkept: false,
            known: Vec::new(),
            unsaid: false,
            left: Vec::new(),
            settled: None,
            asked: HashMap::new(),
            guards: Vec::new(),
            passed: Vec::new(),
            ended: Vec::new(),
            trying: None,
            extra: Vec::new(),
            stack: Vec::new(),
            inside_themselves: 0,
            self_calls: Vec::new(),
            refine_sites,
            uses_length: false,
            uses_trim: false,
            orders: BTreeSet::new(),
            uses_to_int: false,
            folded_texts: false,
            lists: Vec::new(),
            funs: Declared::default(),
            kept_funs: Vec::new(),
            inner_lists: HashMap::new(),
            made_lists: HashMap::new(),
            made_counts: HashMap::new(),
            renamed_lists: HashMap::new(),
            kept_called: false,
            lists_compared: false,
            alone_calls: 0,
            calls_in_items: false,
            kept_tag_terms: HashSet::new(),
            sums_added: HashMap::new(),
            read_functions: HashMap::new(),
            calls_read: (program.functions.iter())
                .filter_map(|f| match f.role {
                    Role::Reads { call } => Some(call),
                    _ => None,
                })
                .collect(),
            inside_function: false,
            apart: 0,
            kept_lists: Vec::new(),
            list_terms: HashMap::new(),
            long_lists: Vec::new(),
            made_by: HashMap::new(),
            lists_given: HashMap::new(),
            same_lists: Vec::new(),
            items_compared: Vec::new(),
            items_made: Vec::new(),
            calls: Vec::new(),
            one_value: OneValue::default(),
            calls_by: HashMap::new(),
            bound_lists: Vec::new(),
            position: Vec::new(),
            bound: 0,
            found: Vec::new(),
            own: Vec::new(),
            definitions: Vec::new(),
            sums: sums::Sums::of(program),
            unrolled: 0,
            not_run: 0,
            unrolled_items: 0,
            unrolling: 0,
            rounded: HashMap::new(),
            named_ints: HashMap::new(),
            round_values: HashMap::new(),
            rounds: Vec::new(),
            round_facts: Vec::new(),
            shared: Shared::default(),
            picked_lists: Vec::new(),
            lists_in_rounds: Vec::new(),
            seen: rounds::Seen::default(),
            later: Vec::new(),
            written_out: 0,
            families: Vec::new(),
            inputs: example::Inputs::Any,
            family_loops: Vec::new(),
            links: Vec::new(),
            merges: Vec::new(),
            merged: Vec::new(),
            merged_where: Vec::new(),
            named: None,
            failing: None,
            rules: contradict::Rules::default(),
            rule_sites: None,
            tests: Vec::new(),
            foresees: false,
            joins: None,
            named_calls: Vec::new(),
            read_calls: Vec::new(),
            met: HashMap::new(),
            compares_calls: false,
            compared_calls: false,
            keeps_calls: None,
            kept_for_every: false,
            constants: Constants::Read,
            unknown_constants: Vec::new(),
            given: open::Given::default(),
            reading: Reading::default(),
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
        let positions = sums::outer(&term);
        for name in names_in(&term) {
            let known = name.starts_with("|each ")
                || name.starts_with("|term ")
                || self.consts.has(name)
                || (self.funs.has(name) && !name.starts_with(changes::MARK));
            if !known {
                return term;
            }
        }
        self.fresh += 1;
        let name = format!("|term {}|", self.fresh);
        let call = match positions.is_empty() {
            true => name.clone(),
            false => format!("({name} {})", positions.join(" ")),
        };
        self.sums.declared(&name, sort);
        let named = self.named.as_mut().expect("the terms are named");
        named.terms.insert(term.clone(), call.clone());
        named.definitions.push((name, positions, sort, term));
        call
    }

    /// How many names there are so far, of values and of terms.
    fn named_so_far(&self) -> (usize, usize, usize) {
        let terms = self.named.as_ref().map_or(0, |n| n.definitions.len());
        (self.consts.list.len(), self.funs.list.len(), terms)
    }

    /// The terms named so far but for the first `from`, as a script defines them.
    fn names_from(&self, from: usize) -> String {
        let mut out = String::new();
        let named = self.named.iter().flat_map(|n| &n.definitions);
        for (name, positions, sort, term) in named.skip(from) {
            let positions: Vec<String> = positions.iter().map(|p| format!("({p} Int)")).collect();
            let _ = writeln!(
                out,
                "(define-fun {name} ({}) {sort} {term})",
                positions.join(" ")
            );
        }
        out
    }

    fn mark(&mut self) -> Mark {
        self.bound += 1;
        self.bound_lists.push(self.lists.len());
        self.stated()
    }

    /// All that is stated and named so far.
    fn stated(&self) -> Mark {
        Mark {
            round_facts: self.round_facts.len(),
            ended: self.ended.len(),
            consts: self.consts.list.len(),
            sums: self.sums.stated(),
            shown: self.shown.len(),
            extra: self.extra.len(),
            found: self.found.len(),
            later: self.later.len(),
            definitions: self.definitions.len(),
            named: self.named.as_ref().map_or(0, |n| n.definitions.len()),
            named_calls: self.named_calls.len(),
            read_calls: self.read_calls.len(),
            kept_called: self.kept_called,
            approximate: self.approximate,
            calls: self.calls.len(),
            long_lists: self.long_lists.len(),
            same_lists: self.same_lists.len(),
            to_tell: self.to_tell.len(),
        }
    }

    /// States what defines a name.
    fn state(&mut self, said: String) {
        self.extra.push(Stated {
            said,
            from: self.obligations.len(),
            learned: false,
            settled: Vec::new(),
        });
    }

    /// States what is so of a value here.
    fn learn(&mut self, said: String) {
        self.state(said);
        self.extra.last_mut().expect("just stated").learned = true;
    }

    /// Whether a run that breaks an obligation given here may be one that
    /// never comes here: what is read is not all that is known, or a
    /// command called before this did not end well.
    fn unsure(&self) -> bool {
        self.approximate || self.called_command
    }

    /// What `read` says of the item at `positions`, one in each of the lists around it,
    /// for all of them that are `there`; and whether it holds for every one
    /// ([`Self::kept`]). Where that took a call whose body cannot be read so
    /// ([`Self::alone_call`]), or names a value of its own, it is read as a round of a
    /// loop over the items: what is named is then a function of the positions, and what
    /// is stated holds at every one (SPEC.md §7.46.24). For a call only once a proof was
    /// not soon found without ([`Items`]): most need no more of it, and
    /// one may be lost among what the calls give.
    fn every_item<T>(
        &mut self,
        positions: &[String],
        there: &[String],
        mut read: impl FnMut(&mut Self) -> T,
    ) -> (T, bool) {
        let (mark, alone) = (self.mark(), self.alone_calls);
        let said = read(self);
        let kept = self.kept(&mark);
        let in_rounds = self.position.is_empty() && self.bound == self.rounds.len();
        let alone = self.alone_calls > alone;
        if kept && alone && self.program.items != Items::InRounds {
            READ_ALONE.set(true);
            return (said, kept);
        }
        if !in_rounds || (kept && !alone) {
            return (said, kept);
        }
        let guards = self.guards.len();
        let marks: Vec<Mark> = (positions.iter())
            .map(|position| {
                let mark = self.mark();
                self.rounds.push(position.clone());
                mark
            })
            .collect();
        self.guards.extend_from_slice(there);
        let around = self.calls_in_items;
        self.calls_in_items |= alone;
        let in_round = read(self);
        self.calls_in_items = around;
        self.guards.truncate(guards);
        let mut holds = true;
        for mark in marks.iter().rev() {
            holds &= self.round_kept(mark);
        }
        match holds {
            true => (in_round, true),
            false => (said, kept),
        }
    }

    /// Ends a reading "for every position". Whether it holds for every
    /// position: it does not when it needed a value about which nothing
    /// is known, or assumed something, since that would be one value, or
    /// one fact, for all positions. Then it is taken back.
    fn kept(&mut self, mark: &Mark) -> bool {
        self.bound -= 1;
        self.bound_lists.pop();
        let kept = self.consts.list.len() == mark.consts
            && self.extra.len() == mark.extra
            && self.approximate == mark.approximate;
        if !kept {
            self.take_back(mark);
        }
        self.tell_wanted();
        kept
    }

    /// Takes back all that was stated and named since `mark`.
    fn take_back(&mut self, mark: &Mark) {
        self.round_facts.truncate(mark.round_facts);
        self.ended.truncate(mark.ended);
        self.consts.truncate(mark.consts);
        self.shown.truncate(mark.shown);
        self.extra.truncate(mark.extra);
        self.found.truncate(mark.found);
        self.later.truncate(mark.later);
        let lists = self.lists.len();
        self.own.retain(|(l, _)| *l < lists);
        self.definitions.truncate(mark.definitions);
        self.named_calls.truncate(mark.named_calls);
        if self.long_lists.len() > mark.long_lists {
            let gone = self.long_lists.split_off(mark.long_lists);
            (self.list_terms).retain(|_, term| !gone.iter().any(|(name, ..)| term.contains(name)));
        }
        // When two lists are equal may be said by such a name, or a constant.
        self.same_lists.truncate(mark.same_lists);
        self.untell(mark.to_tell);
        self.calls.truncate(mark.calls);
        (self.calls_by.values_mut()).for_each(|calls| calls.retain(|k| *k < mark.calls));
        self.read_calls.truncate(mark.read_calls);
        // A term named since may read a constant taken back.
        if let Some(named) = &mut self.named {
            for (_, _, _, term) in named.definitions.split_off(mark.named) {
                named.terms.remove(&term);
            }
        }
        self.sums.facts.truncate(mark.sums.facts);
        self.sums.points.truncate(mark.sums.points);
        self.approximate = mark.approximate;
        self.kept_called = mark.kept_called;
    }

    /// What `read` gives; when that is nothing, nothing it stated or named
    /// stays: a fact left behind would be about names no proof declares.
    fn attempt<T>(&mut self, read: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let start = self.stated();
        let out = read(self);
        if out.is_none() {
            self.take_back(&start);
        }
        out
    }

    /// What `read` gives, and all that it stated. That is about what was read
    /// alone, which may be about a value of a type without any, of which anything
    /// is promised: so nothing it stated stays, and nothing is remembered
    /// that would be read again without what was stated of it.
    ///
    /// What does stay declares names (`consts`, `funs`, ...), or says how a name is
    /// chosen, which can be done whatever is read: a prefix sum of any term
    /// (`sums`), the first place in a list where something is (`definitions`), and
    /// a short name for a term (`named`).
    fn on_its_own<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> (T, Vec<String>) {
        let before = self.clone();
        let (extra, round_facts) = (self.extra.len(), self.round_facts.len());
        let out = read(self);
        let stated = (self.extra.split_off(extra).into_iter())
            .chain(self.round_facts.split_off(round_facts))
            .map(|fact| fact.said)
            .collect();
        let empty = Unit::new(self.program, self.refine_sites);
        let after = std::mem::replace(self, empty);
        *self = Unit {
            consts: after.consts,
            funs: after.funs,
            kept_funs: after.kept_funs,
            kept_lists: after.kept_lists,
            list_terms: after.list_terms,
            long_lists: after.long_lists,
            made_by: after.made_by,
            same_lists: after.same_lists,
            kept_tag_terms: after.kept_tag_terms,
            sums_added: after.sums_added,
            kept_tags: after.kept_tags,
            state_tags: after.state_tags,
            case_tags: after.case_tags,
            shown: after.shown,
            text_names: after.text_names,
            texts: after.texts,
            orders: after.orders,
            uses_length: after.uses_length,
            uses_trim: after.uses_trim,
            uses_to_int: after.uses_to_int,
            folded_texts: after.folded_texts,
            lists: after.lists,
            made_lists: after.made_lists,
            made_counts: after.made_counts,
            items_made: after.items_made,
            sums: after.sums,
            definitions: after.definitions,
            named: after.named,
            fresh: after.fresh,
            unrolled: after.unrolled,
            unrolled_items: after.unrolled_items,
            unrolling: after.unrolling,
            inside_themselves: after.inside_themselves,
            approximate: after.approximate,
            loose: after.loose,
            kept_called: after.kept_called,
            named_calls: after.named_calls,
            read_calls: after.read_calls,
            met: after.met,
            compares_calls: after.compares_calls,
            compared_calls: after.compared_calls,
            keeps_calls: after.keeps_calls,
            kept_for_every: after.kept_for_every,
            lists_compared: after.lists_compared,
            further: after.further,
            said_at: after.said_at,
            no_end: after.no_end,
            there: after.there,
            short_names: after.short_names,
            unsaid: after.unsaid,
            ..before
        };
        (out, stated)
    }

    /// [`Self::kept`] of a reading of a round, the last of `rounds`: a value
    /// about which nothing is known is a function of the rounds, and what
    /// was said of it holds in every one of them.
    fn round_kept(&mut self, mark: &Mark) -> bool {
        let binders: Vec<String> = (self.rounds.iter()).map(|r| format!("({r} Int)")).collect();
        let binders = binders.join(" ");
        for fact in self.extra.split_off(mark.extra) {
            let said = format!("(forall ({binders}) {})", fact.said);
            self.given.promised_in_round(&fact.said, &said);
            self.round_facts.push(Stated { said, ..fact });
        }
        let approximate = std::mem::replace(&mut self.approximate, mark.approximate);
        let kept = self.kept(mark);
        self.approximate |= kept && approximate;
        self.rounds.pop();
        kept
    }

    /// Keeps what was stated of a round since `mark`, but for what names a
    /// place as it was before the round (`names` and [`changes::MARK`]),
    /// which no term of the proof does.
    fn round_stated(&mut self, mark: &Mark, names: &[&str]) {
        let known = |f: &str| !f.contains(changes::MARK) && !names.iter().any(|n| f.contains(n));
        for fact in self.round_facts.split_off(mark.round_facts) {
            match known(&fact.said) {
                true => self.round_facts.push(fact),
                // Without what defines it, a test is some value.
                false => self.approximate |= fact.said.contains(TESTED),
            }
        }
        let since = self.definitions.split_off(mark.definitions);
        (self.definitions).extend(since.into_iter().filter(|f| known(f)));
        let since = self.named_calls.split_off(mark.named_calls);
        (self.named_calls).extend(since.into_iter().filter(|call| known(&call.tie)));
        self.sums.known_after(&mark.sums, &known);
    }

    /// A name for a position that a formula binds.
    fn each_name(&mut self) -> String {
        self.fresh += 1;
        format!("|each {}|", self.fresh)
    }

    /// The item of the list `list` at `position` (SPEC.md §7.43.5): each
    /// of its parts is a function of the position.
    fn item_at(&mut self, list: usize, element: &Ty, position: &str) -> Sym {
        // One read of a list may come to the same list along many ways (one
        // per branch that changed it, joined again after each `if`): within
        // one read, each list is read once at a position.
        if matches!(self.lists[list], ListDef::Named(..) | ListDef::Known(_)) {
            return self.item_of(list, element, position);
        }
        let key = (list, position.to_string(), self.position.clone());
        if let Some((item, approximate)) = self.reading.items.get(&key) {
            self.approximate |= *approximate;
            return item.clone();
        }
        self.reading.depth += 1;
        let before = std::mem::replace(&mut self.approximate, false);
        let item = self.item_of(list, element, position);
        let approximate = self.approximate;
        self.approximate |= before;
        self.reading.depth -= 1;
        if self.reading.depth == 0 {
            self.reading.items.clear();
        } else {
            self.reading.items.insert(key, (item.clone(), approximate));
        }
        item
    }

    /// [`Self::item_at`], read through what made the list.
    fn item_of(&mut self, list: usize, element: &Ty, position: &str) -> Sym {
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
                let mut positions = outer.clone();
                positions.push(position.to_string());
                let around = std::mem::replace(&mut self.position, positions);
                let items = self.items_name(&name);
                let item = self.any(element, &items, false);
                self.position = around;
                self.tell(&name, &outer, position);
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
                if position == at {
                    return item;
                }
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
                    // Said as in the count of `ListRemoveAt`, so that a sum
                    // that ends there knows it.
                    &format!("(or (< {position} {at}) (not (and (<= 0 {at}) (< {at} {count}))))"),
                    before,
                    after,
                )
            }
            ListDef::Walked { round, item, since } => self.renamed(item, &round, position, since),
            ListDef::Map { of, element, item } => {
                let old = self.item_at(of, &element, position);
                let env = Env {
                    params: vec![old],
                    lets: Vec::new(),
                    function: None,
                    runs: false,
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
                spot,
                since,
                ..
            } => {
                let j = match count.as_str() {
                    "0" => position.to_string(),
                    _ => format!("(- {position} {count})"),
                };
                // Which round appended the item at a known place follows from how
                // many the first rounds appended.
                if self.bound == 0 && self.rounds.is_empty() && literal(position).is_some() {
                    self.order(&rank);
                }
                let mut picked = self.renamed(item, &round, &round_at(&rank, &j), since);
                if let Some(spot) = &spot {
                    picked = self.renamed(picked, &spot.name, &round_at(&spot.of, &j), since);
                }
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
            ListDef::First(of) => self.item_at(of, element, position),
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
                let count = items.len().to_string();
                Some(self.one_list(count, ListDef::Known(items.clone())))
            }
            _ => None,
        }
    }

    /// [`Self::by_position`] of any list: an empty one has no position an
    /// item is read at, so what is there may be anything; of items not
    /// known nothing is known but their type.
    fn positions(&mut self, list: &Sym, element: &Ty) -> usize {
        if let Some(of) = self.by_position(list) {
            return of;
        }
        self.approximate |= !Self::is_empty(list);
        self.fresh += 1;
        let name = format!("items {}", self.fresh);
        match self.any(&Ty::List(Box::new(element.clone())), &name, false) {
            Sym::Items(_, Some(of)) => of,
            other => unreachable!("a list, not {other:?}"),
        }
    }

    /// Whether the list is known to have no items.
    fn is_empty(list: &Sym) -> bool {
        matches!(list, Sym::List(items) if items.is_empty())
    }

    /// A list made from others: its count and what it is.
    fn derived(&mut self, count: String, def: ListDef) -> Sym {
        Sym::Items(count.clone(), Some(self.one_list(count, def)))
    }

    /// The list `def` says how is made. One made in the same way from the same
    /// parts is one list, wherever it is read (SPEC.md §7.43.5): the list a state
    /// holds, read twice, or the same change made twice. So it has one number,
    /// and a call it is given to is the same call.
    ///
    /// The number says how many items the list has too (`count`), not only what
    /// is at each position: what is known of a number is known of one list.
    ///
    /// A term that names a round or a position is of that reading alone, so what
    /// is found was made in it too.
    fn one_list(&mut self, count: String, def: ListDef) -> usize {
        let made = self.one_value.made(&def);
        let key = made.parts(&self.one_value.term(&count));
        if let Some(key) = &key {
            let mut known = self.made_lists.get(key).into_iter().flatten().copied();
            if let Some(same) =
                known.find(|&list| self.made_alike(&self.one_value.made(&self.lists[list]), &made))
            {
                return same;
            }
        }
        self.lists.push(def);
        let list = self.lists.len() - 1;
        self.made_counts.insert(list, count);
        if let Some(key) = key {
            self.made_lists.entry(key).or_default().push(list);
        }
        list
    }

    /// Whether two lists that are made of the same lists at the same places
    /// ([`ListDef::parts`]) have the same items too.
    fn made_alike(&self, a: &ListDef, b: &ListDef) -> bool {
        match (a, b) {
            (ListDef::Known(a), ListDef::Known(b)) => Rc::ptr_eq(a, b) || self.all_identical(a, b),
            (ListDef::Append { item: a, .. }, ListDef::Append { item: b, .. })
            | (ListDef::Set { item: a, .. }, ListDef::Set { item: b, .. }) => self.identical(a, b),
            (
                ListDef::Map {
                    element: e,
                    item: a,
                    ..
                },
                ListDef::Map {
                    element: f,
                    item: b,
                    ..
                },
            ) => e == f && Self::same_item(a, b),
            // Their parts are all there is to them.
            _ => true,
        }
    }

    /// How many items a list has, as an `Int` term.
    fn count(list: &Sym) -> String {
        match list {
            Sym::List(items) => items.len().to_string(),
            Sym::Items(count, _) => count.clone(),
            other => unreachable!("the count of {other:?}"),
        }
    }

    /// Whether a value about which nothing is known, named here, is one of
    /// its own in each round going on: a loop read exactly is read for all
    /// its rounds at once, so its name is a function of them, as the parts
    /// of an item are of its position.
    fn in_rounds(&self) -> bool {
        self.position.is_empty() && self.bound > 0 && self.bound == self.rounds.len()
    }

    fn constant(&mut self, name: &str, sort: &'static str, show: Option<&str>) -> String {
        if self.in_rounds() {
            self.position = self.rounds.clone();
            let term = self.constant(name, sort, show);
            self.position.clear();
            return term;
        }
        // A part of an item of a list: a function of the position.
        if !self.position.is_empty() {
            let function = quoted(name);
            let term = format!("({function} {})", self.position.join(" "));
            if !self.funs.has(&function) {
                self.sums.declared(&function, sort);
                self.funs.add(function, self.position.len(), sort);
            }
            return term;
        }
        let term = quoted(name);
        if !self.consts.has(&term) {
            self.sums.declared(&term, sort);
            self.consts.add(term.clone(), (), sort);
        }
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
        if self.in_rounds() {
            self.position = self.rounds.clone();
            let value = self.any(ty, name, show);
            self.position.clear();
            return value;
        }
        let shown = show.then_some(name);
        match ty {
            Ty::Bool => Sym::Bool(self.constant(name, "Bool", shown)),
            Ty::Int => {
                let term = self.constant(name, "Int", shown);
                Sym::Int(self.number(term, false))
            }
            Ty::Decimal => {
                let term = self.constant(name, "Real", shown);
                Sym::Dec(self.number(term, true))
            }
            Ty::EntityRef(owner)
            | Ty::Aggregate(owner)
            | Ty::Unidentified(owner)
            | Ty::Deleted(owner) => {
                let index = self.owner_index(owner);
                self.any_owner(
                    index,
                    &|part| match name {
                        // The aggregate before a step has no name: its fields
                        // are read by theirs (SPEC.md §7.12.11).
                        "" => part.to_string(),
                        _ => format!("{name}.{part}"),
                    },
                    show,
                )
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
                    let list = self.list_in(name.to_string(), self.position.clone());
                    return Sym::Items(count, Some(list));
                }
                self.state(format!("(>= {count} 0)"));
                self.lists
                    .push(ListDef::Named(name.to_string(), Vec::new()));
                Sym::Items(count, Some(self.lists.len() - 1))
            }
            Ty::Function { .. } => {
                unreachable!("the run form has no function types (SPEC.md §7.39.5)")
            }
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => self.any(base, name, show),
            Ty::Choice(choice) => {
                let decl = self.choice_index(choice);
                let cases = self.program.choices[decl].cases.clone();
                let tag = format!("{name} case");
                let kept = choice.starts_with("function(");
                // A function inside what a function read where it was written
                // is one term: it may hold another of its own type.
                if kept && self.inside_function {
                    let tag = self.constant(&format!("{name} function"), "Int", None);
                    self.kept_tag_terms.insert(tag.clone());
                    return Sym::Choice {
                        tag,
                        cases: Vec::new(),
                    };
                }
                let tag = self.constant(&tag, "Int", show.then_some(name));
                if kept {
                    self.kept_tag_terms.insert(tag.clone());
                }
                let names: Vec<String> = (cases.iter().enumerate())
                    .map(|(k, case)| match self.program.boxed.case(decl, k) {
                        true => case_name(Boxed::item_type(case)),
                        false => case_name(case),
                    })
                    .collect();
                if show {
                    let tags = match kept {
                        true => &mut self.kept_tags,
                        false => &mut self.case_tags,
                    };
                    tags.push((tag.clone(), names.clone()));
                }
                let outer = self.inside_function;
                self.inside_function |= kept;
                let cases = (cases.iter().zip(&names).enumerate())
                    .map(|(k, (case, of))| {
                        let part = format!("{name} as {of}");
                        match self.program.boxed.case(decl, k) {
                            true => self.any_one(case, &part, show),
                            false => self.any(case, &part, show),
                        }
                    })
                    .collect();
                self.inside_function = outer;
                Sym::Choice { tag, cases }
            }
            Ty::ValueRef(value) => {
                let index = self.value_index(value);
                let fields = self.program.values[index].fields.clone();
                Sym::Record(
                    index,
                    fields
                        .iter()
                        .enumerate()
                        .map(|(k, f)| {
                            // In an action the aggregate before the step
                            // has no name: its fields are read by theirs
                            // (SPEC.md §7.12.11).
                            let field = match name {
                                "" => f.name.clone(),
                                _ => format!("{name}.{}", f.name),
                            };
                            match self.program.boxed.field(index, k) {
                                true => self.any_one(&f.ty, &field, show),
                                false => self.any(&f.ty, &field, show),
                            }
                        })
                        .collect(),
                )
            }
        }
    }

    /// Something of type `ty` that nothing reads: the value of an optional
    /// that is `none`, the other cases of a choice, the fields of a state
    /// that something is not in. One and the same each time, not a name
    /// about which nothing is known, so that what a round of a loop makes
    /// can still be said of every round.
    fn unread(&mut self, ty: &Ty) -> Sym {
        match ty {
            Ty::Bool => Sym::Bool("false".to_string()),
            Ty::Int => Sym::Int("0".to_string()),
            Ty::Decimal => Sym::Dec("0.0".to_string()),
            Ty::String | Ty::Date | Ty::Instant => Sym::Text(self.text("")),
            Ty::Option(inner) => Sym::Option {
                some: "false".to_string(),
                value: Box::new(self.unread(inner)),
            },
            Ty::List(_) => Sym::List(Rc::default()),
            Ty::Function { .. } => {
                unreachable!("the run form has no function types (SPEC.md §7.39.5)")
            }
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => self.unread(base),
            Ty::Choice(choice) if choice.starts_with("function(") => no_function(),
            Ty::Choice(choice) => {
                let cases = &self.choice(choice).cases;
                Sym::Choice {
                    tag: "0".to_string(),
                    cases: cases.iter().map(|case| self.unread(case)).collect(),
                }
            }
            Ty::ValueRef(value) => {
                let index = self.value_index(value);
                let program = self.program;
                let fields = &program.values[index].fields;
                Sym::Record(index, fields.iter().map(|f| self.unread(&f.ty)).collect())
            }
            Ty::EntityRef(name)
            | Ty::Aggregate(name)
            | Ty::Unidentified(name)
            | Ty::Deleted(name) => {
                let index = self.owner_index(name);
                let owner = self.owner(index);
                let states = owner.dims.iter().flat_map(|d| &d.states);
                Sym::Entity {
                    entity: index,
                    fields: owner.fields.iter().map(|f| self.unread(&f.ty)).collect(),
                    tags: vec!["0".to_string(); owner.dims.len()],
                    held: states
                        .flat_map(|s| &s.fields)
                        .map(|f| self.unread(&f.ty))
                        .collect(),
                }
            }
        }
    }

    fn choice_index(&self, name: &str) -> usize {
        (self.program.choices.iter())
            .position(|c| c.name == name)
            .expect("a declared choice")
    }

    fn choice(&self, name: &str) -> &'p entia_check::core::ChoiceDecl {
        &self.program.choices[self.choice_index(name)]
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
                    self.cut = true;
                    return;
                }
                self.validating.push(*value);
                let types = self.program.value_fields[*value].clone();
                for (k, (ty, field)) in types.iter().zip(fields).enumerate() {
                    match self.program.boxed.field(*value, k) {
                        true => self.valid_one(ty, field, out),
                        false => self.valid(ty, field, out),
                    }
                }
                for term in self.invariants(*value, fields) {
                    out.push(term.1);
                }
                self.validating.pop();
            }
            (Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_), Sym::Entity { .. }) => {
                self.valid_owner(sym, out)
            }
            (Ty::Option(inner_ty), Sym::Option { some, value }) => {
                let mut inner = Vec::new();
                self.valid_where(some.clone(), |unit| unit.valid(inner_ty, value, &mut inner));
                for fact in inner {
                    out.push(format!("(=> {some} {fact})"));
                }
            }
            // Its index is one of its cases', and that case is valid.
            (Ty::Choice(choice), Sym::Choice { tag, cases }) => {
                let types = self.choice(choice).typed.clone();
                // A function kept in a field may be one not yet written
                // (SPEC.md §7.50.6): its index is not bounded by those known.
                // Nor is anything said of what it gives.
                match choice.starts_with("function(") {
                    true => self.unsaid = true,
                    false => out.push(format!("(and (<= 0 {tag}) (< {tag} {}))", types.len())),
                }
                // One that holds itself in a list, as a value above.
                let decl = self.choice_index(choice);
                let own = self.program.values.len() + decl;
                if self.validating.contains(&own) {
                    self.cut = true;
                    return;
                }
                self.validating.push(own);
                for (k, (ty, case)) in types.iter().zip(cases).enumerate() {
                    let mut inner = Vec::new();
                    let one = self.program.boxed.case(decl, k);
                    self.valid_where(format!("(= {tag} {k})"), |unit| match one {
                        true => unit.valid_one(ty, case, &mut inner),
                        false => unit.valid(ty, case, &mut inner),
                    });
                    for fact in inner {
                        out.push(format!("(=> (= {tag} {k}) {fact})"));
                    }
                }
                self.validating.pop();
            }
            // Every item of a list is valid (SPEC.md §7.43.5).
            (Ty::List(element), Sym::Items(count, Some(list))) => {
                // A list inside an item of a list: its count is at least 0
                // (a list of its own says so where it is made).
                if matches!(&self.lists[*list], ListDef::Named(_, outer) if !outer.is_empty()) {
                    out.push(format!("(>= {count} 0)"));
                }
                let position = self.each_name();
                let there = format!("(and (<= 0 {position}) (<= {position} (- {count} 1)))");
                let cut = std::mem::take(&mut self.cut);
                let (inner, kept) =
                    self.every_item(from_ref(&position), from_ref(&there), |unit| {
                        let item = unit.read_only(|unit| unit.item_at(*list, element, &position));
                        let mut inner = Vec::new();
                        unit.valid_where(there.clone(), |unit| {
                            unit.valid(element, &item, &mut inner)
                        });
                        inner
                    });
                let cut = std::mem::replace(&mut self.cut, cut);
                // One that holds values of a type around it goes on where it is read.
                self.unsaid |= cut && !self.tell_later(*list, element, count, boxed::Of::Valid);
                // A run must not go on from what may break a rule
                // unnoticed (SPEC.md §7.47.1).
                self.approximate |= !kept && self.named.is_some();
                self.unsaid |= !kept;
                if kept && !inner.is_empty() {
                    out.push(format!(
                        "(forall (({position} Int)) (=> (and (<= 0 {position}) (<= {position} (- \
                         {count} 1))) (and true {})))",
                        inner.join(" ")
                    ));
                }
            }
            (Ty::List(element), Sym::Items(count, None)) => {
                self.unsaid |= self.has_entity(element, &mut Vec::new());
                out.push(format!("(>= {count} 0)"));
            }
            (Ty::List(element), Sym::List(items)) => {
                // Written out, so it has an end.
                let around = std::mem::take(&mut self.validating);
                for item in items.iter() {
                    self.valid(element, item, out);
                }
                self.validating = around;
            }
            // Nothing else is known of the items of a list.
            _ => self.unsaid |= self.has_entity(ty, &mut Vec::new()),
        }
    }

    /// Whether a value of type `ty` has an entity or an aggregate in it, at any
    /// depth. `inside` are the types around it.
    fn has_entity<'t>(&'t self, ty: &'t Ty, inside: &mut Vec<&'t str>) -> bool {
        let parts: Vec<&Ty> = match ty {
            Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_) => return true,
            // One that is kept gives what it was made with, also an entity.
            Ty::Function { result, .. } => vec![&**result],
            Ty::Choice(name) if name.starts_with("function(") => return true,
            Ty::Refined { base, .. } | Ty::Option(base) | Ty::List(base) => vec![&**base],
            Ty::ValueRef(name) | Ty::Choice(name) if inside.contains(&&**name) => return false,
            Ty::ValueRef(name) => {
                inside.push(name);
                self.program.value_fields[self.value_index(name)]
                    .iter()
                    .collect()
            }
            Ty::Choice(name) => {
                inside.push(name);
                self.choice(name).typed.iter().collect()
            }
            _ => return false,
        };
        parts.into_iter().any(|part| self.has_entity(part, inside))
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
        (program.invariants.iter().enumerate())
            .filter(|(_, i)| i.refinement && i.value == refinement)
            .filter(|(k, _)| self.rules.says(RuleId::Invariant(*k)))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|(_, i)| {
                let env = Env {
                    params: vec![of.clone()],
                    lets: Vec::new(),
                    function: None,
                    runs: false,
                };
                (i.name.clone(), self.rule(&env, &i.expr, None))
            })
            .collect()
    }

    /// The invariants of the value `value` on these fields: name and term.
    fn invariants(&mut self, value: usize, fields: &[Sym]) -> Vec<(String, String)> {
        let program = self.program;
        let fields = self.read_fields(value, fields);
        (program.invariants.iter().enumerate())
            .filter(|(_, i)| !i.refinement && i.value == value)
            .filter(|(k, _)| self.rules.says(RuleId::Invariant(*k)))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|(_, i)| {
                let env = Env {
                    params: fields.clone(),
                    lets: Vec::new(),
                    function: None,
                    runs: false,
                };
                (i.name.clone(), self.rule(&env, &i.expr, None))
            })
            .collect()
    }

    fn boolean(&mut self, env: &Env, e: &Expr, path: Option<&[String]>) -> String {
        match self.eval(env, e, path) {
            Sym::Bool(term) => term,
            other => unreachable!("a Bool expression gave {other:?}"),
        }
    }

    /// `a = b`, of type `ty`. `digits`: a `Decimal` in them is equal to one with
    /// the same digits only, as what a lambda read is compared (SPEC.md
    /// §7.50.8).
    fn equal(&mut self, ty: &Ty, a: &Sym, b: &Sym, digits: bool) -> String {
        let types = self.part_types(ty, a);
        match (a, b) {
            (Sym::Bool(a), Sym::Bool(b))
            | (Sym::Int(a), Sym::Int(b))
            | (Sym::Text(a), Sym::Text(b)) => format!("(= {a} {b})"),
            (Sym::Dec(a), Sym::Dec(b)) => self.equal_decimals(a, b, digits),
            (Sym::Record(_, a), Sym::Record(_, b)) => self.all_equal(&types, a, b, digits),
            (
                Sym::Entity {
                    fields: a, tags: x, ..
                },
                Sym::Entity {
                    fields: b, tags: y, ..
                },
            ) => {
                let mut parts = vec![self.all_equal(&types, a, b, digits)];
                parts.extend(x.iter().zip(y).map(|(x, y)| format!("(= {x} {y})")));
                format!("(and {})", parts.join(" "))
            }
            (Sym::Option { some: a, value: x }, Sym::Option { some: b, value: y }) => {
                let inner = self.equal(&types[0], x, y, digits);
                format!("(and (= {a} {b}) (=> {a} {inner}))")
            }
            (Sym::List(a), Sym::List(b)) if a.len() == b.len() => {
                self.all_equal(&vec![types[0].clone(); a.len()], a, b, digits)
            }
            (Sym::List(_), Sym::List(_)) => "false".to_string(),
            (Sym::Choice { cases: x, .. }, Sym::Choice { cases: y, .. }) if x.len() != y.len() => {
                self.lists_compared = true;
                format!("(= {} {})", self.one_term(a), self.one_term(b))
            }
            (Sym::Choice { tag: a, cases: x }, Sym::Choice { tag: b, cases: y }) => {
                if self.kept_tag_terms.contains(a) || self.kept_tag_terms.contains(b) {
                    self.lists_compared = true;
                }
                let kept = matches!(ty.plain(), Ty::Choice(name) if name.starts_with("function("));
                let digits = digits || kept;
                let parts: Vec<String> = (types.iter().zip(x.iter().zip(y)))
                    .map(|(ty, (x, y))| self.equal(ty, x, y, digits))
                    .collect();
                // A tag of no case is a function kept in a field that the
                // program does not have yet (SPEC.md §7.50.6): such values
                // are equal when every part is, as an unknown kept
                // function's calls read them (`flatten`), so equal values
                // give the same results and a value equals itself
                // (§7.50.8). A choice of the program has no such tag.
                let mut same = match parts.len() {
                    _ if !kept => "true".to_string(),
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
                if let Some(same) = self.equal_items(&types[0], a, b, digits) {
                    return same;
                }
                let (mut x, mut y) = (Vec::new(), Vec::new());
                // Lists whose decimals are written differently are equal, and
                // not the same to a function (`digits`).
                let numbers = !digits && self.has_decimal(&types[0], &mut Vec::new());
                if !self.flatten(a, &mut x, numbers) || !self.flatten(b, &mut y, numbers) {
                    return self.unknown("Bool");
                }
                // What it says of lists of some items is not their items:
                // a run it allows may not be one (no `E0310`).
                self.lists_compared = true;
                let counts = format!("(= {} {})", x[0].1, y[0].1);
                let empty = format!("(= {} 0)", x[0].1);
                // Two lists that are each told by one term: equal when the
                // terms are, as a kept function's calls read them.
                if let (Sym::Items(count, a), Sym::Items(_, b)) = (a, b) {
                    let same = format!("(= {} {})", x[1].1, y[1].1);
                    if let (Some(a), Some(b)) = (a, b)
                        && self.compares(&types[0])
                    {
                        // What that says of their items is said where they are read.
                        let around = self.valid_when.replace(vec![counts.clone(), same.clone()]);
                        for (of, with) in [(*a, *b), (*b, *a)] {
                            self.tell_later(
                                of,
                                &types[0],
                                count,
                                boxed::Of::Equal { with, digits },
                            );
                        }
                        self.valid_when = around;
                    }
                    return format!("(and {counts} {same})");
                }
                x.extend(y);
                let sorts: Vec<&str> = x.iter().map(|(s, _)| *s).collect();
                let by = if digits { "digits" } else { "numbers" };
                let function = quoted(&format!("same lists by {by} of {}", sorts.join(" ")));
                self.declare_kept(&function, || sorts, "Bool");
                let terms: Vec<&str> = x.iter().map(|(_, t)| t.as_str()).collect();
                format!(
                    "(and {counts} (or {empty} ({function} {})))",
                    terms.join(" ")
                )
            }
            (a, b) => unreachable!("compared {a:?} with {b:?}"),
        }
    }

    /// Whether items of type `element` are being compared already: or what those hold
    /// where there is one, as a tree has both trees and perhaps a tree in it.
    fn compares(&self, element: &Ty) -> bool {
        fn held(ty: &Ty) -> &Ty {
            match ty {
                Ty::Option(of) => held(of),
                ty => ty,
            }
        }
        (self.items_compared.iter()).any(|ty| held(ty) == held(element))
    }

    /// That two lists are equal, item by item (SPEC.md §7.46.14): as many, and
    /// equal at every position. `None` where an item is not known by its position,
    /// or holds a list of its own type: those are equal where what stands for them
    /// is.
    fn equal_items(&mut self, element: &Ty, a: &Sym, b: &Sym, digits: bool) -> Option<String> {
        if self.compares(element) {
            return None;
        }
        let counts = format!("(= {} {})", Self::count(a), Self::count(b));
        let mark = self.mark();
        self.items_compared.push(element.clone());
        let equal = self.each_equal(element, a, b, digits);
        self.items_compared.pop();
        if !self.kept(&mark) {
            return None;
        }
        let equal = equal?;
        if let (Sym::List(items), Sym::Items(..)) | (Sym::Items(..), Sym::List(items)) = (a, b) {
            self.written_out = self.written_out.max(items.len());
        }
        match self.bound {
            0 => self.in_order(&equal),
            _ if self.items_compared.is_empty() => {
                self.later.push((equal.clone(), self.obligations.len()));
            }
            _ => {}
        }
        let same = format!("(and {counts} {equal})");
        // Lists whose decimals are written differently are equal, and not the
        // same to a function (`digits`).
        let list = a;
        if let (Sym::Items(_, Some(a)), Sym::Items(_, Some(b))) = (a, b)
            && (digits || !self.has_decimal(element, &mut Vec::new()))
            && !(self.same_lists.iter())
                .any(|(c, d, said)| (c, d) == (a, b) && said.contains(&same))
        {
            // What stands for a list of no items says nothing (`list_term`).
            let any = format!("(not (= {} 0))", Self::count(list));
            self.same_lists
                .push((*a, *b, format!("(and {any} {same})")));
        }
        Some(same)
    }

    /// That the items at each position of both are equal.
    fn each_equal(&mut self, element: &Ty, a: &Sym, b: &Sym, digits: bool) -> Option<String> {
        let at = |unit: &mut Self, list: &Sym, position: &str| match list {
            Sym::List(items) => literal(position)
                .and_then(|k| usize::try_from(k).ok())
                .and_then(|k| items.get(k).cloned()),
            Sym::Items(_, Some(list)) => Some(unit.item_at(*list, element, position)),
            _ => None,
        };
        // Of a list whose items are known, one after another.
        if let Some(n) = [a, b].iter().find_map(|list| match list {
            Sym::List(items) => Some(items.len()),
            // A part held as a list of one item.
            Sym::Items(count, _) if count == "1" => Some(1),
            _ => None,
        }) {
            let mut parts = vec!["true".to_string()];
            for k in 0..n {
                let k = k.to_string();
                let (x, y) = (at(self, a, &k)?, at(self, b, &k)?);
                parts.push(self.equal(element, &x, &y, digits));
            }
            return Some(format!("(and {})", parts.join(" ")));
        }
        let p = self.each_name();
        let (x, y) = (at(self, a, &p)?, at(self, b, &p)?);
        let equal = self.equal(element, &x, &y, digits);
        let last = sums::simplest(&format!("(- {} 1)", Self::count(a)));
        Some(format!(
            "(forall (({p} Int)) (=> (and (<= 0 {p}) (<= {p} {last})) {equal}))"
        ))
    }

    fn all_equal(&mut self, types: &[Ty], a: &[Sym], b: &[Sym], digits: bool) -> String {
        let parts: Vec<String> = (types.iter().zip(a.iter().zip(b)))
            .map(|(ty, (a, b))| self.equal(ty, a, b, digits))
            .collect();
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
        self.reading(1);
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
                    // It has no digit after the point (§12.8).
                    false => format!("(to_real {digits})"),
                };
                Sym::Dec(match negative {
                    true => format!("(- {term})"),
                    false => term,
                })
            }
            Expr::None { of } => Sym::Option {
                some: "false".to_string(),
                value: Box::new(self.unread(of)),
            },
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
                ..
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
            Expr::AggregateField { of, field, .. } | Expr::EntityField { of, field, .. } => {
                match self.eval(env, of, path) {
                    Sym::Entity {
                        entity, mut fields, ..
                    } => {
                        let value = fields.swap_remove(*field);
                        let ty = &Owner::of(self.program, entity).fields[*field].ty;
                        let owns = matches!(ty, Ty::List(of) if matches!(**of, Ty::EntityRef(_)));
                        if let (true, Sym::Items(_, Some(list))) = (owns, &value) {
                            self.owns(*list, path);
                        }
                        value
                    }
                    other => unreachable!("a field of {other:?}"),
                }
            }
            Expr::EntityState { of, dim, .. } => match self.eval(env, of, path) {
                Sym::Entity { mut tags, .. } => Sym::Int(tags.swap_remove(*dim)),
                other => unreachable!("a state of {other:?}"),
            },
            // Read where the dimension is in that state (SPEC.md §7.12.12).
            Expr::StateField {
                of,
                dim,
                state,
                index,
                ..
            } => match self.eval(env, of, path) {
                Sym::Entity {
                    entity, mut held, ..
                } => {
                    let at = self.owner(entity).held_at(*dim, *state);
                    held.swap_remove(at + index)
                }
                other => unreachable!("a field of a state of {other:?}"),
            },
            Expr::EntityWith { of, fields, .. } => {
                let mut whole = self.eval(env, of, path);
                for (index, new) in fields {
                    let new = self.eval(env, new, path);
                    let Sym::Entity { fields, .. } = &mut whole else {
                        unreachable!("`with` on an entity");
                    };
                    fields[*index] = new;
                }
                whole
            }
            Expr::EntityMove {
                of,
                dim,
                target,
                fields: given,
                ..
            } => {
                let given: Vec<Sym> = given.iter().map(|g| self.eval(env, g, path)).collect();
                match self.eval(env, of, path) {
                    Sym::Entity {
                        entity,
                        fields,
                        mut tags,
                        mut held,
                    } => {
                        tags[*dim] = target.to_string();
                        let at = self.owner(entity).held_at(*dim, *target);
                        for (k, value) in given.into_iter().enumerate() {
                            held[at + k] = value;
                        }
                        Sym::Entity {
                            entity,
                            fields,
                            tags,
                            held,
                        }
                    }
                    other => unreachable!("a move of {other:?}"),
                }
            }
            // What a constructor makes (SPEC.md §7.25.1).
            Expr::Entity {
                entity,
                fields,
                start,
                ..
            } => {
                let index = self.owner_index(entity);
                let owner = self.owner(index);
                // First the fields, then the states: as it runs.
                let fields = fields
                    .iter()
                    .enumerate()
                    .map(|(k, value)| match value {
                        // The identity an `Unidentified` leaves out
                        // (SPEC.md §7.34.2): any value of its type, which
                        // keeps the rules of that.
                        Expr::None { .. } if !matches!(owner.fields[k].ty, Ty::Option(_)) => {
                            self.answer(&owner.field_type(k))
                        }
                        _ => self.eval(env, value, path),
                    })
                    .collect();
                let (mut tags, mut held) = (Vec::new(), Vec::new());
                for state in start {
                    match self.eval(env, state, path) {
                        Sym::Choice { tag, cases } => {
                            tags.push(tag);
                            for of_state in cases {
                                match of_state {
                                    Sym::List(fields) => held.extend(Rc::unwrap_or_clone(fields)),
                                    other => unreachable!("the fields of a state: {other:?}"),
                                }
                            }
                        }
                        other => unreachable!("a state: {other:?}"),
                    }
                }
                Sym::Entity {
                    entity: index,
                    fields,
                    tags,
                    held,
                }
            }
            // As a choice with the fields of every state, of which the entity
            // around it takes its part.
            Expr::State {
                entity,
                dim,
                state,
                fields,
                ..
            } => {
                let owner = self.owner(self.owner_index(entity));
                let mut cases = Vec::new();
                for (s, inner) in owner.dims[*dim].states.iter().enumerate() {
                    let of_state = (inner.fields.iter().enumerate())
                        .map(|(k, field)| match s == *state {
                            true => self.eval(env, &fields[k], path),
                            false => self.unread(&field.ty),
                        })
                        .collect();
                    cases.push(Sym::List(Rc::new(of_state)));
                }
                Sym::Choice {
                    tag: state.to_string(),
                    cases,
                }
            }
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => {
                let cond = self.boolean(env, cond, path);
                let not = format!("(not {cond})");
                let then = self.only_where(cond.clone(), |unit| unit.eval(env, then, path));
                let otherwise = self.only_where(not, |unit| unit.eval(env, otherwise, path));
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
                        runs: env.runs,
                    };
                    unit.eval(&inner, item, path)
                };
                match list {
                    Sym::List(items) => {
                        let mut out = Vec::new();
                        for (k, old) in items.iter().cloned().enumerate() {
                            let at = format!("(= {position} {k})");
                            let new =
                                self.only_where(at.clone(), |unit| changed(unit, old.clone()));
                            out.push(self.choose(&at, new, old));
                        }
                        Sym::List(Rc::new(out.into()))
                    }
                    Sym::Items(count, Some(of)) => {
                        let mut item = item.as_ref();
                        // Every way gives the entity.
                        while let Expr::Choose { then, .. } = item {
                            item = then;
                        }
                        let element = match item {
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
            Expr::ListRemoveAt { of, position, .. } => {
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
                    // At a known position, the others.
                    Sym::List(items) if literal(&position).is_some() => {
                        let at = literal(&position).and_then(|k| usize::try_from(k).ok());
                        let others = items.iter().enumerate().filter(|(k, _)| Some(*k) != at);
                        Sym::List(Rc::new(others.map(|(_, item)| item.clone()).collect()))
                    }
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
            Expr::Once { of, item, .. } => {
                let mut params = vec![self.eval(env, of, path)];
                params.extend(env.params.iter().cloned());
                let inner = Env {
                    params,
                    lets: env.lets.clone(),
                    function: env.function,
                    runs: env.runs,
                };
                self.eval(&inner, item, path)
            }
            Expr::ListMap { from, of, item, .. } => {
                let list = self.eval(env, of, path);
                match list {
                    Sym::List(items) => Sym::List(Rc::new(
                        items
                            .iter()
                            .cloned()
                            .map(|old| {
                                let inner = Env {
                                    params: vec![old],
                                    lets: Vec::new(),
                                    function: env.function,
                                    runs: false,
                                };
                                self.eval(&inner, item, path)
                            })
                            .collect(),
                    )),
                    Sym::Items(count, Some(of)) => self.derived(
                        count,
                        ListDef::Map {
                            of,
                            element: from.clone(),
                            item: item.clone(),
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
                        runs: false,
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
                        let there =
                            format!("(and (<= 0 {position}) (<= {position} (- {count} 1)))");
                        let (term, kept) =
                            self.every_item(from_ref(&position), from_ref(&there), |unit| {
                                let old = unit.item_at(list, element, &position);
                                read(unit, old)
                            });
                        let last = format!("(- {count} 1)");
                        let (range, term) = turned::over(&position, "0", &last, &term);
                        match kept {
                            true => Sym::Bool(format!(
                                "(forall (({position} Int)) (=> {range} {term}))"
                            )),
                            false => Sym::Bool(self.unknown("Bool")),
                        }
                    }
                    Sym::Items(..) => Sym::Bool(self.unknown("Bool")),
                    other => unreachable!("every item of {other:?}"),
                }
            }
            // Of values nothing is known about but what their types say. What
            // is said here is about those values only, which is what is to be
            // proved; as a fact it says less than it could.
            Expr::ForEvery { params, item } => {
                let mut valid = vec!["true".to_string()];
                let mut given = Vec::new();
                for (k, ty) in params.iter().enumerate() {
                    let sym = self.any(ty, &format!("argument {}", k + 1), true);
                    self.valid(ty, &sym, &mut valid);
                    given.push(sym);
                }
                given.extend(env.params.iter().cloned());
                let inner = Env {
                    params: given,
                    lets: env.lets.clone(),
                    function: env.function,
                    runs: false,
                };
                let (holds, stated) = self.on_its_own(|unit| unit.eval(&inner, item, None));
                let Sym::Bool(term) = holds else {
                    unreachable!("whether something holds is a Bool");
                };
                valid.extend(stated);
                Sym::Bool(format!("(=> (and {}) {term})", valid.join(" ")))
            }
            Expr::Record { value, fields, .. } => {
                let fields = (fields.iter().enumerate())
                    .map(|(k, f)| {
                        let part = self.eval(env, f, path);
                        self.field_of(*value, k, part)
                    })
                    .collect();
                Sym::Record(*value, fields)
            }
            Expr::With { base, fields, .. } => {
                let Sym::Record(value, mut old) = self.eval(env, base, path) else {
                    unreachable!("`with` on a value");
                };
                for (index, new) in fields {
                    let part = self.eval(env, new, path);
                    old[*index] = self.field_of(value, *index, part);
                }
                Sym::Record(value, old)
            }
            Expr::Shape { of, shape, fields } => {
                let Sym::Record(value, own) = self.eval(env, of, path) else {
                    unreachable!("a shape of a value");
                };
                let fields = (fields.iter().enumerate())
                    .map(|(k, f)| {
                        let part = self.read_field(value, *f, &own[*f]);
                        self.field_of(*shape, k, part)
                    })
                    .collect();
                Sym::Record(*shape, fields)
            }
            Expr::Field { of, field, .. } => match self.eval(env, of, path) {
                Sym::Record(value, fields) => self.read_field(value, *field, &fields[*field]),
                other => unreachable!("a field of {other:?}"),
            },
            Expr::Param(p) => env.params[*p].clone(),
            Expr::Let(k) => match &env.lets[*k] {
                Some(held) => held.clone(),
                // What the right side of an `and`, an `or`, an `implies` or
                // an `else` asks for is done where that side is
                // (`entia_check::steps`), so it is read only there too: no
                // run comes here.
                None => {
                    let function = env.function.expect("a `let` is in a body");
                    let lets = &function.refined.lets;
                    let ty = lets.get(*k).unwrap_or(&function.let_types[*k]).clone();
                    self.fresh += 1;
                    let name = format!("not asked for {}", self.fresh);
                    self.any(&ty, &name, false)
                }
            },
            Expr::Call { function, args, .. } => {
                let args: Vec<Sym> = args.iter().map(|a| self.eval(env, a, path)).collect();
                self.asks_given(e, &args, path);
                let place = changes::site_of(e);
                let name = self.function(*function).name.clone();
                self.within(env, None, place, What::Function(name), |unit| {
                    unit.call(*function, args)
                })
            }
            Expr::At { site, of } => self.at(env, *site, of, path),
            Expr::Neg { of, .. } => match self.eval(env, of, path) {
                Sym::Int(a) => {
                    let term = format!("(- {a})");
                    Sym::Int(self.computed(env, e, &[&Sym::Int(a)], term))
                }
                Sym::Dec(a) => {
                    let term = format!("(- {a})");
                    Sym::Dec(self.computed(env, e, &[&Sym::Dec(a)], term))
                }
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
                    (Sym::Int(a), Sym::Int(b)) => {
                        let term = format!("({op} {a} {b})");
                        Sym::Int(self.computed(env, e, &[&Sym::Int(a), &Sym::Int(b)], term))
                    }
                    (Sym::Dec(a), Sym::Dec(b)) => {
                        let term = format!("({op} {a} {b})");
                        Sym::Dec(self.computed(env, e, &[&Sym::Dec(a), &Sym::Dec(b)], term))
                    }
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
                    (a @ Sym::Int(_), b @ Sym::Int(_)) | (a @ Sym::Dec(_), b @ Sym::Dec(_)) => {
                        let (Sym::Int(x) | Sym::Dec(x), Sym::Int(y) | Sym::Dec(y)) = (&a, &b)
                        else {
                            unreachable!("numbers");
                        };
                        let term = format!("({op} {x} {y})");
                        Sym::Bool(self.computed(env, e, &[&a, &b], term))
                    }
                    other => unreachable!("order on {other:?}"),
                }
            }
            // Each text has a place among all of them, a number.
            Expr::TextBefore { of, left, right } => {
                match (self.eval(env, left, path), self.eval(env, right, path)) {
                    (Sym::Text(a), Sym::Text(b)) => {
                        let order = match *of == Ty::Instant {
                            true => Order::Instants,
                            false => Order::Texts,
                        };
                        self.orders.insert(order);
                        let place = order.place();
                        self.sums.declared(place, "Real");
                        Sym::Bool(format!("(< ({place} {a}) ({place} {b}))"))
                    }
                    other => unreachable!("the order of {other:?}"),
                }
            }
            Expr::Equal { ty, left, right } => {
                let (a, b) = (self.eval(env, left, path), self.eval(env, right, path));
                Sym::Bool(self.equal(ty, &a, &b, false))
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
            // A text with expressions inside is a text about which nothing is
            // known (SPEC.md §7.30.4); its parts are read for what they
            // must prove.
            Expr::Join(parts) => {
                let mut whole = Some(String::new());
                for part in parts {
                    let part = match self.eval(env, part, path) {
                        Sym::Text(term) => (self.texts.iter())
                            .find(|(_, k)| k.to_string() == term)
                            .map(|(text, _)| text.clone()),
                        Sym::Int(term) => literal(&term).map(|n| n.to_string()),
                        Sym::Dec(term) => failing::written(&term),
                        Sym::Bool(term) => match term.as_str() {
                            "true" | "false" => Some(term),
                            _ => None,
                        },
                        _ => None,
                    };
                    whole = whole.zip(part).map(|(whole, part)| whole + &part);
                }
                // Of texts written in the program, the text they make.
                if let Some(whole) = whole {
                    self.folded_texts = true;
                    return Sym::Text(self.text(&whole));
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
            Expr::Remainder(a, b, _) => match (self.eval(env, a, path), self.eval(env, b, path)) {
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
            Expr::ToInt(of, _) => {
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
            Expr::IsCase { of, case, .. } => match self.eval(env, of, path) {
                Sym::Choice { tag, .. } => Sym::Bool(format!("(= {tag} {case})")),
                other => unreachable!("the case of {other:?}"),
            },
            Expr::Distinct { of, .. } => Sym::Bool(self.distinct(env, of, path)),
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
                let mut value = self.eval(env, of, path);
                if let Sym::Record(_, held) = &value {
                    self.asks_given(e, &held.clone(), path);
                }
                let types = self.program.choices[*choice].cases.clone();
                if self.program.choices[*choice].name.starts_with("function(")
                    && !within(&value, &mut { LARGE_FUNCTION })
                {
                    value = self.functions_as_terms(value, &types[*case]);
                }
                if self.program.boxed.case(*choice, *case) {
                    value = boxed::as_one(value);
                }
                let cases = types
                    .iter()
                    .enumerate()
                    .map(|(k, ty)| match k == *case {
                        true => value.clone(),
                        false => self.unread(ty),
                    })
                    .collect();
                Sym::Choice {
                    tag: case.to_string(),
                    cases,
                }
            }
            Expr::CaseOf { of, choice, case } => match self.eval(env, of, path) {
                // Of a function that is one term nothing else is known.
                Sym::Choice { cases, .. } if cases.is_empty() => {
                    let ty = self.program.choices[*choice].cases[*case].clone();
                    self.opaque(&ty, "result")
                }
                Sym::Choice { cases, .. } if self.program.boxed.case(*choice, *case) => {
                    let ty = self.program.choices[*choice].cases[*case].clone();
                    self.held_part(&ty, &cases[*case])
                }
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
    fn round_answer(
        &mut self,
        callee: &'p Function,
        ty: &Ty,
        args: Vec<Sym>,
        call: &FnStmt,
    ) -> Sym {
        let name = self.shared("answer", site_of(call));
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
            self.learn(format!("(=> {guards} {fact})"));
        }
        self.promised(callee, args, &value);
        self.bound = bound;
        let binders: Vec<String> = rounds.iter().map(|r| format!("({r} Int)")).collect();
        let binders = binders.join(" ");
        for fact in self.extra.split_off(extra) {
            self.round_facts.push(Stated {
                said: format!("(forall ({binders}) {})", fact.said),
                ..fact
            });
        }
        value
    }

    /// What `read` says of a call that may fail holds where the call ended
    /// well (SPEC.md §7.60.7); without `try`, what follows it runs only
    /// then.
    fn outcome(&mut self, call: &FnStmt, read: impl FnOnce(&mut Self) -> Sym) -> Sym {
        let ended = self.trying.clone().unwrap_or_else(|| {
            if self.failing.is_some() {
                return "true".to_string();
            }
            let name = self.shared("ended", site_of(call));
            let Sym::Bool(ended) = self.any(&Ty::Bool, &name, false) else {
                unreachable!("a `Bool`");
            };
            self.ended.push((quoted(&name), self.obligations.len()));
            ended
        });
        self.guards.push(ended);
        let value = read(self);
        self.guards.pop();
        self.ended_well(call);
        value
    }

    /// `script` for obligation number `index`: every call before it ended
    /// well, or the run would not be there. It is only said among the
    /// conditions where the call is made (`outcome`), so it is left out.
    fn ended_before(&self, index: usize, mut script: String) -> String {
        for (name, _) in self.ended.iter().filter(|(_, from)| *from <= index) {
            let mut out = String::with_capacity(script.len());
            for line in script.split_inclusive('\n') {
                if line.starts_with("(declare-") && line.contains(name) {
                    continue;
                }
                let mut rest = line;
                while let Some(at) = rest.find(name) {
                    // In a round, a function of the rounds.
                    let after = at + name.len();
                    let (from, to) = match rest[..at].ends_with('(') {
                        true => (at - 1, after + closing(&rest[after..])),
                        false => (at, after),
                    };
                    out.push_str(rest[..from].trim_end());
                    rest = &rest[to..];
                }
                out.push_str(rest);
            }
            script = out;
        }
        script
    }

    /// Whether what a body returns says too whether it failed: that of a
    /// command that promises something of what it gives, and can fail. It
    /// is then a choice of the value (0) and a failure (1).
    fn tells_failing(function: Option<&Function>) -> bool {
        function.is_some_and(|f| !f.fails.is_empty() && !f.refined.ensures.is_empty())
    }

    /// What a body that ends returns, where `failed` says whether it
    /// failed.
    fn ending(&mut self, env: &Env<'p>, value: Sym, failed: &str) -> Sym {
        match Self::tells_failing(env.function) {
            true => Sym::Choice {
                tag: failed.to_string(),
                cases: vec![value],
            },
            false => value,
        }
    }

    /// What a command returns where it fails: nothing reads it, so a loop
    /// that a `fail` ends is read as one that a `return` ends.
    fn nothing(&mut self, env: &Env<'p>) -> Sym {
        let function = env.function.expect("only a command fails");
        let ty = function.refined.result.as_ref();
        let value = self.unread(ty.unwrap_or(&function.result));
        self.ending(env, value, "1")
    }

    /// The body of the action or deletion `name` of `owner`.
    fn body_of(&self, owner: &str, name: &str) -> &'p Function {
        let bodies = Owner::of(self.program, self.owner_index(owner)).bodies;
        let bodies = bodies.expect("the checker made its bodies");
        (bodies.actions.iter().chain(&bodies.deletions))
            .find(|f| f.name == name)
            .expect("the checker found it")
    }

    /// What the constructor, action or deletion `function`, which reports
    /// call `called`, gives on `args`: its body on them (SPEC.md §7.12.11),
    /// and what it needs is proved of a call at `site`, where `facts` hold
    /// (§7.15.1).
    fn called(
        &mut self,
        function: &'p Function,
        called: String,
        args: Vec<Sym>,
        call: Option<(usize, &[String])>,
    ) -> Option<Sym> {
        let mut env = Env {
            params: args,
            lets: vec![None; function.let_types.len()],
            function: Some(function),
            runs: true,
        };
        let passed = self.passed.len();
        let outer = std::mem::replace(
            &mut self.calling,
            call.map(|(site, facts)| Calling {
                site,
                facts: facts.to_vec(),
                called,
                guards: self.guards.len(),
                passed,
            }),
        );
        let returned = self.alone(|unit| unit.block(&mut env, &function.body, None));
        self.calling = outer;
        self.passed.truncate(passed);
        returned.map(|returned| returned.value)
    }

    /// Whether a body is read only for what a call of it gives: what it
    /// needs was proved before the call.
    fn reads_result(&self, path: Option<&[String]>) -> bool {
        path.is_none() && self.calling.is_none() && !self.stack.is_empty()
    }

    /// Whether `cond`, where the body of a call returns, is what the function
    /// requires, which was proved before the call: nothing runs after it
    /// (SPEC.md §7.43.5).
    fn required(&mut self, env: &Env<'p>, cond: &str, path: Option<&[String]>) -> bool {
        let Some(function) = env.function.filter(|_| self.reads_result(path)) else {
            return false;
        };
        if function.requires.is_empty() || function.asks().is_some() {
            return false;
        }
        let asked = Env {
            params: env.params.clone(),
            lets: Vec::new(),
            function: None,
            runs: false,
        };
        let cond = sums::bound_alike(cond);
        (function.requires.iter()).any(|requires| {
            let term = self.quietly(|unit| unit.boolean(&asked, &requires.expr, None));
            cond.is_some() && sums::bound_alike(&term) == cond
        })
    }

    /// The body of `function`, which says whether the constructor `of` has
    /// what it needs, without what was proved in that one.
    fn whether(&mut self, function: usize, of: usize) -> Rc<Vec<FnStmt>> {
        if let Some(body) = self.asked.get(&function) {
            return body.clone();
        }
        let settled = |which: usize| {
            (self.settled).is_some_and(|settled| {
                let settled = settled.lock().expect("no proof panicked");
                self.follows(&settled.needs, of, which)
            })
        };
        let body = entia_check::needs::whether(self.function(function), &settled);
        let body = Rc::new(body);
        self.asked.insert(function, body.clone());
        body
    }

    /// Whether `need`, that of a constructor that is called, was proved in
    /// the constructor's body.
    fn settled_there(&self, need: &Need) -> bool {
        let Some((settled, (function, which))) = self.settled.zip(need.of) else {
            return false;
        };
        let settled = settled.lock().expect("no proof panicked");
        self.follows(&settled.needs, function, which)
    }

    /// Whether `need` was proved in the body it is written in, or, where it
    /// is that of a constructor called there, in the constructor's.
    fn is_settled(&self, need: &Need) -> bool {
        let Some(settled) = self.settled else {
            return false;
        };
        self.is_in(&settled.lock().expect("no proof panicked").needs, need)
    }

    fn is_in(&self, settled: &HashSet<usize>, need: &Need) -> bool {
        if settled.contains(&need_id(need)) {
            return true;
        }
        (need.of).is_some_and(|(function, which)| self.follows(settled, function, which))
    }

    /// Whether need `which` of a constructor was proved in its body.
    fn follows(&self, settled: &HashSet<usize>, function: usize, which: usize) -> bool {
        // All that one constructor called there needs is one of them.
        let mut checks = Vec::new();
        checks_in(&self.program.functions[function].body, &mut checks);
        let mut asked = 0..;
        let mut at = 0;
        let those = checks.into_iter().filter(|need| {
            if need.of.is_none_or(|(_, k)| k == 0) {
                at = asked.next().expect("there is always a next");
            }
            at == which
        });
        those.into_iter().all(|need| self.is_in(settled, need))
    }

    /// The dotted name of `function`, also of an action or a deletion.
    fn name_of(&self, function: &Function) -> String {
        let owner = (self.program.bodies.iter()).find(|b| {
            let mut all = b.actions.iter().chain(&b.deletions);
            all.any(|own| std::ptr::eq(own, function))
        });
        owner.map_or(function.name.clone(), |b| {
            format!("{}.{}", b.owner, function.name)
        })
    }

    /// What a body needs is proved: of the body it is in, as far as that
    /// is known there, and of the call whose body is being read (SPEC.md
    /// §7.15.1). `facts` are those of the body itself.
    fn needs(&mut self, function: &Function, need: &Need, held: &str, facts: Option<&[String]>) {
        if self.bound > 0 {
            return;
        }
        let id = need_id(need);
        let (site, path, called) = match (&self.calling, facts) {
            (Some(calling), _) => {
                if self.is_settled(need) {
                    return;
                }
                let mut path = calling.facts.clone();
                path.extend_from_slice(&self.guards[calling.guards..]);
                path.extend_from_slice(&self.passed[calling.passed..]);
                (calling.site, path, calling.called.clone())
            }
            // Its own `requires` is what it is given.
            (None, Some(facts))
                if self.tries
                    && (need.within.is_some() || !matches!(need.what, Needed::Rule(_))) =>
            {
                (need.site, facts.to_vec(), String::new())
            }
            _ => return,
        };
        let mut of = match (&need.within, called.as_str()) {
            (Some(within), _) => within.clone(),
            (None, "") => self.name_of(function),
            (None, _) => called,
        };
        let mut tried = self.calling.is_none().then_some(id);
        let place = function.sites[need.site];
        let mut written = (function.file(need.site).to_string(), place, "needed here");
        let mut after_call = None;
        let (mut in_one, mut in_none, mut in_none_ever) = (None, None, None);
        let (what, holds, fails, never) = match &need.what {
            Needed::Begins { .. } => return,
            // No call of this body can make it true: it is an error here.
            Needed::Kept {
                call,
                whole: _,
                rule,
                of: owner,
                after,
                declared: (path, at),
            } => {
                of = owner.clone();
                tried = None;
                written = (path.clone(), *at, CALLED);
                after_call = Some(*call);
                (
                    format!("after `{after}`, the invariant `{rule}` of `{owner}`"),
                    "holds",
                    "does not hold",
                    "never holds",
                )
            }
            Needed::Rule(name) => (
                format!("the rule `{name}` of `{of}`"),
                "holds",
                "does not hold",
                "never holds",
            ),
            Needed::Move {
                dimension,
                from,
                to,
            } => (
                format!("`{dimension}` in `{of}`, which goes to `{to}` only from `{from}`,"),
                in_one.insert(format!("is `{from}`")).as_str(),
                in_none.insert(format!("is not `{from}`")).as_str(),
                in_none_ever.insert(format!("is never `{from}`")).as_str(),
            ),
            Needed::Set { dimension } => (
                format!("the state that `{of}` gives `{dimension}`"),
                "has a transition from the one it is in",
                "has no transition from the one it is in",
                "never has a transition from the one it is in",
            ),
            Needed::Starts(dimension) => (
                format!("the state that `{of}` gives `{dimension}`"),
                "is a `start` state",
                "is not a `start` state",
                "is never a `start` state",
            ),
            Needed::Found => (
                format!("the identity `{of}` looks up"),
                "is in the list",
                "is not in the list",
                "is never in the list",
            ),
            Needed::New => (
                format!("the identity of what `{of}` appends"),
                "is new",
                "is not new",
                "is never new",
            ),
            Needed::Call(called) => (
                format!("what `{called}` needs in `{of}`"),
                "holds",
                "does not hold",
                "never holds",
            ),
            Needed::Different => (
                format!("the entities in what `{of}` makes"),
                "each have an identity of their own",
                "do not each have an identity of their own",
                "never each have an identity of their own",
            ),
        };
        let (kind, name) = need.what.rule().expect("something is asked");
        self.obligations.push(Obligation {
            site,
            goal: Goal::Needs(Needs {
                what,
                holds: holds.to_string(),
                fails: fails.to_string(),
                never: never.to_string(),
                rule: Rule {
                    kind,
                    name: name.to_string(),
                    of: declared_name(&of).to_string(),
                },
                tried,
                written,
                after: after_call,
            }),
            path,
            term: held.to_string(),
            approximate: self.unsure(),
            aside: false,
            called_with: None,
        });
    }

    /// A call of an action begins: whether all holds there that its own proof
    /// takes to hold is an obligation of its own.
    fn begins(&mut self, env: &Env<'p>, call: &Needed, site: usize, facts: Option<&[String]>) {
        let asked = self.bound == 0 && self.tries && self.calling.is_none();
        let (Some(facts), true, None) = (facts, asked, &self.failing) else {
            return;
        };
        let Needed::Begins {
            of,
            call,
            action,
            args,
        } = call
        else {
            unreachable!("the beginning of a call");
        };
        let mut each = Vec::new();
        let whole = self.eval(env, of, None);
        if !self.known.contains(&whole) {
            let Sym::Entity { entity, .. } = &whole else {
                unreachable!("an aggregate, not {whole:?}")
            };
            for kept in steps::kept_by(self.program, *entity) {
                each.push(self.kept_holds(&kept, &whole));
            }
        }
        // An entity it is given may be one of an aggregate that was being
        // changed: what is known of any other value is so of every one.
        let mut actions = (self.program.bodies.iter()).flat_map(|b| &b.actions);
        let called = (actions.find(|f| f.path == *action)).expect("the checker found the action");
        let unsaid = std::mem::take(&mut self.unsaid);
        for (k, slot) in args.iter().enumerate() {
            // The first is what it is called on.
            let k = k + 1;
            let value = env.lets[*slot].clone().expect("an argument");
            if self.has_entity(&called.refined.params[k], &mut Vec::new())
                && !self.known.contains(&value)
            {
                self.valid_param(called, k, &value, &mut each);
            }
        }
        if std::mem::replace(&mut self.unsaid, unsaid) {
            return;
        }
        let term = match each.is_empty() {
            true => "true".to_string(),
            false => format!("(and true {})", each.join(" ")),
        };
        self.obligations.push(Obligation {
            site,
            goal: Goal::Begins(*call),
            path: facts.to_vec(),
            term,
            approximate: self.unsure(),
            aside: false,
            called_with: None,
        });
    }

    /// Whether no two entities of one type in `value`, at any depth, have
    /// the same identity (SPEC.md §7.14.1). Where `of` says that `value` is
    /// an aggregate with an entity appended to it, only what is appended is
    /// asked about: an aggregate never holds two.
    fn distinct(&mut self, env: &Env<'_>, of: &Expr, path: Option<&[String]>) -> String {
        let mark = self.mark();
        let term = match appended_to(of) {
            Some((owner, item, inside)) => {
                let owner = self.eval(env, owner, path);
                let mut params = vec![owner.clone(); inside];
                params.extend(env.params.iter().cloned());
                let around = Env {
                    params,
                    lets: env.lets.clone(),
                    function: env.function,
                    runs: false,
                };
                let item = self.eval(&around, item, path);
                let there = self.held_in(&owner);
                let mut new = Vec::new();
                self.held_at(&item, &Held::default(), &mut new);
                self.apart(&there, &new, false)
            }
            None => {
                let value = self.eval(env, of, path);
                let once = self.held_in(&value);
                let again = self.held_in(&value);
                self.apart(&once, &again, true)
            }
        };
        if self.kept(&mark) {
            return term;
        }
        self.approximate = true;
        self.unknown("Bool")
    }

    /// Every entity in the owned lists of `value`, an aggregate or an
    /// entity, at any depth: one entry for all those that one position in
    /// each of the lists around it gives.
    fn held_in(&mut self, value: &Sym) -> Vec<Held> {
        let mut out = Vec::new();
        self.held_under(value, &Held::default(), &mut out);
        out
    }

    fn held_under(&mut self, value: &Sym, around: &Held, out: &mut Vec<Held>) {
        let Sym::Entity { entity, fields, .. } = value else {
            return;
        };
        let owned: Vec<(Ty, Sym)> = (Owner::of(self.program, *entity).fields.iter())
            .zip(fields)
            .filter_map(|(f, sym)| match &f.ty {
                Ty::List(item) if matches!(**item, Ty::EntityRef(_)) => {
                    Some(((**item).clone(), sym.clone()))
                }
                _ => None,
            })
            .collect();
        for (ty, list) in owned {
            match list {
                Sym::List(items) => {
                    for item in items.iter() {
                        self.held_at(item, around, out);
                    }
                }
                Sym::Items(count, Some(list)) => {
                    let position = self.each_name();
                    let item = self.item_at(list, &ty, &position);
                    let mut here = around.clone();
                    here.at.push((position, count));
                    self.held_at(&item, &here, out);
                }
                _ => self.approximate = true,
            }
        }
    }

    /// The entity `item` at `around`, and what it holds.
    fn held_at(&mut self, item: &Sym, around: &Held, out: &mut Vec<Held>) {
        let Sym::Entity { entity, fields, .. } = item else {
            self.approximate = true;
            return;
        };
        let key = Owner::of(self.program, *entity).key;
        out.push(Held {
            entity: Some((*entity, fields[key].clone())),
            ..around.clone()
        });
        self.held_under(item, around, out);
    }

    /// No entity of `a` has the identity of one of its type in `b`: with
    /// `same`, the two are the same entities read twice, and each is only
    /// compared with those before it.
    fn apart(&mut self, a: &[Held], b: &[Held], same: bool) -> String {
        let mut all = Vec::new();
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                if same && i > j {
                    continue;
                }
                let Some(equal) = self.same_identity(x, y) else {
                    continue;
                };
                let (binders, mut when) = apart::both(x, y);
                if same && i == j {
                    // Read twice: the first is before the second.
                    let mut before = "false".to_string();
                    for ((p, _), (q, _)) in x.at.iter().zip(&y.at).rev() {
                        before = format!("(or (< {p} {q}) (and (= {p} {q}) {before}))");
                    }
                    if before == "false" {
                        continue;
                    }
                    when.push(before);
                }
                all.push(match binders.is_empty() {
                    true if when.len() == 1 => format!("(not {equal})"),
                    true => format!("(=> (and {}) (not {equal}))", when.join(" ")),
                    false => format!(
                        "(forall ({}) (=> (and {}) (not {equal})))",
                        binders.join(" "),
                        when.join(" ")
                    ),
                });
            }
        }
        match all.is_empty() {
            true => "true".to_string(),
            false => format!("(and true {})", all.join(" ")),
        }
    }

    fn answer(&mut self, ty: &Ty) -> Sym {
        self.fresh += 1;
        let name = format!("answer {}", self.fresh);
        self.answer_named(ty, name)
    }

    /// What the statement `of` gives from outside.
    fn answer_of(&mut self, ty: &Ty, of: &FnStmt) -> Sym {
        let name = self.shared("answer", site_of(of));
        self.answer_named(ty, name)
    }

    fn answer_named(&mut self, ty: &Ty, name: String) -> Sym {
        let value = self.any(ty, &name, false);
        self.known_valid(ty, &value);
        value
    }

    /// The aggregate a store gives (SPEC.md §7.28.3, §7.34.3): what it was
    /// given with an identity the store made, the one it holds under
    /// `identity`, or what `withIdentity` makes of the two.
    fn identified(
        &mut self,
        aggregate: &str,
        of: Option<Sym>,
        identity: Option<Sym>,
        by: &FnStmt,
    ) -> Sym {
        let name = self.shared("answer", site_of(by));
        let ty = Ty::Aggregate(aggregate.to_string());
        let mut value = self.any(&ty, &name, false);
        let key = Owner::of(self.program, self.owner_index(aggregate)).key;
        let given = match &value {
            Sym::Entity { fields, .. } => fields[key].clone(),
            other => unreachable!("an aggregate, not {other:?}"),
        };
        if let Some(of) = of {
            value = of;
        }
        if let Sym::Entity { fields, .. } = &mut value {
            fields[key] = identity.unwrap_or(given);
        }
        self.known_valid(&ty, &value);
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
        self.known_valid(ty, &value);
        value
    }

    /// States that `value` is valid where the place being read is reached.
    fn known_valid(&mut self, ty: &Ty, value: &Sym) {
        let mut facts = Vec::new();
        self.when_valid(self.guards.clone(), |unit| {
            unit.valid(ty, value, &mut facts)
        });
        facts.into_iter().for_each(|fact| self.known(fact));
    }

    /// States `fact` where the place being read is reached.
    fn known(&mut self, fact: String) {
        let reached = match self.guards.len() {
            0 => "true".to_string(),
            _ => format!("(and true {})", self.guards.join(" ")),
        };
        self.learn(format!("(=> {reached} {fact})"));
    }

    /// How many parts are known one by one in what a call is given. The items of
    /// a list that is not known are none, so a function that calls itself for
    /// what is inside a value is given fewer each time only while the value is
    /// written out.
    fn parts(syms: &[Sym]) -> usize {
        let parts = |sym: &Sym| match sym {
            Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) | Sym::Items(..) => 0,
            Sym::Record(_, fields) => Self::parts(fields),
            Sym::Option { value, .. } => Self::parts(std::slice::from_ref(value)),
            Sym::List(items) => Self::parts(items),
            Sym::Choice { cases, .. } => Self::parts(cases),
            Sym::Entity { fields, held, .. } => Self::parts(fields) + Self::parts(held),
        };
        syms.iter().map(|sym| 1 + parts(sym)).sum()
    }

    /// The result of `function` as a function of `args`: the same for the same
    /// arguments, and nothing else is known of it. `None` where the arguments
    /// or the result cannot be told as terms.
    fn on_arguments(&mut self, function: usize, args: &[Sym]) -> Option<Sym> {
        let callee = self.function(self.program.first_alike(function));
        let result = callee.refined.result.as_ref().unwrap_or(&callee.result);
        let mut parts = Vec::new();
        if !args.iter().all(|a| self.flatten(a, &mut parts, false)) {
            return None;
        }
        self.applied(&result.clone(), &format!("kept {}", callee.name), &parts)
    }

    /// The result of the call of a kept function that is not known: each
    /// part of it a function of the arguments, where they are made of
    /// parts that are terms; otherwise a value about which nothing is
    /// known. It is valid where the call is reached.
    fn kept_call(&mut self, function: usize, args: &[Sym]) -> Sym {
        let callee = self.function(function);
        let result = callee.refined.result.as_ref().unwrap_or(&callee.result);
        let result = result.clone();
        let Some(value) = self.on_arguments(function, args) else {
            return self.opaque(&result, "result");
        };
        self.kept_called = true;
        self.given_before(callee, args);
        // Inside a reading "for every position" its rules are not
        // assumed: they would be one fact for every position.
        if self.bound == 0 {
            let mut facts = Vec::new();
            self.when_valid(self.guards.clone(), |unit| {
                unit.valid(&result, &value, &mut facts)
            });
            facts.into_iter().for_each(|fact| self.known(fact));
        }
        value
    }

    /// Compares the lists that `callee` is given with those it was given before: for
    /// equal ones it gives the same (SPEC.md §7.46.14).
    fn given_before(&mut self, callee: &'p Function, args: &[Sym]) {
        fn holds_list(sym: &Sym) -> bool {
            match sym {
                Sym::Items(..) => true,
                Sym::Record(_, all) | Sym::Choice { cases: all, .. } => all.iter().any(holds_list),
                Sym::Option { value, .. } => holds_list(value),
                Sym::List(items) => items.iter().any(holds_list),
                _ => false,
            }
        }
        if self.bound > 0 || !args.iter().any(holds_list) {
            return;
        }
        let before = self.lists_given.entry(callee.name.clone()).or_default();
        if before.iter().any(|earlier| earlier == args) {
            return;
        }
        before.push(args.to_vec());
        let earlier = before[..before.len() - 1].to_vec();
        // Whether it can be told that they are equal says nothing of an example.
        let compared = self.lists_compared;
        for earlier in earlier {
            for ((ty, was), is) in callee.refined.params.iter().zip(&earlier).zip(args) {
                if holds_list(is) && was != is {
                    self.equal(ty, was, is, true);
                }
            }
        }
        self.lists_compared = compared;
    }

    /// A function that is not known, read as another type by `callee`: one term,
    /// the same for the same function, whose calls are those of `call`.
    fn read_function(&mut self, callee: &'p Function, call: usize, was: &Sym) -> Sym {
        let mut parts = Vec::new();
        let term = match self.flatten(was, &mut parts, false) {
            true => self.applied(&Ty::Int, &format!("the function {}", callee.name), &parts),
            false => None,
        };
        let tag = match term {
            Some(Sym::Int(term)) => term,
            _ => self.unknown("Int"),
        };
        self.kept_tag_terms.insert(tag.clone());
        (self.read_functions).insert(tag.clone(), (call, was.clone()));
        Sym::Choice {
            tag,
            cases: Vec::new(),
        }
    }

    /// The parts of a value given to an unknown kept function, as terms
    /// with their sorts, in order; false where a part cannot be told by
    /// terms (a list inside an item of a list or made in a reading "for
    /// every position"). A known list gives its
    /// count and its items, a list of the unit its count and a term of its
    /// own (SPEC.md §7.50.6). A `Decimal` is its number and how many digits it is
    /// written with (§7.30.5), but with `numbers` equal ones are the same, and so
    /// are lists of them.
    fn flatten(
        &mut self,
        value: &Sym,
        out: &mut Vec<(&'static str, String)>,
        numbers: bool,
    ) -> bool {
        match value {
            Sym::Bool(t) => out.push(("Bool", t.clone())),
            Sym::Int(t) | Sym::Text(t) => out.push(("Int", t.clone())),
            Sym::Dec(t) => {
                out.push(("Real", t.clone()));
                if !numbers {
                    let Some(digits) = self.digits_of(t) else {
                        return false;
                    };
                    out.push(("Int", digits));
                }
            }
            Sym::Record(_, parts) => return parts.iter().all(|p| self.flatten(p, out, numbers)),
            Sym::Option { some, value } => {
                out.push(("Bool", some.clone()));
                // What it holds counts only where there is some, as `=` reads it.
                return self.flatten_where(some, value, out, numbers);
            }
            Sym::Choice { tag, cases } => {
                out.push(("Int", tag.clone()));
                // Only the case the tag names counts (all of them for a
                // tag of no case), as `=` reads them (`equal`), so equal
                // values give the same terms (SPEC.md §7.50.8).
                let n = cases.len();
                for (k, case) in cases.iter().enumerate() {
                    let counts = format!("(or (= {tag} {k}) (< {tag} 0) (>= {tag} {n}))");
                    if !self.flatten_where(&counts, case, out, numbers) {
                        return false;
                    }
                }
            }
            Sym::List(items) => {
                out.push(("Int", items.len().to_string()));
                return items.iter().all(|i| self.flatten(i, out, numbers));
            }
            Sym::Items(count, Some(list)) => {
                let Some(mut term) = self.list_term(*list) else {
                    return false;
                };
                if numbers {
                    term = self.numbers(&term);
                }
                // Lists of no items are one list: one term.
                out.push(("Int", count.clone()));
                out.push(("Int", format!("(ite (= {count} 0) 0 {term})")));
            }
            Sym::Entity {
                entity,
                fields,
                tags,
                held,
            } => {
                if !fields.iter().all(|f| self.flatten(f, out, numbers)) {
                    return false;
                }
                // The fields of a state count only where it is in that state.
                let dims = Owner::of(self.program, *entity).dims;
                let mut held = held.iter();
                for (dim, tag) in dims.iter().zip(tags) {
                    out.push(("Int", tag.clone()));
                    for (k, state) in dim.states.iter().enumerate() {
                        let is = format!("(= {tag} {k})");
                        for field in held.by_ref().take(state.fields.len()) {
                            if !self.flatten_where(&is, field, out, numbers) {
                                return false;
                            }
                        }
                    }
                }
            }
            Sym::Items(_, None) => return false,
        }
        true
    }

    /// The parts of `value` ([`Self::flatten`]) where `counts` holds, and elsewhere the
    /// same terms for every value.
    fn flatten_where(
        &mut self,
        counts: &str,
        value: &Sym,
        out: &mut Vec<(&'static str, String)>,
        numbers: bool,
    ) -> bool {
        let mut parts = Vec::new();
        if !self.flatten(value, &mut parts, numbers) {
            return false;
        }
        out.extend(parts.into_iter().map(|(sort, term)| {
            let none = match (counts, sort) {
                ("true", _) => return (sort, term),
                (_, "Bool") => "false",
                (_, "Real") => "0.0",
                _ => "0",
            };
            (sort, format!("(ite {counts} {term} {none})"))
        }));
        true
    }

    /// What stands for a list whose items are not all known: one term for it,
    /// and for a list made from others a function of what stands for those and of
    /// what else it is made from, so that lists made in the same way from the same
    /// are one. `None` for one made in a reading "for every position" that is not
    /// told by those positions.
    ///
    /// It tells the items of a list that has any, and not whether it has: a list that
    /// one side of an `if` makes empty is told as the other side is. So whoever reads
    /// it says how many items there are too (`flatten`), or that there are some
    /// (`same_lists`); and of a list made from others with more items than one of
    /// those, that one is read under its count.
    fn list_term(&mut self, list: usize) -> Option<String> {
        let list = self.one_value.list(list);
        if let Some(term) = self.list_terms.get(&list) {
            return Some(term.clone());
        }
        let made = |this: &mut Self, how: &str, parts: Vec<(&'static str, String)>| {
            let (sorts, terms): (Vec<_>, Vec<_>) = parts.into_iter().unzip();
            let function = quoted(&format!("{how} of {}", sorts.join(" ")));
            if !this.kept_funs.iter().any(|(f, ..)| *f == function) {
                (this.kept_funs).push((function.clone(), sorts, "Int"));
            }
            format!("({function} {})", terms.join(" "))
        };
        let term = match self.lists[list].clone() {
            // The one at those positions.
            ListDef::Named(name, outer) if !outer.is_empty() => {
                let function = quoted(&format!("the list {name}"));
                if !self.funs.has(&function) {
                    self.funs.add(function.clone(), outer.len(), "Int");
                }
                Some(format!("({function} {})", outer.join(" ")))
            }
            ListDef::Map { of, item, .. } => {
                let item = item.without_places();
                let how = self.items_made.iter().position(|i| *i == item);
                let how = how.unwrap_or_else(|| {
                    self.items_made.push(item);
                    self.items_made.len() - 1
                });
                let of = self.list_term(of)?;
                Some(made(
                    self,
                    &format!("every item made {how}"),
                    vec![("Int", of)],
                ))
            }
            ListDef::Append { of, count, item } if of.is_some() || count == "0" => {
                let of = match of {
                    Some(of) => self.list_term(of)?,
                    None => "0".to_string(),
                };
                let mut parts = vec![("Int", count.clone())];
                parts.push(("Int", format!("(ite (= {count} 0) 0 {of})")));
                (self.flatten(&item, &mut parts, false)).then(|| made(self, "appended", parts))
            }
            ListDef::Set { of, position, item } => {
                let mut parts = vec![("Int", self.list_term(of)?), ("Int", position)];
                (self.flatten(&item, &mut parts, false)).then(|| made(self, "set", parts))
            }
            ListDef::RemoveAt { of, position, .. } => {
                let of = self.list_term(of)?;
                Some(made(self, "removed", vec![("Int", of), ("Int", position)]))
            }
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => {
                let (then, otherwise) = (self.list_term(then)?, self.list_term(otherwise)?);
                Some(format!("(ite {cond} {then} {otherwise})"))
            }
            ListDef::Rounded(of) => self.list_term(of),
            ListDef::First(of) => {
                let count = self.made_counts.get(&list)?.clone();
                let of = self.list_term(of)?;
                Some(made(self, "first", vec![("Int", count), ("Int", of)]))
            }
            ListDef::Picked { .. } | ListDef::Walked { .. } => self.made_by_call(list),
            _ => None,
        };
        let every = self.bound_lists.first().is_some_and(|first| list >= *first);
        let term = match term {
            None if !every => {
                let term = quoted(&format!("kept list {list}"));
                self.kept_lists.push((list, term.clone()));
                term
            }
            term => self.named_list(term?)?,
        };
        self.list_terms.insert(list, term.clone());
        Some(term)
    }

    /// `term`, which stands for a list, or its name where it is long. One that reads
    /// what a list was before a round is left as it is, since that is looked for in
    /// it; `None` where that is too long to be of use.
    fn named_list(&mut self, term: String) -> Option<String> {
        if term.len() < LONG_TERM {
            return Some(term);
        }
        let positions = sums::outer(&term);
        for name in names_in(&term) {
            let known = name.starts_with("|each ")
                || name.starts_with("|term ")
                || self.consts.has(name)
                || (self.funs.has(name) && !name.starts_with(changes::MARK))
                || self.kept_funs.iter().any(|(f, ..)| f == name)
                || self.long_lists.iter().any(|(long, ..)| long == name)
                || (self.kept_lists.iter()).any(|(list, kept)| {
                    let before = |of: &str| of.starts_with("picked ");
                    kept == name
                        && !matches!(&self.lists[*list], ListDef::Named(of, _) if before(of))
                });
            if !known {
                return (term.len() < MAX_TERM).then_some(term);
            }
        }
        self.fresh += 1;
        let name = format!("|list {}|", self.fresh);
        let call = match positions.is_empty() {
            true => name.clone(),
            false => format!("({name} {})", positions.join(" ")),
        };
        self.long_lists.push((name, positions, term));
        Some(call)
    }

    /// What stands for `list` where a call made it: the call is the same function
    /// on its arguments.
    fn made_by_call(&mut self, list: usize) -> Option<String> {
        let by = self.made_by.get(&list)?.clone();
        let mut given = self.on_arguments(by.function, &by.args)?;
        for k in by.place {
            let Sym::Record(_, mut fields) = given else {
                return None;
            };
            given = fields.swap_remove(k);
        }
        match given {
            Sym::Items(_, Some(named)) => self.list_term(named),
            _ => None,
        }
    }

    /// Notes for each list that a loop made in `result` that the call of
    /// `function` on `args` gave it, unless one inside it did.
    /// The lists before `since` were there before the call, which may give back one
    /// it was given.
    fn note_made(
        &mut self,
        function: usize,
        args: &[Sym],
        since: usize,
        result: &Sym,
        place: &mut Vec<usize>,
    ) {
        match result {
            Sym::Items(_, Some(list))
                if *list >= since
                    && matches!(
                        self.lists[*list],
                        ListDef::Picked { .. } | ListDef::Walked { .. }
                    ) =>
            {
                self.made_by.entry(*list).or_insert_with(|| MadeBy {
                    function,
                    args: args.to_vec(),
                    place: place.clone(),
                });
            }
            Sym::Record(_, fields) => {
                for (k, field) in fields.iter().enumerate() {
                    place.push(k);
                    self.note_made(function, args, since, field, place);
                    place.pop();
                }
            }
            _ => {}
        }
    }

    /// That what stands for two lists is the same where they are equal, for each
    /// two that were compared, for every position that reads.
    fn same_terms(&self) -> Vec<String> {
        (self.same_lists.iter())
            .filter_map(|(a, b, equal)| {
                let (a, b) = (self.list_terms.get(a)?, self.list_terms.get(b)?);
                Some(sums::for_every(format!("(=> {equal} (= {a} {b}))")))
            })
            .collect()
    }

    /// Whether two items of [`Expr::ListMap`] are the same, wherever they are
    /// written.
    fn same_item(a: &Expr, b: &Expr) -> bool {
        a == b || a.without_places() == b.without_places()
    }

    /// `value` with every function in it as one term, of which nothing is known
    /// but that it is the same for equal functions.
    fn functions_as_terms(&mut self, value: Sym, ty: &Ty) -> Sym {
        match (value, ty) {
            (function @ Sym::Choice { .. }, Ty::Choice(name)) if name.starts_with("function(") => {
                let tag = self.one_term(&function);
                self.kept_tag_terms.insert(tag.clone());
                Sym::Choice {
                    tag,
                    cases: Vec::new(),
                }
            }
            (value, Ty::Refined { base, .. } | Ty::Identity { base, .. }) => {
                self.functions_as_terms(value, base)
            }
            (Sym::Option { some, value }, Ty::Option(inner)) => Sym::Option {
                some,
                value: Box::new(self.functions_as_terms(*value, inner)),
            },
            (Sym::List(items), Ty::List(inner)) => {
                let items = (items.iter())
                    .map(|item| self.functions_as_terms(item.clone(), inner))
                    .collect();
                Sym::List(Rc::new(items))
            }
            (Sym::Record(index, fields), _) => {
                let types = self.program.value_fields[index].clone();
                let fields = (fields.into_iter().zip(&types))
                    .map(|(field, ty)| self.functions_as_terms(field, ty))
                    .collect();
                Sym::Record(index, fields)
            }
            (Sym::Choice { tag, cases }, Ty::Choice(choice)) if !cases.is_empty() => {
                let types = self.choice(choice).cases.clone();
                let cases = (cases.into_iter().zip(&types))
                    .map(|(case, ty)| self.functions_as_terms(case, ty))
                    .collect();
                Sym::Choice { tag, cases }
            }
            (value, _) => value,
        }
    }

    /// A function as one term, which is the same for equal functions.
    fn one_term(&mut self, function: &Sym) -> String {
        match function {
            Sym::Choice { tag, cases } if cases.is_empty() => tag.clone(),
            _ => {
                let mut parts = Vec::new();
                if !self.flatten(function, &mut parts, false) {
                    return self.unknown("Int");
                }
                match self.applied(&Ty::Int, "the function", &parts) {
                    Some(Sym::Int(term)) => term,
                    _ => self.unknown("Int"),
                }
            }
        }
    }

    /// A value of type `ty` whose parts are the functions named after
    /// `name` applied to `args`; none for a type with a part that is not
    /// a term (a list, a choice). One function for each list of sorts that `args` have:
    /// known lists of other lengths, and what other functions keep, have other sorts.
    fn applied(&mut self, ty: &Ty, name: &str, args: &[(&'static str, String)]) -> Option<Sym> {
        let sorts: Vec<&str> = args.iter().map(|(s, _)| *s).collect();
        let name = format!("{name} of {}", sorts.join(" "));
        self.applied_part(ty, &name, args, false)
    }

    /// `applied`; `one`: the list is a part that is held as one ([`boxed`]).
    fn applied_part(
        &mut self,
        ty: &Ty,
        name: &str,
        args: &[(&'static str, String)],
        one: bool,
    ) -> Option<Sym> {
        let leaf = |this: &mut Self, sort: &'static str, part: &str| {
            let function = quoted(part);
            if !this.kept_funs.iter().any(|(f, _, _)| *f == function) {
                let sorts = args.iter().map(|(s, _)| *s).collect();
                this.sums.declared(&function, sort);
                this.kept_funs.push((function.clone(), sorts, sort));
            }
            let terms: Vec<&str> = args.iter().map(|(_, t)| t.as_str()).collect();
            match terms.is_empty() {
                true => function,
                false => format!("({function} {})", terms.join(" ")),
            }
        };
        Some(match ty {
            Ty::Bool => Sym::Bool(leaf(self, "Bool", name)),
            Ty::Int => Sym::Int(leaf(self, "Int", name)),
            Ty::Decimal => Sym::Dec(leaf(self, "Real", name)),
            Ty::String | Ty::Date | Ty::Instant => Sym::Text(leaf(self, "Int", name)),
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => {
                return self.applied_part(base, name, args, false);
            }
            Ty::Option(inner) => {
                // Each part its own function: `?` is in no field's name.
                let some = leaf(self, "Bool", &format!("{name} is set"));
                Sym::Option {
                    some,
                    value: Box::new(self.applied_part(inner, &format!("{name}?"), args, false)?),
                }
            }
            Ty::ValueRef(value) => {
                let index = self.value_index(value);
                let fields = self.program.values[index].fields.clone();
                let mut parts = Vec::new();
                for (k, f) in fields.iter().enumerate() {
                    let one = self.program.boxed.field(index, k);
                    let part = format!("{name}.{}", f.name);
                    parts.push(self.applied_part(&f.ty, &part, args, one)?);
                }
                Sym::Record(index, parts)
            }
            // The list at its arguments, as one inside an item of a list is the
            // one at the places of that.
            Ty::List(_) => {
                let count = match one {
                    true => "1".to_string(),
                    false => leaf(self, "Int", &format!("count({name})")),
                };
                let mut places = Vec::new();
                for (sort, term) in args {
                    places.push(match *sort {
                        "Int" => term.clone(),
                        "Bool" => format!("(ite {term} 1 0)"),
                        _ => return None,
                    });
                }
                Sym::Items(count, Some(self.list_in(name.to_string(), places)))
            }
            _ => return None,
        })
    }

    /// Whether what is read is in a function that the body calls, where what that one
    /// calls is not read ([`joins::Reading::Kept`]).
    fn is_called_inside(&self) -> bool {
        let read = self.stack.last().map(|r| self.function(r.function));
        (self.keeps_calls.zip(read)).is_some_and(|(body, read)| !std::ptr::eq(body, read))
    }

    /// The result of a call: the callee's body on the arguments. A call
    /// to a function that is being read already (a function that calls
    /// itself, SPEC.md §7.17.4) is not read through: its result is a
    /// valid value of the result type about which nothing else is known.
    fn call(&mut self, function: usize, args: Vec<Sym>) -> Sym {
        let callee = self.function(function);
        if self.rules.is_given(function) {
            return self.kept_call(function, &args);
        }
        if self.is_called_inside() && guess::has_loop(&callee.body) {
            self.kept_for_every |= self.bound > 0;
            return self.kept_call(function, &args);
        }
        // The call of a function kept in a field that is not known
        // (SPEC.md §7.50.6): the same function on the same arguments gives
        // the same result, and nothing else is known of it.
        let mut again = 1;
        let reads = match callee.role {
            Role::Reads { call } => Some(call),
            _ => None,
        };
        // A function type and what reads one as another have it last.
        if (reads.is_some() || callee.name.starts_with("function("))
            && let Some(Sym::Choice { tag, cases }) = args.last()
        {
            // One read as this type is called as what it was (SPEC.md §7.63.6).
            if let Some((call, was)) = self.read_functions.get(tag).cloned()
                && reads.is_none()
            {
                let kept = self.kept_call(function, &args);
                let mut args = args;
                *args.last_mut().expect("the function") = was;
                let result = self.call(call, args);
                // The same function gives the same, as any other that is not
                // known does.
                let ty = callee.refined.result.as_ref().unwrap_or(&callee.result);
                if self.bound == 0 {
                    let fact = self.same(&ty.clone(), &kept, &result);
                    self.known(fact);
                }
                return result;
            }
            // One of several that are known, by what was tested: each is
            // called where it is the one.
            if let Some((cond, then, otherwise)) = one_of_known(tag)
                && !cases.is_empty()
                && self.apart < APART
            {
                self.apart += 1;
                let not = format!("(not {cond})");
                let cases = cases.clone();
                let mut each = [(cond.clone(), then), (not, otherwise)].map(|(guard, tag)| {
                    let mut args = args.clone();
                    let cases = cases.clone();
                    *args.last_mut().expect("the function") = Sym::Choice { tag, cases };
                    self.guards.push(guard);
                    let result = self.call(function, args);
                    self.guards.pop();
                    Some(result)
                });
                self.apart -= 1;
                let [then, otherwise] = each.each_mut().map(|r| r.take().expect("a result"));
                return self.choose_on(&cond, then, otherwise);
            }
            if tag.parse::<usize>().is_err() || cases.is_empty() {
                return match reads {
                    Some(call) => self.read_function(callee, call, &args[0]),
                    None => self.kept_call(function, &args),
                };
            }
            again = CALLS_THROUGH_FUNCTIONS;
        }
        // A lambda is called again by a function made of functions.
        if callee.name.contains(".lambda") || self.calls_read.contains(&function) {
            again = CALLS_THROUGH_FUNCTIONS;
        }
        // What walks a value written out part by part ends where that does.
        if again == 1
            && self.inside_themselves < READ_INSIDE_THEMSELVES
            && let Some(outer) = self.stack.iter().rev().find(|r| r.function == function)
            && Self::parts(&args) < Self::parts(&outer.args)
        {
            self.inside_themselves += 1;
            again = usize::MAX;
        }
        if self.stack.iter().filter(|r| r.function == function).count() >= again
            && !self.reads_in_itself(function)
        {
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
        let remembered =
            (self.bound == 0 && self.position.is_empty() && args.iter().all(Self::numbered))
                .then(|| args.clone());
        // The same function on the same arguments gives the same result
        // (SPEC.md §7.43.5): where an earlier reading's facts hold here, its
        // result is this one's, and the body is not read again. Reading it again would only name a second copy of
        // what the first knows (each loop's rounds, the lists it builds),
        // said to be the first by `same_call`: as true, but every proof
        // about the two must then go through that link.
        let earlier = remembered.as_ref().and_then(|args| {
            (self.same_calls(function, args).into_iter())
                .find(|k| self.known_here(&self.calls[*k]) && self.is_remembered(*k))
        });
        if let Some(k) = earlier {
            let earlier = &self.calls[k];
            let result = earlier.result.clone();
            self.approximate |= earlier.approximate;
            self.loose |= earlier.loose;
            self.is_call(Some(k));
            return result;
        }
        // Whether reading the body needs a value about which nothing is
        // known: only then can two readings tell less than that the
        // results are one.
        if !self.reads_through() || !self.enters(function) {
            let result = callee.refined.result.as_ref().unwrap_or(&callee.result);
            return self.opaque(result, "result");
        }
        if let Some(value) = self.constant_value(function) {
            return value;
        }
        let approximate = std::mem::replace(&mut self.approximate, false);
        let loose = std::mem::replace(&mut self.loose, false);
        let mut env = Env {
            params: args,
            lets: vec![None; callee.let_types.len()],
            function: Some(callee),
            runs: true,
        };
        self.stack.push(Entered {
            function,
            args: env.params.clone(),
        });
        let given = env.params.clone();
        let every =
            (self.bound > self.rounds.len() || !self.position.is_empty()).then(|| self.stated());
        let named = self.named_so_far();
        let lists = self.lists.len();
        // What it needs was asked before it.
        let calling = self.calling.take();
        let result = match callee.asks() {
            Some((of, _)) => {
                let body = self.whether(function, of);
                self.quietly(|unit| unit.alone(|unit| unit.block(&mut env, &body, None)))
            }
            None => self.alone(|unit| unit.block(&mut env, &callee.body, None)),
        };
        self.calling = calling;
        self.stack.pop();
        self.is_done();
        if let Some(mark) = every
            && (self.consts.list.len() > mark.consts
                || self.extra.len() > mark.extra
                || self.approximate)
        {
            self.take_back(&mark);
            (self.approximate, self.loose) = (approximate, loose);
            self.is_call(None);
            return self.alone_call(function, &given);
        }
        let result = result.expect("a function returns").value;
        self.promised(callee, env.params, &result);
        let (body_approximate, body_loose) = (self.approximate, self.loose);
        let unknown = body_approximate || body_loose;
        self.approximate |= approximate;
        self.loose |= loose;
        let calls = self.calls.len();
        let quantified =
            matches!(&result, Sym::Bool(t) if t.contains("(exists ") || t.contains("(forall "));
        let exact = !(unknown || quantified || named != self.named_so_far());
        // One term that names nothing is written the same when it is read again.
        let names = !exact || !matches!(&result, Sym::Bool(_) | Sym::Int(_) | Sym::Text(_));
        if let Some(args) = remembered.filter(|_| names) {
            self.same_call(function, args, &result, (body_approximate, body_loose));
        }
        self.is_call((self.calls.len() > calls).then_some(calls));
        if self.position.is_empty() && self.bound == self.rounds.len() {
            self.note_made(function, &given, lists, &result, &mut Vec::new());
            self.name_call(function, &given, &result, exact);
        }
        result
    }

    /// The calls that say whether a round of a loop appends to a list.
    fn round_tests(&self) -> Vec<NamedCall> {
        let sizes: String = (self.picked_lists.iter())
            .map(|list| format!("(assert {})\n", list.size))
            .collect();
        (self.named_calls.iter())
            .filter(|call| with_calls(&sizes, std::slice::from_ref(call)).is_some())
            .cloned()
            .collect()
    }

    /// Notes what the call of `function` on `args` gave, so that where the same
    /// call is met again it is seen to give the same, though its items are not
    /// the same terms there. `exact` says that all of it is said by its arguments.
    fn name_call(&mut self, function: usize, args: &[Sym], result: &Sym, exact: bool) {
        // What it gave is there to be read on equal arguments too.
        if exact {
            return;
        }
        let call = ReadCall {
            function: self.program.first_alike(function),
            args: args.to_vec(),
            result: result.clone(),
            from: self.obligations.len(),
        };
        match self.rounds.is_empty() {
            true => {
                if self.compares_calls {
                    self.given_before(self.function(call.function), &call.args);
                    if self.read_calls.iter().any(|c| c.function == call.function) {
                        self.compared_calls = true;
                        self.meet(call.function, false);
                    }
                }
                if self.met.contains_key(&call.function) {
                    self.tie_call(&call);
                }
                self.read_calls.push(call);
            }
            // What is read in a round is named there, where its names are known.
            false => {
                self.meet(call.function, false);
                self.tie_call(&call);
            }
        }
    }

    /// Notes that `function` is met in a round of a loop, or on its arguments
    /// alone, and names the calls of it before.
    fn meet(&mut self, function: usize, alone: bool) {
        let first = !self.met.contains_key(&function);
        *self.met.entry(function).or_default() |= alone;
        if !first {
            return;
        }
        let read: Vec<ReadCall> = (self.read_calls.iter())
            .filter(|call| call.function == function)
            .cloned()
            .collect();
        // Those were read outside any round.
        let rounds = std::mem::take(&mut self.rounds);
        let guards = std::mem::take(&mut self.guards);
        read.iter().for_each(|call| self.tie_call(call));
        (self.rounds, self.guards) = (rounds, guards);
    }

    /// Notes that `call` gave what its function gives on its arguments.
    fn tie_call(&mut self, call: &ReadCall) {
        let Some(named) = self.on_arguments(call.function, &call.args) else {
            return;
        };
        let callee = self.function(call.function);
        let ty = callee.refined.result.as_ref().unwrap_or(&callee.result);
        let approximate = self.approximate;
        let same = self.same(&ty.clone(), &named, &call.result);
        self.approximate = approximate;
        let binders: Vec<String> = (self.rounds.iter()).map(|r| format!("({r} Int)")).collect();
        let tie = match binders.is_empty() {
            true => same,
            false => {
                let guards = self.guards.join(" ");
                format!(
                    "(forall ({}) (=> (and true {guards}) {same}))",
                    binders.join(" ")
                )
            }
        };
        let test = match (&call.result, named) {
            (Sym::Bool(body), Sym::Bool(name))
                if !binders.is_empty()
                    && (body.contains("(exists ") || body.contains("(forall ")) =>
            {
                Some((body.clone(), name))
            }
            _ => None,
        };
        let (mut args, mut gives) = (Vec::new(), Vec::new());
        let told = self.rounds.is_empty()
            && call.args.iter().all(|a| self.flatten(a, &mut args, false))
            && self.flatten(&call.result, &mut gives, false);
        if !told {
            (args, gives) = (Vec::new(), Vec::new());
        }
        self.named_calls.push(NamedCall {
            function: call.function,
            rounds: self.rounds.clone(),
            from: call.from,
            test,
            tie,
            args,
            gives,
        });
    }

    /// The call of `function` on `args` where its body cannot be read: in a
    /// reading "for every position", which can state nothing of one.
    fn alone_call(&mut self, function: usize, args: &[Sym]) -> Sym {
        self.alone_calls += 1;
        self.meet(self.program.first_alike(function), true);
        self.kept_call(function, args)
    }

    /// Reads the program's constants as `constants` says, before anything else is
    /// read.
    fn take_constants(&mut self, constants: Constants) {
        self.constants = constants.clone();
        if let Constants::Values(known) = constants {
            for function in known {
                let callee = self.function(function);
                let gives = callee.refined.result.as_ref().unwrap_or(&callee.result);
                let result = self.opaque(&gives.clone(), &callee.name);
                self.note_constant(&result);
                self.promised(callee, Vec::new(), &result);
                self.approximate = false;
                self.remember(Call {
                    function,
                    args: Vec::new(),
                    result,
                    guards: Vec::new(),
                    rounds: Vec::new(),
                    approximate: false,
                    loose: false,
                });
            }
        }
    }

    /// What `function`, which takes nothing, gives, where only that it is a
    /// value of its type and as promised is to be known of it
    /// ([`Constants::Values`]).
    fn constant_value(&mut self, function: usize) -> Option<Sym> {
        let callee = self.function(function);
        let gives = callee.refined.result.as_ref().unwrap_or(&callee.result);
        let Constants::Values(known) = &self.constants else {
            return None;
        };
        let known = known.contains(&function);
        if !callee.refined.params.is_empty() || !self.holds_list(gives) {
            return None;
        }
        if let Some(call) = self.same_calls(function, &[]).first().copied() {
            return Some(self.calls[call].result.clone());
        }
        if !known && !self.unknown_constants.contains(&function) {
            self.unknown_constants.push(function);
        }
        Some(self.opaque(&gives.clone(), "result"))
    }

    /// Whether a value of type `ty` is a list, or has one in it.
    fn holds_list(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => self.holds_list(base),
            Ty::Option(inner) => self.holds_list(inner),
            Ty::ValueRef(value) => {
                let fields = &self.program.values[self.value_index(value)].fields;
                fields.iter().any(|f| self.holds_list(&f.ty))
            }
            Ty::Bool | Ty::Int | Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => false,
            _ => true,
        }
    }

    /// The remembered calls of `function` on `args`, by their place in `calls`.
    fn same_calls(&self, function: usize, args: &[Sym]) -> Vec<usize> {
        let function = self.program.first_alike(function);
        let args: Vec<Sym> = args.iter().map(|a| self.one_value.first(a)).collect();
        let alike = self.calls_by.get(&glance(function, &args));
        (alike.into_iter().flatten().copied())
            .filter(|k| {
                let call = &self.calls[*k];
                call.function == function && self.all_identical(&call.args, &args)
            })
            .collect()
    }

    fn remember(&mut self, mut call: Call) {
        call.function = self.program.first_alike(call.function);
        call.args = (call.args.iter())
            .map(|a| self.one_value.first(a))
            .collect();
        let glance = glance(call.function, &call.args);
        (self.calls_by.entry(glance).or_default()).push(self.calls.len());
        self.calls.push(call);
    }

    fn all_identical(&self, a: &[Sym], b: &[Sym]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.identical(a, b))
    }

    /// Whether every list in `sym` is one whose items are known by
    /// position, or known one by one.
    fn numbered(sym: &Sym) -> bool {
        match sym {
            Sym::Items(_, None) => false,
            Sym::Items(_, Some(_)) | Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) => {
                true
            }
            Sym::Record(_, parts) => parts.iter().all(Self::numbered),
            Sym::Entity { fields, held, .. } => fields.iter().chain(held).all(Self::numbered),
            Sym::Option { value, .. } => Self::numbered(value),
            Sym::Choice { cases, .. } => cases.iter().all(Self::numbered),
            Sym::List(items) => items.iter().all(Self::numbered),
        }
    }

    /// Whether `a` and `b` are the same value as the proofs read it: a
    /// known list shared by both is the same without reading its items.
    fn identical(&self, a: &Sym, b: &Sym) -> bool {
        let all = |x: &[Sym], y: &[Sym]| {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.identical(x, y))
        };
        match (a, b) {
            (Sym::List(x), Sym::List(y)) => Rc::ptr_eq(x, y) || all(x, y),
            (Sym::Record(v, x), Sym::Record(w, y)) => v == w && all(x, y),
            (Sym::Option { some: s, value: x }, Sym::Option { some: t, value: y }) => {
                s == t && self.identical(x, y)
            }
            (Sym::Choice { tag: s, cases: x }, Sym::Choice { tag: t, cases: y }) => {
                s == t && all(x, y)
            }
            (
                Sym::Entity {
                    entity: e,
                    fields: x,
                    tags: s,
                    held: h,
                },
                Sym::Entity {
                    entity: f,
                    fields: y,
                    tags: t,
                    held: i,
                },
            ) => e == f && s == t && all(x, y) && all(h, i),
            (Sym::Dec(x), Sym::Dec(y)) => x == y && self.tells_digits(x),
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
        let earlier: Vec<Sym> = (self.same_calls(function, &args).into_iter())
            .take(1)
            .map(|k| self.calls[k].result.clone())
            .collect();
        for before in earlier {
            let mut one_value = std::mem::take(&mut self.one_value);
            one_value.note(&before, result, &|term| self.tells_digits(term));
            self.one_value = one_value;
            let fact = self.same(&ty, &before, result);
            self.links.push(fact.clone());
            self.state(fact);
        }
        self.remember(Call {
            function,
            args,
            result: result.clone(),
            guards: self.guards.clone(),
            rounds: self.rounds.clone(),
            approximate: read.0,
            loose: read.1,
        });
    }

    /// Whether what the reading of `call` stated holds here.
    fn known_here(&self, call: &Call) -> bool {
        self.rounds.starts_with(&call.rounds)
            && call.guards.iter().all(|guard| self.guards.contains(guard))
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
            | (_, Sym::Text(x), Sym::Text(y)) => format!("(= {x} {y})"),
            (_, Sym::Dec(x), Sym::Dec(y)) => match (self.digits_of(x), self.digits_of(y)) {
                (Some(_), Some(_)) => self.equal_decimals(x, y, true),
                _ => format!("(= {x} {y})"),
            },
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
                if x.len() != y.len() {
                    return "true".to_string();
                }
                let cases = self.choice(choice).cases.clone();
                let mut terms = vec![format!("(= {s} {t})")];
                for (k, (case, (x, y))) in cases.iter().zip(x.iter().zip(y)).enumerate() {
                    let part = self.same(case, x, y);
                    terms.push(format!("(=> (= {s} {k}) {part})"));
                }
                format!("(and {})", terms.join(" "))
            }
            (
                Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_),
                Sym::Entity {
                    entity,
                    fields: x,
                    tags: s,
                    ..
                },
                Sym::Entity {
                    fields: y, tags: t, ..
                },
            ) => {
                let decl = self.owner(*entity);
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
                // Items that hold lists of their own type have no end: what
                // is said of those is that there are as many (as in
                // `equal_items`).
                if x == y || self.compares(element) {
                    return counts;
                }
                // Parts held as lists of one item.
                if (m.as_str(), n.as_str()) == ("1", "1") {
                    let p = self.item_at(x, element, "0");
                    let q = self.item_at(y, element, "0");
                    self.items_compared.push((**element).clone());
                    let items = self.same(element, &p, &q);
                    self.items_compared.pop();
                    return items;
                }
                // The items, read for every position at once; where that
                // needs a value about which nothing is known, the counts.
                let position = self.each_name();
                let mark = self.mark();
                let p = self.item_at(x, element, &position);
                let q = self.item_at(y, element, &position);
                self.items_compared.push((**element).clone());
                let items = self.same(element, &p, &q);
                self.items_compared.pop();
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
        // Inside a reading "for every position" nothing is assumed, but for what the items
        // of a list keep, read as a round of a loop.
        let every = self.bound > self.rounds.len() || !self.position.is_empty();
        let assumed = self.bound == 0 || (self.calls_in_items && !every);
        if callee.refined.ensures.is_empty() || !assumed {
            return;
        }
        let of = declared_name(&callee.name);
        let promises = callee.refined.ensures.iter().map(|rule| Rule {
            kind: "ensures",
            name: rule.name.clone(),
            of: of.to_string(),
        });
        self.rules.promised.extend(promises);
        // A promise is kept for arguments that keep `requires`: only
        // then was it proved.
        let mut reached = vec!["true".to_string()];
        reached.extend(self.guards.iter().cloned());
        let mut env = Env {
            params: args,
            lets: Vec::new(),
            function: None,
            runs: false,
        };
        for rule in &callee.requires {
            let term = self.boolean(&env, &rule.expr, None);
            reached.push(term);
        }
        let reached = format!("(and {})", reached.join(" "));
        env.params.push(result.clone());
        for rule in &callee.refined.ensures {
            let term = self.boolean(&env, &rule.expr, None);
            let fact = format!("(=> {reached} {term})");
            // A function gives a result as promised of whatever it may be given; a
            // command that ended well says something of what it was given.
            if (self.program.functions.iter()).any(|f| std::ptr::eq(f, callee)) {
                self.given.promises(&fact);
            }
            self.learn(fact);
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
            Sym::List(items) => {
                Sym::List(Rc::new(all(self, Rc::unwrap_or_clone(items).items).into()))
            }
            Sym::Items(count, Some(list)) if list >= since => {
                let list = self.renamed_list(list, from, to, since);
                Sym::Items(r(count), Some(list))
            }
            Sym::Items(count, list) => Sym::Items(r(count), list),
            Sym::Choice { tag, cases } => Sym::Choice {
                tag: r(tag),
                cases: all(self, cases),
            },
            Sym::Entity {
                entity,
                fields,
                tags,
                held,
            } => Sym::Entity {
                entity,
                fields: all(self, fields),
                tags: tags.into_iter().map(r).collect(),
                held: all(self, held),
            },
        }
    }

    /// The list `list`, made since `since`, made again with the name
    /// `from` replaced by the term `to` in every part of it (`renamed`).
    fn renamed_list(&mut self, list: usize, from: &str, to: &str, since: usize) -> usize {
        // One list is in many others (one per branch that changed it): it
        // is renamed once.
        let key = (list, from.to_string(), to.to_string(), since);
        if let Some(&known) = self.renamed_lists.get(&key) {
            return known;
        }
        let made = self.rename_list(list, from, to, since);
        if made != list
            && !self.made_by.contains_key(&made)
            && let Some(by) = self.made_by.get(&list).cloned()
        {
            let args = (by.args.into_iter())
                .map(|arg| self.renamed(arg, from, to, since))
                .collect();
            self.made_by.insert(made, MadeBy { args, ..by });
        }
        self.renamed_lists.insert(key, made);
        made
    }

    fn rename_list(&mut self, list: usize, from: &str, to: &str, since: usize) -> usize {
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
                element,
                item,
            } => ListDef::Map {
                of: of(self, o),
                element,
                item,
            },
            // Made in a round of another loop: its rounds, the round it is
            // made in named now.
            ListDef::Walked {
                round,
                item,
                since: before,
            } => ListDef::Walked {
                round,
                item: self.renamed(item, from, to, since),
                since: before,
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
            ListDef::First(o) => ListDef::First(of(self, o)),
            ListDef::Picked {
                of: o,
                count,
                round,
                item,
                rank,
                spot,
                added,
                since: before,
            } => ListDef::Picked {
                of: o.map(|o| of(self, o)),
                count: r(&count),
                round,
                item: self.renamed(item, from, to, since),
                // Inside other rounds the ranks are a function of them too.
                rank: r(&rank),
                spot: spot.map(|spot| Spot {
                    name: spot.name,
                    of: r(&spot.of),
                }),
                added: r(&added),
                since: before,
            },
        };
        let count = r(&self.made_counts[&list]);
        self.one_list(count, def)
    }

    /// Whether a value reads the name `name`: in a term, or through a list
    /// made since `since`.
    fn reads(sym: &Sym, name: &str, since: usize) -> bool {
        let all = |syms: &[Sym]| syms.iter().any(|s| Self::reads(s, name, since));
        match sym {
            Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => t.contains(name),
            Sym::Record(_, fields) => all(fields),
            Sym::Option { some, value } => some.contains(name) || Self::reads(value, name, since),
            Sym::List(items) => all(items),
            Sym::Items(count, list) => {
                count.contains(name) || list.is_some_and(|list| list >= since)
            }
            Sym::Choice { tag, cases } => tag.contains(name) || all(cases),
            Sym::Entity {
                fields, tags, held, ..
            } => all(fields) || all(held) || tags.iter().any(|t| t.contains(name)),
        }
    }

    /// Reads a loop whose rounds only add to the `var`s declared before
    /// it (SPEC.md §7.46.1): `total := total + e`, also inside an `if`,
    /// where neither `e` nor a condition reads one of them. After the loop
    /// each is what it was plus the sum, over the loop's numbers, of what
    /// a round adds to it. `None` when the loop does more, returns, or
    /// needs a value about which nothing is known.
    fn added(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        (from, to): (&str, &str),
        changes: &Changes<'_>,
        told: Option<Left<'_>>,
        group: &[usize],
    ) -> Option<Vec<(usize, Sym)>> {
        // Inside another reading "for every position" a sum depends on
        // that position too: its functions `P` take it (SPEC.md §7.46.6).
        // Where the parts of an item are being made, it is not read.
        if !self.position.is_empty() {
            return None;
        }
        let mut markers = Vec::new();
        let mut named = Vec::new();
        let mut before = Vec::new();
        for &k in group {
            let cell = &changes.cells[k];
            let old = self.get(env, cell);
            let sort = match old {
                Sym::Int(_) => sums::Sort::Int,
                Sym::Dec(_) => sums::Sort::Real,
                _ => return None,
            };
            let marker = match cell {
                Cell::Slot(s) => format!("|added {s}|"),
                Cell::Part { .. } => format!("|added part {k}|"),
            };
            let sym = match sort {
                sums::Sort::Int => Sym::Int(marker.clone()),
                sums::Sort::Real => Sym::Dec(marker.clone()),
            };
            named.push((k, Before::Unknown(sym)));
            before.push(old);
            markers.push((k, marker, sort));
        }
        let round = self.each_name();
        let range = format!("(and (<= {from} {round}) (<= {round} {to}))");
        let mut after = env.copy();
        let guards = self.guards.len();
        let mark = self.mark();
        self.rounds.push(round.clone());
        after.lets[parts.slot] = Some(Sym::Int(round.clone()));
        self.guards.push(range);
        let left = self.left_before(env, parts, (from, &round), changes, told);
        named.extend(left.into_iter().filter(|(k, _)| !group.contains(k)));
        self.round_begins(&mut after, changes, &round, &named);
        let since = self.lists.len();
        let names: Vec<&str> = markers.iter().map(|m| &m.1[..]).collect();
        let reached = self.round_ran(parts.body, &names);
        let returned = self.block(&mut after, parts.body, None);
        self.shared.ends.pop();
        self.guards.truncate(guards);
        let terms: Vec<Sym> = (group.iter())
            .map(|k| self.get(&after, &changes.cells[*k]))
            .collect();
        if !self.round_kept(&mark) {
            return None;
        }
        self.round_stated(&mark, &names);
        if let Some(ret) = returned {
            let round = round.clone();
            let names = [&names[..], &[changes::MARK]].concat();
            self.rounds_end(
                (from, to),
                &mut Ending::new(parts.body, round, ret, since, reached),
                &names,
            );
        }
        // Those of which each round adds what the rounds before say nothing of; the
        // others are known another way, or not.
        let mut deltas = Vec::new();
        for (at, (_, marker, sort)) in markers.iter().enumerate() {
            let (Sym::Int(term) | Sym::Dec(term)) = &terms[at] else {
                continue;
            };
            let Some(delta) = sums::delta(term, marker) else {
                continue;
            };
            let read = self.reads_before(&Sym::Int(delta.clone()));
            if !read && !markers.iter().any(|(_, m, _)| delta.contains(m.as_str())) {
                deltas.push((at, delta, *sort));
            }
        }
        let mut values = Vec::new();
        for (at, delta, sort) in deltas {
            self.sums.known = self.guards.clone();
            let (first, last) = (self.spelled(from, true), self.spelled(to, true));
            let each = self.spelled(&delta, false);
            // A sum of a long term is as much to read as the term is.
            self.reading(each.len() / 4);
            let sum = self.sums.sum(&first, &last, &round, &each, sort);
            if let Some(sum) = &sum {
                self.sums.whole((&first, &last), &round, &each, sort, sum);
            }
            self.sums.known.clear();
            self.sums.leaned = false;
            let Some(sum) = sum else { continue };
            let value = match before[at].clone() {
                Sym::Int(old) => Sym::Int(format!("(+ {old} {sum})")),
                Sym::Dec(old) => Sym::Dec({
                    let each = each.replace(&round, "|round|");
                    self.summed(&old, &sum, &[&first, &last, &each])
                }),
                _ => unreachable!("a number"),
            };
            values.push((markers[at].0, value));
        }
        (!values.is_empty()).then_some(values)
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
        env: &Env<'p>,
        parts: &Loop<'_>,
        (from, to): (&str, &str),
        changes: &Changes<'_>,
        told: Option<Left<'_>>,
        group: &[usize],
        other: &mut Vec<usize>,
    ) -> Option<Vec<(usize, Sym)>> {
        // This reading of the loop (one body may be read for many calls).
        let reading = self.fresh;
        let calls_before = self.named_calls.len();
        // Outside any reading "for every position", or inside rounds of
        // such loops only (SPEC.md §7.46.9): then what is named here is a
        // function of those rounds, and what holds of it is stated for
        // every one of them.
        if !self.position.is_empty() || self.bound != self.rounds.len() {
            return None;
        }
        let mut outer = self.rounds.clone();
        // The lists before the round: names for their counts and items.
        struct Slot {
            k: usize,
            count: String,
            of: Option<usize>,
            name: String,
            marker: String,
            since: usize,
            element: Ty,
        }
        let mut lists = Vec::new();
        for &k in group {
            let cell = &changes.cells[k];
            let (count, of) = match self.get(env, cell) {
                Sym::Items(count, of) => (count, of),
                list @ Sym::List(_) => {
                    let of = self.by_position(&list);
                    (Self::count(&list), of)
                }
                _ => return None,
            };
            let Ty::List(element) = self.cell_type(env, cell)? else {
                return None;
            };
            self.fresh += 1;
            let name = format!("picked {}", self.fresh);
            let since = self.lists.len();
            self.lists.push(ListDef::Named(name.clone(), Vec::new()));
            lists.push(Slot {
                k,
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
        let mut named: Vec<(usize, Before)> = (lists.iter())
            .map(|l| (l.k, Sym::Items(l.marker.clone(), Some(l.since))))
            .map(|(k, sym)| (k, Before::Unknown(sym)))
            .collect();
        let mut after = env.copy();
        let guards = self.guards.len();
        let mark = self.mark();
        after.lets[parts.slot] = Some(Sym::Int(round.clone()));
        self.guards.push(range);
        self.rounds.push(round.clone());
        let left = self.left_before(env, parts, (from, &round), changes, told);
        named.extend(left.into_iter().filter(|(k, _)| !group.contains(k)));
        self.round_begins(&mut after, changes, &round, &named);
        let since = self.lists.len();
        let names: Vec<&str> = lists.iter().map(|l| l.name.as_str()).collect();
        let reached = self.round_ran(parts.body, &names);
        let returned = self.block(&mut after, parts.body, None);
        self.shared.ends.pop();
        self.guards.truncate(guards);
        let after: Vec<Sym> = (lists.iter())
            .map(|l| self.get(&after, &changes.cells[l.k]))
            .collect();
        if !self.round_kept(&mark) {
            return None;
        }
        // What is stated of a round may read the lists before it: that is
        // written with the names below.
        let mut facts = self.round_facts.split_off(mark.round_facts);
        facts.retain(|f| !f.said.contains(changes::MARK));
        let before: Vec<&str> = lists.iter().map(|l| l.name.as_str()).collect();
        let mut calls = self.named_calls.split_off(mark.named_calls);
        calls.retain(|call| !call.tie.contains(changes::MARK));
        self.round_stated(&mark, &before);
        self.named_calls.extend(calls);
        if let Some(ret) = returned {
            let ending = &mut Ending::new(parts.body, round.clone(), ret, since, reached);
            self.rounds_end(
                (from, to),
                ending,
                &[&before[..], &[changes::MARK]].concat(),
            );
        }
        // What each round did to each list: how many it appended, and what.
        let mut made = Vec::new();
        let (mut appended, mut same) = (Vec::new(), Vec::new());
        // One that no round appends to is what it was before the loop.
        let mut out: Vec<(usize, Sym)> = Vec::new();
        for (l, after) in lists.into_iter().zip(after) {
            let spot = l.name.replace("picked ", "|each of round ") + "|";
            let part = match after {
                Sym::Items(_, Some(list)) => self.appended(list, l.since, &spot),
                _ => None,
            };
            let Some(part) = part else {
                other.push(l.k);
                continue;
            };
            match part.item {
                Some(item) => {
                    made.push((part.size, item, spot, part.at));
                    appended.push(l);
                }
                None => {
                    facts.retain(|f| !f.said.contains(&l.name));
                    out.push((l.k, self.get(env, &changes.cells[l.k])));
                    same.push(l);
                }
            }
        }
        if !other.is_empty() {
            return None;
        }
        let lists = appended;
        if same.iter().any(|l| {
            made.iter().any(|(cond, item, ..)| {
                cond.contains(&l.name) || self.reads_marker(item, &l.name, l.since)
            })
        }) {
            return None;
        }
        // No item reads another place before the round.
        if made.iter().any(|(cond, item, ..)| {
            self.reads_before(item) || self.reads_before(&Sym::Bool(cond.clone()))
        }) {
            return None;
        }
        // Only of the outer rounds that the lists are made from: one made of the
        // same in every round is one list.
        let mut reads = vec![from.to_string(), to.to_string()];
        for (l, (size, item, _, at)) in lists.iter().zip(&made) {
            reads.extend([l.count.clone(), size.clone()]);
            reads.extend(at.iter().cloned().chain(texts(item)));
        }
        let inside = !outer.is_empty();
        // What a list outside holds before the round it is in is of that round,
        // which its name does not say.
        let own: Vec<&str> = lists.iter().map(|l| l.marker.as_str()).collect();
        let of_a_round = |text: &String| {
            let text = own
                .iter()
                .fold(text.clone(), |text, own| text.replace(own, ""));
            changes::of_a_round(&text) || text.contains("|kept list ")
        };
        if !reads.iter().any(of_a_round) {
            outer.retain(|round| reads.iter().any(|text| text.contains(round.as_str())));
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
        for (size, item, _, at) in &mut made {
            conds.push(rename(size, &mut names));
            for at in at {
                *at = rename(at, &mut names);
            }
            for text in texts(item) {
                rename(&text, &mut names);
            }
        }
        // An item may read how many a list has before the round, not which.
        for (_, item, ..) in &mut made {
            for (l, n) in lists.iter().zip(&names) {
                if self.reads_marker(item, &l.name, l.since) {
                    let at = format!("({} {round})", head(&n.before));
                    *item = self.renamed(item.clone(), &l.marker, &at, l.since);
                    if self.reads_marker(item, &l.name, l.since) {
                        return None;
                    }
                }
            }
        }
        for f in &mut facts {
            f.said = rename(&f.said, &mut names);
        }
        for call in self.named_calls.iter_mut().skip(calls_before) {
            call.tie = rename(&call.tie, &mut names);
            if let Some((body, name)) = &mut call.test {
                *body = rename(body, &mut names);
                *name = rename(name, &mut names);
            }
            for (_, term) in call.args.iter_mut().chain(&mut call.gives) {
                *term = rename(term, &mut names);
            }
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
        let mut pending: Vec<(usize, usize, usize)> = Vec::new();
        for (k, (l, (size, (_, item, spot, at)))) in
            lists.iter().zip(conds.iter().zip(made)).enumerate()
        {
            self.fresh += 1;
            let rank = quoted(&format!("rank {}", self.fresh));
            let place = quoted(&format!("place {}", self.fresh));
            // Where every round appends, a place says which round it is.
            let cond = at_most_one(size);
            let each = cond.as_deref() == Some("true");
            // A place of a round that may append several is one of a spot of it.
            let several = cond.is_none().then(|| Spot {
                name: spot,
                of: quoted(&format!("spot {}", self.fresh)),
            });
            if !each {
                self.funs.add(rank.clone(), outer.len() + 1, "Int");
                let places = outer.len() + 1 + usize::from(several.is_some());
                self.funs.add(place.clone(), places, "Int");
            }
            if let Some(spot) = &several {
                self.funs.add(spot.of.clone(), outer.len() + 1, "Int");
            }
            self.fresh += 1;
            let added_name = quoted(&format!("appended {}", self.fresh));
            // One item for each of a list is as many as that has, and for each of
            // some known rounds a number.
            let end = self.spelled(to, true);
            let all = match (literal(from), literal(&end)) {
                _ if !each => None,
                (Some(first), Some(last)) => Some(
                    last.saturating_sub(first)
                        .saturating_add(1)
                        .max(0)
                        .to_string(),
                ),
                (Some(first), None) => counted_from(first, &end, &self.sums.counts),
                _ => None,
            };
            let added = match outer.is_empty() {
                _ if let Some(all) = &all => all.clone(),
                true if inside => {
                    self.funs.add(added_name.clone(), 0, "Int");
                    added_name.clone()
                }
                true => self.constant(&format!("appended {}", self.fresh), "Int", None),
                false => {
                    self.funs.add(added_name.clone(), outer.len(), "Int");
                    applied(&added_name, "")
                }
            };
            // Inside other rounds, a fact for every one of them it reads: its
            // quantifier, if any, takes them too, and its pattern the
            // count of this list in them (a term wherever the list is
            // read), so that every variable is in it.
            let state = |unit: &mut Self, fact: String| {
                if !inside {
                    unit.state(fact);
                    return;
                }
                let flat = match (fact.strip_prefix("(forall ("), fact.find(" :pattern (")) {
                    _ if outer.is_empty() => fact,
                    (Some(rest), Some(at)) => {
                        let at = at - "(forall (".len();
                        let (body, pattern) = rest.split_at(at);
                        let pattern = &pattern[" :pattern (".len()..];
                        format!("(forall ({binders} {body} :pattern ({added} {pattern}")
                    }
                    _ => format!("(forall ({binders}) {fact})"),
                };
                let from = unit.obligations.len();
                unit.round_facts.push(Stated {
                    said: flat,
                    from,
                    learned: false,
                    settled: Vec::new(),
                });
            };
            let rank_h = match each {
                true => format!("+ {from}"),
                false => head(&rank),
            };
            let place_h = head(&place);
            // How many: at least 0 and at most the rounds; every round
            // when each appends.
            let rounds = format!("(ite (<= {from} {to}) (+ (- {to} {from}) 1) 0)");
            if all.is_none() {
                match &several {
                    Some(_) => state(self, format!("(<= 0 {added})")),
                    None => state(self, format!("(and (<= 0 {added}) (<= {added} {rounds}))")),
                }
                if each {
                    state(self, format!("(= {added} {rounds})"));
                }
            }
            // The rounds that append and the places 0 to that count less
            // one are one to one: `rank` gives the round of a place, `place` the
            // place of a round; with the spots of a round where it may append
            // several.
            if let Some(spot) = &several {
                self.spots(
                    &state,
                    (from, to, &added),
                    (&round, size, &item, &at),
                    (&rank_h, &place_h, &spot.name, &head(&spot.of)),
                );
            }
            if let Some(cond) = cond.as_ref().filter(|_| !each) {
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
            }
            // The round that appended the last item, named: so a list
            // known to have items has a round that appended one. For a
            // list of one reading, only once its rounds are read in order
            // ([`Unit::ordered`]): other proofs need not read it.
            if inside && !each {
                let last = format!("(=> (<= 1 {added}) (<= {from} ({rank_h} (- {added} 1))))");
                self.round_facts.push(Stated {
                    said: match outer.is_empty() {
                        true => last,
                        false => format!("(forall ({binders}) (! {last} :pattern ({added})))"),
                    },
                    from: self.obligations.len(),
                    learned: false,
                    settled: Vec::new(),
                });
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
                size: size.clone(),
                cond: cond.clone(),
                item: item.clone(),
                element: l.element.clone(),
                rank: rank_h.clone(),
                place: place_h.clone(),
                added: added.clone(),
                before: head(&n.before),
                prefix: n.prefix.clone(),
                ordered: false,
                with_prefix: false,
                since: l.since,
                spot: several.as_ref().map(|spot| spot.name.clone()),
                body: parts.body.as_ptr() as usize,
            };
            self.sums.made(sums::Made {
                rank: (!each).then(|| rank.clone()),
                spot: several.as_ref().map(|spot| spot.of.clone()),
                outer: outer.clone(),
                from: self.spelled(from, true),
                to: self.spelled(to, true),
                round: round.clone(),
                size: size.clone(),
                cond: cond.clone(),
                added: added.clone(),
                name: added_name.clone(),
                any_order: false,
            });
            self.family_loops.push(reading);
            let mut family = vec![
                rank.clone(),
                place.clone(),
                match outer.is_empty() {
                    true => added.clone(),
                    false => added_name.clone(),
                },
                n.before.clone(),
                n.prefix.clone(),
            ];
            family.extend(several.as_ref().map(|spot| spot.of.clone()));
            self.families.push(family);
            self.loose = true;
            let list = self.derived(
                total.clone(),
                ListDef::Picked {
                    of: l.of,
                    count: l.count.clone(),
                    round: round.clone(),
                    item,
                    rank: rank_h,
                    spot: several.map(|spot| Spot {
                        of: head(&spot.of),
                        name: spot.name,
                    }),
                    added: added.clone(),
                    since: l.since,
                },
            );
            let Sym::Items(_, Some(index)) = list else {
                unreachable!("a derived list")
            };
            // Only lists outside other rounds are compared: one inside is
            // a list for every outer round.
            if !inside {
                self.picked_lists.push(info.clone());
                let me = self.picked_lists.len() - 1;
                pending.push((k, me, index));
            } else if names[k].reads {
                // Which items a list has before a round of a loop in another is not
                // known yet, as what a function that is not known gives for it.
                if names[k].kept.is_some() || conds[k].contains(&format!("|{}[", l.name)) {
                    return None;
                }
                self.counts_before(&info, &binders);
                self.so_far(&info, &binders);
            }
            if inside {
                self.lists_in_rounds.push((info, binders.clone()));
            }
            out.push((l.k, list));
        }
        // The counts before each round, where a round reads them; and the
        // items before a round, where it reads them.
        for &(k, me, index) in &pending {
            let l = &lists[k];
            if !names[k].reads {
                continue;
            }
            self.ordered(me, names[k].kept.is_some());
            let list = self.picked_lists[me].clone();
            self.so_far(&list, "");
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
                self.state(format!(
                    "(forall (({x} Int)) (=> (and (<= 0 {x}) (<= {x} (- {total} 1))) {same}))"
                ));
            }
        }
        // Lists other loops over the same rounds appended to: the same
        // rounds append, the same lists (SPEC.md §7.46.9).
        if !inside {
            for &(_, me, _) in &pending {
                self.merge(me);
            }
        }
        Some(out)
    }

    /// States, for a list whose rounds `from` to `to` each append `size` items,
    /// the one at `spot` being `item`, that the places 0 to `added` less one are
    /// one to one with the rounds and their spots (SPEC.md §7.46.13): `rank` and
    /// `spot_of` give those of a place, `place` the place of both. [Lean:
    /// `Entia.Sums.part_ranks`.]
    fn spots(
        &mut self,
        state: &dyn Fn(&mut Self, String),
        (from, to, added): (&str, &str, &str),
        (round, size, item, at): (&str, &str, &Sym, &[String]),
        (rank, place, spot, spot_of): (&str, &str, &str, &str),
    ) {
        let j = self.each_name();
        let (p, k) = (format!("({rank} {j})"), format!("({spot_of} {j})"));
        let of_p = size.replace(round, &p);
        state(
            self,
            format!(
                "(forall (({j} Int)) (! (=> (and (<= 0 {j}) (<= {j} (- {added} 1))) (and (<= {from} \
                 {p}) (<= {p} {to}) (<= 0 {k}) (< {k} {of_p}) (= ({place} {p} {k}) {j}))) :pattern \
                 ({p})))"
            ),
        );
        let there = |p: &str, k: &str| {
            let (at, size) = (format!("({place} {p} {k})"), size.replace(round, p));
            format!(
                "(=> (and (<= {from} {p}) (<= {p} {to}) (<= 0 {k}) (< {k} {size})) (and (<= 0 {at}) \
                 (<= {at} (- {added} 1)) (= ({rank} {at}) {p}) (= ({spot_of} {at}) {k})))"
            )
        };
        // What the item is of tells the round and the spot; a spot at which one
        // item was appended is a number, and what is read of the round tells it.
        let read = texts(item);
        let handle = |w: &str, also: &str| {
            read.iter().chain([&size.to_string()]).find_map(|t| {
                sums::handle(t, w).filter(|h| h.contains(also) && !h.contains("(ite "))
            })
        };
        let (p, k) = (self.each_name(), self.each_name());
        let mut patterns = vec![format!("({place} {p} {k})")];
        if let Some(both) = handle(spot, round) {
            patterns.push(both.replace(round, &p).replace(spot, &k));
        }
        let patterns: Vec<String> = (patterns.iter())
            .map(|h| format!(":pattern ({h})"))
            .collect();
        state(
            self,
            format!(
                "(forall (({p} Int) ({k} Int)) (! {} {}))",
                there(&p, &k),
                patterns.join(" ")
            ),
        );
        let one = handle(round, round).filter(|h| !h.contains(spot));
        if let Some(one) = one {
            for at in at {
                let p = self.each_name();
                let said = there(&p, &at.replace(round, &p));
                let one = one.replace(round, &p);
                state(
                    self,
                    format!("(forall (({p} Int)) (! {said} :pattern ({one})))"),
                );
            }
        }
    }

    /// Whether `sym` reads the list before a round, named `name`, whose
    /// number is `marker`: by its name, or by a list made from it.
    fn reads_marker(&self, sym: &Sym, name: &str, marker: usize) -> bool {
        let all = |syms: &[Sym]| syms.iter().any(|s| self.reads_marker(s, name, marker));
        match sym {
            Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => t.contains(name),
            Sym::Record(_, fields) => all(fields),
            Sym::Option { some, value } => {
                some.contains(name) || self.reads_marker(value, name, marker)
            }
            Sym::List(items) => all(items),
            Sym::Items(count, list) => {
                count.contains(name) || list.is_some_and(|l| self.list_reads(l, name, marker, 0))
            }
            Sym::Choice { tag, cases } => tag.contains(name) || all(cases),
            Sym::Entity {
                fields, tags, held, ..
            } => all(fields) || all(held) || tags.iter().any(|t| t.contains(name)),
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
            ListDef::Map { of, .. } => go(*of),
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => cond.contains(name) || go(*then) || go(*otherwise),
            ListDef::Rounded(of) | ListDef::First(of) => go(*of),
            ListDef::Walked { item, .. } => self.reads_marker(item, name, marker),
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
            self.funs.add(f, 1, "Int");
        }
        if std::mem::replace(&mut self.picked_lists[k].ordered, true) {
            return;
        }
        let l = self.picked_lists[k].clone();
        self.counts_before(&l, "");
    }

    /// States how many items `list` has before each round, a list for each of the
    /// rounds `around` binds when it is made in others.
    fn counts_before(&mut self, l: &PickedList, around: &str) {
        let (before, from, to, count) = (&l.before, &l.from, &l.to, &l.count);
        let each = l.cond.as_deref() == Some("true");
        if around.is_empty() && !l.added.starts_with('(') && !each {
            let (rank, added) = (&l.rank, &l.added);
            self.state_around(
                around,
                format!("(=> (<= 1 {added}) (<= {from} ({rank} (- {added} 1))))"),
            );
        }
        let name = sums::outer_name(before).to_string();
        self.funs
            .add(name, 1 + around.matches("Int").count(), "Int");
        let q = self.each_name();
        let next = format!("({before} (+ {q} 1))");
        // What tells the round, and how many it appends.
        let (step, size) = match &l.cond {
            Some(cond) => {
                let step = cond.replace(&l.round, &q);
                (step.clone(), format!("(ite {step} 1 0)"))
            }
            None => (l.size.replace(&l.round, &q), l.size.replace(&l.round, &q)),
        };
        self.state_around(around, format!("(= ({before} {from}) {count})"));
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
        self.state_around(
            around,
            format!(
                "(forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} {to})) (= {next} (+ \
             ({before} {q}) {size}))) :pattern ({pattern})))"
            ),
        );
        if each {
            return;
        }
        let q = self.each_name();
        let k = match &l.cond {
            Some(_) => String::new(),
            None => self.each_name(),
        };
        self.state_around(around, match &l.cond {
            Some(cond) => {
                let step = cond.replace(&l.round, &q);
                let of_q = format!("({} {q})", l.place);
                format!(
                    "(forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} {to}) {step}) (= \
                     {of_q} (- ({before} {q}) {count}))) :pattern ({of_q})))"
                )
            }
            None => {
                let size = l.size.replace(&l.round, &q);
                let of_q = format!("({} {q} {k})", l.place);
                format!(
                    "(forall (({q} Int) ({k} Int)) (! (=> (and (<= {from} {q}) (<= {q} {to}) (<= 0 \
                     {k}) (< {k} {size})) (= {of_q} (+ (- ({before} {q}) {count}) {k}))) :pattern \
                     ({of_q})))"
                )
            }
        });
        self.state_around(
            around,
            format!(
                "(=> (<= {from} {to}) (= {} (- ({before} (+ {to} 1)) {count})))",
                l.added
            ),
        );
    }

    /// States `fact` for every one of the rounds `around` binds.
    fn state_around(&mut self, around: &str, fact: String) {
        if around.is_empty() {
            self.state(fact);
            return;
        }
        let said = match fact.strip_prefix("(forall (") {
            Some(rest) => format!("(forall ({around} {rest}"),
            None => format!("(forall ({around}) {fact})"),
        };
        self.round_facts.push(Stated {
            said,
            from: self.obligations.len(),
            learned: false,
            settled: Vec::new(),
        });
    }

    /// States of the count of `list` before a round, which something reads, that
    /// it is at least that before the first and at most that after the last.
    /// [Lean: `Entia.Sums.parts_up`.]
    fn so_far(&mut self, l: &PickedList, around: &str) {
        let (before, from, to, count, added) = (&l.before, &l.from, &l.to, &l.count, &l.added);
        let q = self.each_name();
        let said = match l.cond.as_deref() {
            Some("true") => format!("(= ({before} {q}) (+ {count} (- {q} {from})))"),
            _ => {
                format!("(and (<= {count} ({before} {q})) (<= ({before} {q}) (+ {count} {added})))")
            }
        };
        self.state_around(
            around,
            format!(
                "(forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} (+ {to} 1))) {said}) \
                 :pattern (({before} {q}))))"
            ),
        );
    }

    /// Proves, one by one, what the lists loops over the same rounds have
    /// in common (`merge`), each from what is said of those lists alone
    /// (and of the lists they read): where it is proved, it is a fact of
    /// every obligation. Each proof is a script of its own, recorded for
    /// Lean as every other (SPEC.md §7.46.9).
    /// `assumed`: what is known at an obligation.
    fn settle_merges<'a>(
        &mut self,
        assumed: &dyn Fn(usize) -> &'a [String],
        path: &str,
        span: Span,
    ) {
        // What holds of the parameters is kept whole, with what is said of
        // the lists it reads (a parameter's rule that reads a list a loop
        // builds, such as one each key once).
        self.compare_later();
        let mut given: Vec<String> = Vec::new();
        for a in assumed(usize::MAX) {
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
        let mut again = false;
        // Until no more is proved: one may need what another proves. What takes few
        // steps is proved first, so that less is tried without what it needs.
        let mut want = Lemma::Easy;
        loop {
            let mut left = Vec::new();
            let before = self.merged.len();
            for m in merges {
                // What another proves says nothing of whether the rounds of two lists
                // that are compared are the same.
                if m.compared && again {
                    left.push(m);
                    continue;
                }
                let proved = self.settle_merge(&m, want, assumed(m.from), &given, path, span);
                if !proved {
                    left.push(m);
                }
            }
            merges = left;
            let none = self.merged.len() == before;
            match want {
                _ if merges.is_empty() => break,
                Lemma::Easy if none => want = Lemma::Any,
                Lemma::Easy => {}
                Lemma::Any if none => break,
                Lemma::Any => again = true,
            }
        }
        self.merge_where(merges);
    }

    /// What lists that are compared have in common, each where its premise holds.
    fn merge_where(&mut self, merges: Vec<Merge>) {
        let compared = merges.into_iter().filter(|m| m.compared);
        (self.merged_where).extend(
            compared.map(|m| (format!("(=> {} {})", m.premise, m.conclusion), m.from, true)),
        );
    }

    /// The proof of `script` that is found in few steps where there is one: with
    /// what calls gave as plain values, with the facts about what the goal reads
    /// alone, and with the tests that rounds make as calls. Gives the steps it took
    /// and the script proved.
    fn proved_first(
        &self,
        index: usize,
        script: &str,
        given: &[&[String]],
    ) -> Option<(u32, String)> {
        let quick = |script: String| match solve_quickly(&script, &self.sums) {
            Answer::Proved(used, proved) => Some((used, proved.unwrap_or(script))),
            _ => None,
        };
        let eager = |script: &str| {
            solved_eagerly(script, BUDGET / 25).map(|used| (used, script.to_string()))
        };
        let first = || {
            let plain = self.plainly(script, given)?;
            if let Some(proof) = quick(plain) {
                return Some(proof);
            }
            let named = with_calls(script, &self.round_tests());
            let near = self.focused(named.as_deref().unwrap_or(script), 0);
            (near.as_deref().and_then(eager))
                .or_else(|| eager(named.as_deref().unwrap_or(script)))
                .or_else(|| {
                    let named = named?;
                    near.and_then(quick).or_else(|| quick(named))
                })
        };
        (first().or_else(|| self.proved_alike(index, script)))
            .or_else(|| self.proved_tied(index, script, given))
    }

    /// The proof of `script` in few steps with that each call is what its function
    /// gives on its arguments ([`Self::tied`]).
    fn proved_tied(
        &self,
        index: usize,
        script: &str,
        given: &[&[String]],
    ) -> Option<(u32, String)> {
        let tied = self.tied(index, script)?;
        let quick = |script: String, answer: Answer| match answer {
            Answer::Proved(used, proved) => Some((used, proved.unwrap_or(script))),
            _ => None,
        };
        (self.plainly(&tied, given))
            .and_then(|plain| {
                let answer = solve_quickly(&plain, &self.sums);
                quick(plain, answer)
            })
            .or_else(|| {
                let answer = solve_for(&tied, &self.sums, Want::Quick);
                quick(tied, answer)
            })
    }

    /// Whether a function is called more than once: only then is there something to
    /// compare ([`Compared`]).
    fn calls_again(&self) -> bool {
        let mut called: HashSet<usize> = HashSet::new();
        (self.read_calls.iter()).any(|call| !called.insert(call.function))
    }

    /// Whether `term` reads what a call gave of a function that was called before it.
    fn repeats(&self, term: &str) -> bool {
        let mut called: HashSet<usize> = HashSet::new();
        self.read_calls.iter().any(|call| {
            let mut gives = Vec::new();
            terms_of(&call.result, &mut gives);
            !called.insert(call.function)
                && (gives.iter()).any(|gives| gives.starts_with('(') && term.contains(gives))
        })
    }

    /// The proof of `script`, whose goal reads what calls gave, by that an earlier call
    /// of the same function was given the same: only that is asked first, which is a
    /// small question whatever the function does and however much else is known.
    fn proved_alike(&self, index: usize, script: &str) -> Option<(u32, String)> {
        let goal = script.trim_end().rfind("\n(assert (not ").map(|i| i + 1)?;
        let (facts, goal) = script.split_at(goal);
        let quick = |script: String| proved_plainly(&script, BUDGET / 10);
        // The facts, and `more` about calls, with what is asked.
        let asking = |more: &str, asked: &str| {
            let more = self.ended_before(index, more.to_string());
            let mut out = facts.to_string();
            self.sums.script(&(more.clone() + asked), script, &mut out);
            out + &more + asked
        };
        let read: Vec<&NamedCall> = (self.named_calls.iter())
            .filter(|call| call.rounds.is_empty() && call.from <= index && !call.args.is_empty())
            .collect();
        let mut alike = String::new();
        let mut steps = 0;
        // What the last ones gave is of what those before gave.
        for (at, call) in read.iter().enumerate().rev() {
            // A name or a number may be there for another reason.
            let asked =
                |(_, term): &(&str, String)| term.starts_with('(') && goal.contains(term.as_str());
            if !call.gives.iter().any(asked) {
                continue;
            }
            // What an earlier one was given where it is this one's, and what they gave.
            let mut others: Vec<(String, String)> = Vec::new();
            for earlier in &read[..at] {
                if earlier.function != call.function || earlier.gives == call.gives {
                    continue;
                }
                let args = same_parts(&earlier.args, &call.args);
                let gives = same_parts(&earlier.gives, &call.gives);
                others.extend(args.zip(gives));
            }
            let mut given: Vec<&String> = others.iter().map(|(same, _)| same).collect();
            given.sort();
            given.dedup();
            let is = |same: &str| asking("", &format!("(assert (not {same}))\n"));
            let mut proved = |script: Option<String>| {
                let proof = script.and_then(quick);
                steps = steps.max(proof.as_ref().map_or(0, |(used, _)| *used));
                proof.is_some()
            };
            // One that was not so without guesses is asked with the rest.
            let lemmas = &self.sums.lemmas;
            let (mut same, rest): (Vec<_>, Vec<_>) = given.into_iter().partition(|same| {
                let known = !lemmas.failed(same) && proved(Some(near::alone(&is(same))));
                if !known {
                    lemmas.fails(same);
                }
                known
            });
            // Of many that are not, one question tells so.
            let any = |rest: &[&String]| {
                let each: Vec<&str> = rest.iter().map(|same| same.as_str()).collect();
                near::nearest(&is(&format!("(or {})", each.join(" "))))
            };
            if rest.len() < 2 || proved(any(&rest)) {
                same.extend(
                    rest.into_iter()
                        .filter(|same| proved(near::nearest(&is(same)))),
                );
            }
            let known = alike.len();
            for (_, gives) in others.iter().filter(|(given, _)| same.contains(&given)) {
                let _ = writeln!(alike, "(assert {gives})");
            }
            if alike.len() == known {
                continue;
            }
            let asked = asking(&alike, goal);
            let proof = near::nearest(&asked).and_then(quick);
            if let Some((used, proof)) = proof.or_else(|| quick(asked)) {
                return Some((used.max(steps), proof));
            }
        }
        None
    }

    /// `script`, of obligation `index`, with that each call of a function that is
    /// met in more than one reading gave what the function gives on its arguments
    /// (SPEC.md §7.43.5). `None` where there is none.
    fn tied(&self, index: usize, script: &str) -> Option<String> {
        let mut named: HashMap<usize, usize> = HashMap::new();
        for call in &self.named_calls {
            *named.entry(call.function).or_default() += 1;
        }
        let ties: String = (self.named_calls.iter())
            .filter(|call| {
                let alone = self.met.get(&call.function) == Some(&true);
                call.from <= index && (alone || named[&call.function] > 1)
            })
            .map(|call| format!("(assert {})\n", call.tie))
            .collect();
        let ties = self.ended_before(index, ties);
        let goal = script.trim_end().rfind("\n(assert (not ").map(|i| i + 1)?;
        (!ties.is_empty()).then(|| {
            let mut out = script[..goal].to_string();
            self.sums.script(&ties, script, &mut out);
            out + &ties + &script[goal..]
        })
    }

    /// `script` without what loops say for every position of how the lists
    /// they read exactly are made: what calls gave is then a value like any
    /// other, of which the proof knows what is promised, assumed (`given`)
    /// and learned on the way. `None` when that leaves every fact.
    fn plainly(&self, script: &str, given: &[&[String]]) -> Option<String> {
        let body = script.trim_end();
        let start = body.rfind("\n(assert (not ").map(|i| i + 1)?;
        let (facts, goal) = (&body[..start], &body[start..]);
        let given: HashSet<&str> = given
            .iter()
            .flat_map(|g| g.iter())
            .map(|g| &g[..])
            .collect();
        let mut out = String::new();
        let mut dropped = false;
        for line in facts.lines() {
            let fact = (line.strip_prefix("(assert ")).and_then(|rest| rest.strip_suffix(')'));
            if let Some(fact) = fact
                && fact.contains("(forall ")
                && !given.contains(fact)
                && made_by_loops(fact)
            {
                dropped = true;
                continue;
            }
            out.push_str(line);
            out.push('\n');
        }
        out.push_str(goal);
        out.push('\n');
        dropped.then_some(out)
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
            (self
                .links
                .iter()
                .chain(self.merged.iter().map(|(l, _)| l))
                .chain(self.merged_where.iter().map(|(l, ..)| l)))
            .any(|l| {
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
            if let Answer::Proved(used, proved) = solve_proof(&focused, &self.sums)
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
            match solve_proof(script, &self.sums) {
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
            if let Answer::Proved(used, proved) = solve_proof(&focused, &self.sums)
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
        want: Lemma,
        assumed: &[String],
        given: &[String],
        path: &str,
        span: Span,
    ) -> bool {
        {
            let mut out = String::new();
            let mut header = self.script(
                m.from,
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
                    aside: false,
                    called_with: None,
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
                // The same call gives the same: what is so of its name is so of
                // what it gave.
                let named = format!("{out}(assert (not {part}))\n");
                if let Some(script) = with_calls(&named, &self.named_calls) {
                    let answer = want.solve(&script, &self.sums);
                    if let Answer::Proved(_, done) = answer {
                        proved.push(done.unwrap_or(script));
                        continue;
                    }
                }
                let script = format!("{out}(assert (not {part}))\n");
                match want.solve(&script, &self.sums) {
                    Answer::Proved(_, done) => proved.push(done.unwrap_or(script)),
                    _ => return false,
                }
            }
            let what = "that loops over the same rounds append in the same rounds";
            let settled = self.settled_facts(m.from);
            for script in proved {
                let proof = joins::Proof::new(&out, script, &settled);
                self.record(path, span, what, proof);
            }
            self.merged.push((m.conclusion.clone(), m.from));
            true
        }
    }

    /// Whether `list` is `of`, or that with items appended.
    fn appends_to(&self, list: usize, of: usize) -> bool {
        list == of
            || match &self.lists[list] {
                ListDef::Append { of: Some(o), .. } | ListDef::Picked { of: Some(o), .. } => {
                    self.appends_to(*o, of)
                }
                _ => false,
            }
    }

    /// What the round appended to the list `list`, which was the list `marker`
    /// before it, with `spot` for the spot of an item: one item after another,
    /// and what the rounds of a loop inside it appended. `None` when it did more
    /// than append: also where it made the list empty on one side of an `if`, which
    /// the items of the other side stand for ([`Self::choose_on`]).
    fn appended(&mut self, list: usize, marker: usize, spot: &str) -> Option<Appended> {
        if list == marker {
            return Some(Appended {
                size: "0".to_string(),
                item: None,
                at: Vec::new(),
            });
        }
        match self.lists[list].clone() {
            ListDef::Append {
                of: Some(of), item, ..
            } => {
                let mut part = self.appended(of, marker, spot)?;
                let size = part.size.clone();
                part.item = Some(match part.item {
                    None => item,
                    Some(before) => self.choose(&format!("(= {spot} {size})"), item, before),
                });
                part.size = simplified(&format!("(+ {size} 1)")).term();
                part.at.push(size);
                Some(part)
            }
            ListDef::Picked {
                of: Some(of),
                round,
                item,
                rank,
                spot: inner,
                added,
                since,
                ..
            } => {
                let mut part = self.appended(of, marker, spot)?;
                let from = |size: &str| match size {
                    "0" => spot.to_string(),
                    _ => format!("(- {spot} {size})"),
                };
                let j = from(&part.size);
                let mut item = self.renamed(item, &round, &round_at(&rank, &j), since);
                if let Some(inner) = &inner {
                    item = self.renamed(item, &inner.name, &round_at(&inner.of, &j), since);
                }
                (part.item, part.size) = match part.item {
                    None => (Some(item), added),
                    Some(before) => (
                        Some(self.choose(&format!("(< {spot} {})", part.size), before, item)),
                        format!("(+ {} {added})", part.size),
                    ),
                };
                Some(part)
            }
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } if then != otherwise => {
                let a = self.appended(then, marker, spot)?;
                let b = self.appended(otherwise, marker, spot)?;
                // Where one side only appends to what the other is, the items of that
                // one are the first of both: they are said once, not on each side.
                let longer =
                    |long: usize, short: usize, more: &Appended, less: &Appended| match self
                        .appends_to(long, short)
                    {
                        true => sums::more_than(&more.size, &less.size),
                        false => None,
                    };
                let (size, item) = if a.size == b.size && a.item.is_none() {
                    (a.size.clone(), None)
                } else if let Some(by) = longer(then, otherwise, &a, &b) {
                    (plus(&b.size, &format!("(ite {cond} {by} 0)")), a.item)
                } else if let Some(by) = longer(otherwise, then, &b, &a) {
                    (plus(&a.size, &format!("(ite {cond} 0 {by})")), b.item)
                } else {
                    let size = match a.size == b.size {
                        true => a.size.clone(),
                        false => format!("(ite {cond} {} {})", a.size, b.size),
                    };
                    let item = match (a.item, b.item) {
                        (Some(x), Some(y)) => Some(self.choose(&cond, x, y)),
                        (x, None) => x,
                        (None, y) => y,
                    };
                    (size, item)
                };
                let mut at = a.at;
                at.extend(b.at);
                at.sort();
                at.dedup();
                Some(Appended { size, item, at })
            }
            _ => None,
        }
    }

    /// The position, from 0, of the first entity of `list` whose field
    /// `field` is `key`; -1 when there is none (SPEC.md §7.45.9).
    fn find(&mut self, list: Sym, element: &Ty, field: Option<usize>, key: &Sym) -> Sym {
        let key_of = |unit: &mut Self, item: Sym| match (field, item) {
            (None, item) => unit.equal(element, &item, key, false),
            (Some(field), Sym::Entity { entity, fields, .. }) => {
                let ty = unit.owner(entity).fields[field].ty.clone();
                unit.equal(&ty, &fields[field], key, false)
            }
            (Some(_), other) => unreachable!("an entity, not {other:?}"),
        };
        match list {
            Sym::List(items) => {
                let mut found = "(- 1)".to_string();
                for (k, item) in items.iter().cloned().enumerate().rev() {
                    let same = key_of(self, item);
                    found = format!("(ite {same} {k} {found})");
                }
                // A number where literals decide it, so that what is done
                // at that position is done to that item.
                Sym::Int(simplified(&found).term())
            }
            Sym::Items(count, Some(list)) => {
                // One of a few lists whose items are known one by one: what
                // is found in the one it is.
                if let Some(one) = self.one_of(list, &count, &mut { MOST_LISTS }) {
                    return self.find_in(one, element, field, key);
                }
                // The same search gives the same position.
                let memo = format!("{list} {count} {field:?} {key:?}");
                if let Some((_, found, same)) = self.found.iter().find(|(m, ..)| *m == memo) {
                    let (found, same) = (found.clone(), same.clone());
                    self.only(list, &found, &count, &same);
                    return Sym::Int(found);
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
                    self.funs.add(quoted(&name), around.len(), "Int");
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
                let last = format!("(- {count} 1)");
                let (range, is) = turned::over(&each, "0", &last, &same_each);
                let none = format!("(=> {range} (not {is}))");
                let first = format!(
                    "(or (and (= {found} (- 1)) (forall (({each} Int)) {none})) (and (<= 0 {found}) (< {found} \
                     {count}) {same_found} (forall (({each} Int)) (=> (and (<= 0 {each}) (< \
                     {each} {found})) (not {same_each})))))"
                );
                match inside {
                    true => self.definitions.push(sums::for_every(first)),
                    false => self.state(first),
                }
                let same = (each, same_each);
                self.only(list, &found, &count, &same);
                self.found.push((memo, found.clone(), same));
                Sym::Int(found)
            }
            _ => {
                self.approximate = true;
                Sym::Int(self.unknown("Int"))
            }
        }
    }

    /// The lists `list`, of `count` items, is one of, when the items of each
    /// are known one by one; `None` for any other list, and past `left` of
    /// them. The count says that no list was left out: where one side has no
    /// items the other stands for both, and only the count tells them apart.
    fn one_of(&mut self, list: usize, count: &str, left: &mut usize) -> Option<OneOf> {
        let one = self.known_lists(list, left)?;
        (self.count_of(&one) == count).then_some(one)
    }

    fn known_lists(&self, list: usize, left: &mut usize) -> Option<OneOf> {
        match &self.lists[list] {
            ListDef::Known(items) => {
                *left = left.checked_sub(1)?;
                Some(OneOf::List(items.clone()))
            }
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => Some(OneOf::Choice(
                cond.clone(),
                Box::new(self.known_lists(*then, left)?),
                Box::new(self.known_lists(*otherwise, left)?),
            )),
            _ => None,
        }
    }

    fn count_of(&mut self, one: &OneOf) -> String {
        match one {
            OneOf::List(items) => items.len().to_string(),
            OneOf::Choice(cond, then, otherwise) => {
                let (then, otherwise) = (self.count_of(then), self.count_of(otherwise));
                self.ite_count(cond, &then, &otherwise)
            }
        }
    }

    /// [`Self::find`] in each of them.
    fn find_in(&mut self, one: OneOf, element: &Ty, field: Option<usize>, key: &Sym) -> Sym {
        match one {
            OneOf::List(items) => self.find(Sym::List(items), element, field, key),
            OneOf::Choice(cond, then, otherwise) => {
                let then = self.find_in(*then, element, field, key);
                let otherwise = self.find_in(*otherwise, element, field, key);
                self.choose(&cond, then, otherwise)
            }
        }
    }

    /// `list` is read here as an aggregate's or an entity's own.
    fn owns(&mut self, list: usize, path: Option<&[String]>) {
        if self.bound > 0 || !self.position.is_empty() {
            return;
        }
        let mut reached = vec!["true".to_string()];
        reached.extend(path.unwrap_or_default().iter().cloned());
        reached.extend(self.calling.iter().flat_map(|c| c.facts.iter().cloned()));
        reached.extend(self.guards.iter().cloned());
        let own = (list, format!("(and {})", reached.join(" ")));
        if !self.own.contains(&own) {
            self.own.push(own);
        }
    }

    /// In a list that is an aggregate's or an entity's own, no item but the
    /// one at `found` has its identity (`same` says of a position that its
    /// item has). That was proved where the list came to be, so it is known
    /// only from here on, and where the list was read as one.
    fn only(&mut self, list: usize, found: &str, count: &str, (each, same): &(String, String)) {
        if self.bound > 0 || !self.position.is_empty() {
            return;
        }
        let reached: Vec<String> = (self.own.iter())
            .filter(|(l, _)| *l == list)
            .map(|(_, reached)| reached.clone())
            .collect();
        for reached in reached {
            self.learn(format!(
                "(=> {reached} (forall (({each} Int)) (=> (and (<= 0 {each}) (< {each} {count}) \
                 (not (= {each} {found}))) (not {same}))))"
            ));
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
    /// either side is the same, and what both have in common once.
    fn ite(&mut self, cond: &str, a: &str, b: &str, sort: &'static str) -> String {
        self.ite_as(cond, a, b, sort, shared::either)
    }

    /// `ite` of the counts of two lists. Each side is written out: the last
    /// place of either list is an end of a sum of its own (`sums::shifted`).
    fn ite_count(&mut self, cond: &str, a: &str, b: &str) -> String {
        self.ite_as(cond, a, b, "Int", |cond, a, b, _| match a == b {
            true => a.to_string(),
            false => format!("(ite {cond} {a} {b})"),
        })
    }

    fn ite_as(
        &mut self,
        cond: &str,
        a: &str,
        b: &str,
        sort: &'static str,
        written: fn(&str, &str, &str, &str) -> String,
    ) -> String {
        // What has grown past every reading is some value, about which
        // nothing is known: what is proved of any value holds of it.
        let longest = match self.sums.quick {
            true => QUICK_TERM,
            false => MAX_TERM,
        };
        if a != b && cond.len() + a.len() + b.len() > longest {
            return self.unknown(sort);
        }
        let (a, b) = (&*where_known(a, cond, true), &*where_known(b, cond, false));
        let written = written(cond, a, b, sort);
        self.reading(written.len() / LONG_TERM);
        self.named_term(written, sort)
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
            (Sym::Items(a, Some(then)), Sym::Items(b, Some(otherwise)))
                if a == b && then == otherwise =>
            {
                Sym::Items(a, Some(then))
            }
            (Sym::Items(a, Some(then)), Sym::Items(b, Some(otherwise))) => {
                let count = self.ite_count(cond, &a, &b);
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
                let count = self.ite_count(cond, &Self::count(&a), &Self::count(&b));
                if Self::is_empty(&a) && Self::is_empty(&b) {
                    return a;
                }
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
                    (Some(only), None) if Self::is_empty(&b) => self.derived(
                        count,
                        ListDef::Choose {
                            cond: cond.to_string(),
                            then: only,
                            otherwise: only,
                        },
                    ),
                    (None, Some(only)) if Self::is_empty(&a) => self.derived(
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
            (
                Sym::Entity {
                    entity,
                    fields: a,
                    tags: x,
                    held: h,
                },
                Sym::Entity {
                    fields: b,
                    tags: y,
                    held: i,
                    ..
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
                held: h
                    .into_iter()
                    .zip(i)
                    .map(|(a, b)| self.choose_on(cond, a, b))
                    .collect(),
            },
            // What nothing reads is any function.
            (none, one @ Sym::Choice { .. }) | (one @ Sym::Choice { .. }, none)
                if none == no_function() =>
            {
                one
            }
            (a, b)
                if matches!((&a, &b), (Sym::Choice { cases: x, .. }, Sym::Choice { cases: y, .. })
                    if x.len() != y.len()) =>
            {
                let (a, b) = (self.one_term(&a), self.one_term(&b));
                let tag = self.ite(cond, &a, &b, "Int");
                Sym::Choice {
                    tag,
                    cases: Vec::new(),
                }
            }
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
        let known = self.known.len();
        let returned = self.statements(env, block, path);
        self.left = self.known.split_off(known);
        returned
    }

    fn statements(
        &mut self,
        env: &mut Env<'p>,
        block: &[FnStmt],
        path: Option<&[String]>,
    ) -> Option<Ret> {
        let mut facts: Option<Vec<String>> = path.map(<[String]>::to_vec);
        let guards = self.guards.len();
        let known = self.known.len();
        let waiting = self.joins.as_ref().map(|joins| joins.waiting.clone());
        // The statements passed that return on some paths.
        let mut earlier: Vec<Ret> = Vec::new();
        let mut last = None;
        // What a rule of a body's own `requires` needs is proved without the
        // others, whichever is first (SPEC.md §7.19.9): with what holds before the
        // body, and what that rule asked itself.
        let own_rules = match self.calling {
            None => block
                .iter()
                .rposition(|s| contradict::own_rule(s).is_some()),
            Some(_) => None,
        };
        let around = own_rules.is_some().then(|| facts.clone()).flatten();
        let mut alone = around.clone();
        for (at, statement) in block.iter().enumerate() {
            let passed = self.passed.len();
            let before = ((self.settles_here(env)
                || self.joins.is_none() && !self.reads_through())
                && matches!(statement, FnStmt::If { .. } | FnStmt::Match { .. }))
            .then(|| self.unsettled(env));
            let partial = match statement {
                // That the invariants hold is asked of what an `if` changed.
                FnStmt::Check {
                    need:
                        Need {
                            what: Needed::Kept { .. } | Needed::Begins { .. },
                            ..
                        },
                    ..
                } if self.foresees => None,
                FnStmt::Check {
                    need:
                        Need {
                            what: begins @ Needed::Begins { .. },
                            site,
                            ..
                        },
                    ..
                } => {
                    self.begins(env, begins, *site, facts.as_deref());
                    None
                }
                // What a body needs is proved, and holds from there on
                // (SPEC.md §7.15.1).
                // Where a body is read for what it gives only, that was
                // proved before the call.
                // For what always fails it holds: it is proved elsewhere.
                FnStmt::Check { cond, need } if self.failing.is_some() => {
                    if need.of.is_none() {
                        let term = self.quietly(|unit| unit.boolean(env, cond, None));
                        let reached = format!("(and true {})", self.guards.join(" "));
                        self.learn(format!("(=> {reached} {term})"));
                    }
                    None
                }
                FnStmt::Check { .. } if self.reads_result(path) => None,
                // Nothing is asked where the constructor's own body
                // settles it.
                FnStmt::Check { need, .. } if self.settled_there(need) => None,
                // Proved in the action that makes the call, not where that
                // one is called.
                FnStmt::Check { need, .. }
                    if (self.calling.is_some() || self.unkept)
                        && matches!(need.what, Needed::Kept { .. }) =>
                {
                    None
                }
                FnStmt::Check { cond, need } => {
                    let of_a_rule = own_rules.is_some_and(|last| at <= last);
                    let given = match of_a_rule {
                        true => alone.as_deref(),
                        false => facts.as_deref(),
                    };
                    // What an invariant itself needs is proved where it is
                    // declared.
                    let asks = match need.what {
                        Needed::Kept { .. } => None,
                        _ => given,
                    };
                    let term = match of_a_rule {
                        true => self.in_rule(|unit| unit.rule(env, cond, asks)),
                        false => self.rule(env, cond, asks),
                    };
                    let function = env.function.expect("a check is in a body");
                    match self.foresees && !(self.calling.is_some() && self.is_settled(need)) {
                        true => self.asks(need.site, &term, given),
                        false => self.needs(function, need, &term, given),
                    }
                    self.passed.push(known_where(&self.guards, &term));
                    if of_a_rule {
                        alone = match contradict::own_rule(statement) {
                            Some(_) => around.clone(),
                            None => with(&alone, &[&term]),
                        };
                    }
                    facts = with(&facts, &[&term]);
                    if let Some(facts) = &facts {
                        self.given.needs(facts);
                    }
                    if let Needed::Kept { whole, .. } = &need.what {
                        let whole = self.eval(env, whole, None);
                        if !self.known.contains(&whole) {
                            self.known.push(whole);
                        }
                    }
                    None
                }
                // The list itself gets the item, and not a copy of it.
                FnStmt::Let {
                    slot,
                    value: Expr::ListAppend { of, item, .. },
                } if **of == Expr::Let(*slot) && matches!(env.lets[*slot], Some(Sym::List(_))) => {
                    let item = self.eval(env, item, facts.as_deref());
                    let item = self.joined(item);
                    let Some(Sym::List(items)) = &mut env.lets[*slot] else {
                        unreachable!("a list");
                    };
                    let copied = (Rc::strong_count(items) > 1).then_some(items.len());
                    self.unrolled_items += copied.unwrap_or(0) / COPIED;
                    Rc::make_mut(items).push(item);
                    None
                }
                FnStmt::Let { slot, value } => {
                    let value = self.eval(env, value, facts.as_deref());
                    env.lets[*slot] = Some(self.joined(value));
                    None
                }
                FnStmt::Return(value) => {
                    let value = self.eval(env, value, facts.as_deref());
                    last = Some(self.ending(env, value, "0"));
                    break;
                }
                FnStmt::Fail { value, .. } => {
                    self.eval(env, value, facts.as_deref());
                    last = Some(self.nothing(env));
                    break;
                }
                // The call ended in one of its cases (SPEC.md §7.60.7);
                // what it gives is known where it ended well.
                FnStmt::Try {
                    body,
                    tag,
                    failures,
                } => {
                    let name = self.shared("case", site_of(statement));
                    let Sym::Int(case) = self.any(&Ty::Int, &name, false) else {
                        unreachable!("an `Int`");
                    };
                    self.state(format!(
                        "(and (<= 0 {case}) (<= {case} {}))",
                        failures.len()
                    ));
                    self.trying = Some(format!("(= {case} 0)"));
                    self.block(env, body, facts.as_deref());
                    self.trying = None;
                    for (k, caught) in failures.iter().enumerate() {
                        self.guards.push(format!("(= {case} {})", k + 1));
                        let name = self.shared("answer", site_of(caught));
                        let value =
                            self.answer_named(&self.program.failure_type(&caught.failure), name);
                        self.guards.pop();
                        env.lets[caught.slot] = Some(value);
                    }
                    env.lets[*tag] = Some(Sym::Int(case));
                    None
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
                    env.lets[*slot] = Some(self.answer_of(&Ty::String, statement));
                    None
                }
                FnStmt::Stop => {
                    last = Some(Sym::Bool("true".to_string()));
                    break;
                }
                FnStmt::Make { slot, value, .. } => {
                    let value = self.eval(env, value, facts.as_deref());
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
                    near,
                    ..
                } => {
                    let args: Vec<Sym> = args
                        .iter()
                        .map(|a| self.eval(env, a, facts.as_deref()))
                        .collect();
                    self.changes_one(env, near, (*slot, *site), facts.as_deref());
                    let receiver = env.lets[*slot].clone().expect("the aggregate acted on");
                    let mut given = vec![receiver];
                    given.extend(args);
                    let call = facts.as_deref().map(|facts| (*site, facts));
                    let body = self.body_of(aggregate, action);
                    let name = format!("{aggregate}.{action}");
                    let place = changes::site_of(statement);
                    let called = What::Body(name.clone());
                    let given = self.within(env, Some(*site), place, called, |unit| {
                        if !unit.reads_through() {
                            let result = body.refined.result.as_ref().unwrap_or(&body.result);
                            return unit.opaque(result, "result");
                        }
                        let given = unit.called(body, name, given, call);
                        given.expect("a body gives a value")
                    });
                    env.lets[*slot] = Some(given);
                    None
                }
                FnStmt::Identify {
                    slot,
                    source,
                    aggregate,
                    identity,
                    ..
                } => {
                    let identity = self.eval(env, identity, facts.as_deref());
                    let of = env.lets[*source].clone();
                    env.lets[*slot] =
                        Some(self.identified(aggregate, of, Some(identity), statement));
                    None
                }
                FnStmt::Store {
                    op,
                    slot,
                    aggregate,
                    id,
                    store,
                    at,
                    near,
                } => {
                    let id = (id.as_ref()).map(|id| self.eval(env, id, facts.as_deref()));
                    if let StoreOp::Save | StoreOp::Delete = op {
                        self.changes_one(env, near, (*slot, *at), facts.as_deref());
                    }
                    let given = match op {
                        StoreOp::Save | StoreOp::Delete => None,
                        StoreOp::Insert if near.stored.is_empty() && self.inside.is_empty() => None,
                        StoreOp::Insert => {
                            let value = env.lets[*slot].clone().expect("what is given");
                            Some(self.outcome(statement, |unit| {
                                unit.is_new_in(env, near, (*slot, store), &value);
                                value
                            }))
                        }
                        StoreOp::Get => Some(self.outcome(statement, |unit| {
                            let ty = Ty::Aggregate(aggregate.clone());
                            let identity = id.clone();
                            let got =
                                |unit: &mut Self| unit.identified(aggregate, None, id, statement);
                            unit.is_as_held(env, near, &ty, got, identity.as_ref())
                        })),
                        StoreOp::Assign => Some(self.outcome(statement, |unit| {
                            let given = unit.identified(aggregate, id, None, statement);
                            unit.is_new_in(env, near, (*slot, store), &given);
                            given
                        })),
                        StoreOp::Exists => Some(
                            self.outcome(statement, |unit| unit.answer_of(&Ty::Bool, statement)),
                        ),
                        StoreOp::All => {
                            let all = Ty::List(Box::new(Ty::Aggregate(aggregate.clone())));
                            Some(self.outcome(statement, |unit| {
                                let got = |unit: &mut Self| {
                                    let got = unit.answer_of(&all, statement);
                                    unit.has_each_once((&all, &got));
                                    got
                                };
                                unit.is_as_held(env, near, &all, got, None)
                            }))
                        }
                    };
                    if let Some(given) = given {
                        env.lets[*slot] = Some(given);
                    }
                    None
                }
                FnStmt::Repeat { body } => {
                    let before = self.failing.is_some().then(|| env.copy());
                    let ret = self.rounds(env, body, facts.as_deref());
                    if let Some(before) = before {
                        self.first_round(&before, None, body);
                    }
                    ret
                }
                // A call of a command (SPEC.md §7.52.5): what it gives is
                // some valid value of its type that keeps its `ensures`.
                FnStmt::Command {
                    slot,
                    command,
                    args: given,
                    at,
                    near,
                } => {
                    let args: Vec<Sym> = given
                        .iter()
                        .map(|a| self.eval(env, a, facts.as_deref()))
                        .collect();
                    self.called_command = true;
                    self.calls_command = true;
                    let program = self.program;
                    let callee = program
                        .commands
                        .iter()
                        .find(|c| c.name == *command)
                        .expect("the checker found the command");
                    let call = (callee, given.as_slice(), args.as_slice());
                    self.changes_inside(env, near, call, *at, facts.as_deref());
                    let ty = callee.refined.result.as_ref().unwrap_or(&callee.result);
                    let value = self.outcome(statement, |unit| {
                        if unit.rounds.len() == unit.bound && unit.bound > 0 {
                            return unit.round_answer(callee, ty, args, statement);
                        }
                        let value = match unit.reads_command(env) {
                            true => {
                                let what = What::Body(command.clone());
                                let place = changes::site_of(statement);
                                let args = args.clone();
                                unit.within(env, Some(*at), place, what, |unit| {
                                    unit.command(callee, args)
                                })
                            }
                            false => unit.answer(ty),
                        };
                        unit.promised(callee, args, &value);
                        unit.is_as_held(env, near, ty, |_| value, None)
                    });
                    if let Some(slot) = slot {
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
                    let cond = self.tested(cond, statement);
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
                FnStmt::Match { of, arms } => {
                    let Sym::Choice { tag, .. } = self.eval(env, of, facts.as_deref()) else {
                        unreachable!("`when` on a choice");
                    };
                    self.branch(
                        env,
                        Branch::Arms(Arms { tag, arms, from: 0 }),
                        facts.as_deref(),
                    )
                }
                FnStmt::For {
                    slot,
                    from,
                    to,
                    invariants,
                    body,
                    ..
                } => {
                    let function = env.function.expect("a loop is in a function");
                    let keeps = self.program.kept_in(function, *slot);
                    let parts = Loop {
                        slot: *slot,
                        from,
                        to,
                        invariants,
                        keeps,
                        body,
                    };
                    self.repeat(env, &parts, facts.as_deref())
                }
            };
            if let Some(ret) = partial {
                if ret.cond == "true" || self.required(env, &ret.cond, path) {
                    last = Some(ret.value);
                    break;
                }
                let not = format!("(not {})", ret.cond);
                self.guards.push(self.not_ended(&ret.cond));
                facts = with(&facts, &[&not]);
                self.gives(&ret.value);
                earlier.push(ret);
            }
            // What the blocks in it needed held where they ran, and it holds
            // after it too.
            if !matches!(statement, FnStmt::Check { .. }) && self.passed.len() > passed {
                let held: Vec<&str> = self.passed[passed..].iter().map(String::as_str).collect();
                facts = with(&facts, &held);
            }
            self.made(env, block, statement);
            if let Some(before) = before {
                match self.joins.is_some() {
                    true => self.settle_if(env, &before, statement),
                    false => self.some_lists(env, &before),
                }
            }
        }
        self.guards.truncate(guards);
        // The other branch starts from what this one did.
        if let (Some(joins), Some(waiting)) = (&mut self.joins, waiting) {
            joins.waiting = waiting;
        }
        if !earlier.is_empty() {
            self.known.truncate(known);
        }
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
        match self.decided(cond) {
            Some(true) => return self.branch(env, then, path),
            Some(false) => return self.branch(env, otherwise, path),
            None => {}
        }
        let cond = cond.to_string();
        let not = format!("(not {cond})");
        let before = env.lets.clone();
        let called = self.called_command;
        self.guards.push(cond.clone());
        let a = self.branch(env, then, with(&facts, &[&cond]).as_deref());
        self.guards.pop();
        let left = std::mem::take(&mut self.left);
        let after_then = std::mem::replace(&mut env.lets, before);
        let called = std::mem::replace(&mut self.called_command, called);
        self.guards.push(not.clone());
        let b = self.branch(env, otherwise, with(&facts, &[&not]).as_deref());
        self.guards.pop();
        let knows = |unit: &Self, left: &[Sym], whole: &Sym| {
            left.contains(whole) || unit.known.contains(whole)
        };
        // What follows is reached from the branches that do not return.
        let goes_on = |ret: &Option<Ret>| ret.as_ref().is_none_or(|r| r.cond != "true");
        self.called_command = goes_on(&a) && called || goes_on(&b) && self.called_command;
        // A slot is what the block that ran left in it.
        let after_else = std::mem::take(&mut env.lets);
        env.lets = after_then
            .into_iter()
            .zip(after_else)
            .map(|slots| match slots {
                (Some(a), Some(b)) if a == b => Some(a),
                (Some(a), Some(b)) => {
                    let known = matches!(a, Sym::Entity { .. })
                        && knows(self, &left, &a)
                        && knows(self, &self.left, &b);
                    let joined = self.choose(&cond, a, b);
                    let joined = self.joined(joined);
                    if known {
                        self.known.push(joined.clone());
                    }
                    Some(joined)
                }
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
                // The arms after the first are together one side of a
                // choice: like a block, they leave what they know.
                let known = (from > 0).then_some(self.known.len());
                let ret = self.fork(
                    env,
                    &cond,
                    Branch::Block(&arms[from]),
                    Branch::Arms(Arms {
                        tag: tag.clone(),
                        arms,
                        from: from + 1,
                    }),
                    path,
                );
                if let Some(known) = known {
                    self.left = self.known.split_off(known);
                }
                ret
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
            body,
            ..
        } = *parts;
        let int = |sym: Sym| match sym {
            Sym::Int(term) => term,
            other => unreachable!("a loop from or to {other:?}"),
        };
        let from = int(self.eval(env, from, path));
        let to = int(self.eval(env, to, path));
        // Numbers known from where it is called: read round by round
        // (SPEC.md §7.42.6). For what always fails, each round is read, and
        // any one of them (§7.62.3).
        let any_round = self.is_any_round();
        // An example is run: each round, with what it needs (SPEC.md §7.46.15).
        if self.inputs.are_given()
            && path.is_some()
            && let Some(ret) = self.unroll(env, parts, &from, &to, path)
        {
            return ret;
        }
        if self.inputs.are_given() {
            self.not_run += 1;
        }
        if path.is_none() && !any_round {
            let known = literal(&from).is_some() && literal(&to).is_some();
            if known && self.reads_through() && self.reads_any_round(env) {
                self.any_round(env, parts);
                let place = changes::site_of(body);
                let around = env.copy();
                if let Some(ret) = self.within(&around, None, place, What::Loop, |unit| {
                    unit.unroll(env, parts, &from, &to, None)
                }) {
                    return ret;
                }
            } else {
                // Read round by round, everything is known; what the
                // invariants say after each call would be said once for
                // every round.
                let proves = self.failing.is_none();
                let unkept = self.unkept;
                self.unkept |= proves;
                let read = self.unroll(env, parts, &from, &to, None);
                self.unkept = unkept;
                if let Some(ret) = read {
                    let keeps = self.rounds_kept(parts.keeps);
                    self.kept_after(env, slot, (&from, &to), keeps, ret.as_ref());
                    return ret;
                }
            }
        }
        let before = (self.failing.is_some() && !any_round).then(|| env.copy());
        let ret = self.any_rounds(env, parts, &from, &to, path);
        if let Some(before) = before {
            self.first_round(&before, Some((slot, &from, &to)), body);
        }
        ret
    }

    /// Whether a run on an example is too long: it is read no further, and says nothing.
    fn too_long(&self) -> bool {
        self.not_run > NOT_RUN
    }

    /// Reads a loop from `from` to `to` for rounds of any number.
    fn any_rounds(
        &mut self,
        env: &mut Env<'p>,
        parts: &Loop<'_>,
        from: &str,
        to: &str,
        path: Option<&[String]>,
    ) -> Option<Ret> {
        let Loop {
            slot,
            invariants,
            keeps,
            body,
            ..
        } = *parts;
        let keeps = self.rounds_kept(keeps);
        let function = env.function.expect("a loop is in a function");
        let changes = self.changes(env, parts);
        let range = (from, to);
        let calls_ended = self.ended.len();
        let merges = self.merges.len();
        let (extra, round_facts) = (self.extra.len(), self.round_facts.len());
        // What a loop gives (SPEC.md §7.43.5) and what it does to each
        // place it changes (§7.46) is read exactly; its body is still read
        // as below for what it must prove. A loop with invariants keeps
        // what they say of it, where they are proved; read in a call, it is
        // read exactly.
        let lists = invariants.is_empty() || path.is_none();
        let before_it = self.passed.len();
        let (known, ended) = self.exactly(env, parts, range, &changes, lists);
        // That every round passed its checks is known after the loop, not
        // in it, where they are proved.
        let passes = self.passed.split_off(before_it);
        let all = ended.is_some() && known.iter().all(Option::is_some);
        // What the rounds of a body that is called need is proved of a round.
        let needs = self.calling.is_some() && self.bound == 0 && changes::checks(body)
            || !self.inside.is_empty()
            || self.reads_any_round(env);
        if all && path.is_none() && !needs {
            for (cell, value) in changes.cells.iter().zip(known) {
                self.put(env, cell, value.expect("known"));
            }
            self.again(env, &changes);
            let ended = ended.flatten();
            // What it says itself is proved where its body is; a proof need not
            // find it again in what the rounds did.
            if !invariants.is_empty() && self.failing.is_none() {
                env.lets[slot] = Some(Sym::Int(to.to_string()));
                let ran = format!("(<= {from} {to})");
                let mut reached = and(&format!("(and true {})", self.guards.join(" ")), &ran);
                if let Some(ret) = &ended {
                    reached = and(&reached, &self.not_ended(&ret.cond));
                }
                for invariant in invariants {
                    let term = self.quietly(|unit| unit.boolean(env, &invariant.expr, None));
                    self.learn(format!("(=> {reached} {term})"));
                }
            }
            env.lets[slot] = None;
            self.passed.extend(passes);
            self.kept_after(env, slot, range, keeps, ended.as_ref());
            return ended;
        }
        let read = self.ended.len();
        let (stated, round_stated) = (self.extra.len(), self.round_facts.len());
        // What the reading below takes as unknown is known exactly after
        // the loop when it adds: obligations after it are not approximate
        // for that (those in the round keep their own mark).
        let approximate = self.approximate;
        // Before the first round every invariant holds, with the loop's
        // name one below the first number.
        env.lets[slot] = Some(Sym::Int(format!("(- {from} 1)")));
        if let Some(facts) = path {
            for invariant in invariants {
                let term = self.in_rule(|unit| unit.boolean(env, &invariant.expr, Some(facts)));
                self.obligations.push(Obligation {
                    site: invariant.site,
                    goal: Goal::Loop {
                        function: function.name.clone(),
                        name: invariant.name.clone(),
                        first: true,
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.unsure(),
                    aside: false,
                    called_with: None,
                });
            }
        }
        self.rounds_keep(env, parts, path, None);
        let before = env.lets.clone();
        let mut named = Vec::new();
        for (k, cell) in changes.cells.iter().enumerate() {
            let before = match &known[k] {
                Some(after) if changes.walked == Some(k) => Before::After(after.clone()),
                _ => {
                    let unknown = self.unknown_cell(env, cell, "in the loop");
                    Before::Unknown(self.acted_on(env, cell, body, unknown))
                }
            };
            named.push((k, before));
        }
        self.fresh += 1;
        let name = format!("round {}", self.fresh);
        let step = self.constant(&name, "Int", None);
        self.round_begins(env, &changes, &step, &named);
        let mut round = vec![format!("(<= {from} {step})"), format!("(<= {step} {to})")];
        // The round before kept the invariants.
        env.lets[slot] = Some(Sym::Int(format!("(- {step} 1)")));
        for invariant in invariants {
            let term = self.quietly(|unit| unit.boolean(env, &invariant.expr, None));
            round.push(term);
        }
        // All of them are one name, which what is read in the round is said to
        // hold under.
        let mut each = Vec::new();
        if !keeps.is_empty() {
            let kept = self.constant(&format!("kept before {name}"), "Bool", None);
            for keeps in keeps.iter().filter(|kept| !kept.of_returned()) {
                let term = self.quietly(|unit| unit.guessed(env, keeps));
                each.push(term);
            }
            // What is asked of an item in the round is known of it where it is one of the
            // list that the rounds walk.
            if self.reads_calls() {
                self.known_items(env, keeps, &kept);
            }
            round.push(kept);
        }
        env.lets[slot] = Some(Sym::Int(step.clone()));
        let facts = path.map(|facts| {
            let mut facts = facts.to_vec();
            facts.extend(round.iter().chain(&each).cloned());
            facts
        });
        self.guards.extend(round.iter().cloned());
        let returned = self.alone(|unit| unit.block(env, body, facts.as_deref()));
        // What this one round passed says nothing of what is after it.
        self.passed.truncate(before_it);
        // A round that does not return keeps them.
        if let Some(mut facts) = facts {
            if let Some(ret) = &returned {
                self.rounds_keep(env, parts, Some(&facts), Some(ret));
                facts.push(format!("(not {})", ret.cond));
            }
            for invariant in invariants {
                let term = self.in_rule(|unit| unit.boolean(env, &invariant.expr, Some(&facts)));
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
                    aside: false,
                    called_with: None,
                });
            }
            self.rounds_keep(env, parts, Some(&facts), None);
        }
        self.guards.truncate(self.guards.len() - round.len());
        env.lets = before;
        // After the loop: unchanged when no round ran.
        let ran = format!("(<= {from} {to})");
        for cell in &changes.cells {
            let after = self.unknown_cell(env, cell, "after the loop");
            let after = self.acted_on(env, cell, body, after);
            let old = self.get(env, cell);
            let value = self.choose(&ran, after, old);
            self.put(env, cell, value);
        }
        self.again(env, &changes);
        // Where a round may return, and which is not known: some do, and give some
        // valid value.
        let returned = match (ended, returned) {
            (Some(ended), _) => ended,
            (None, None) => None,
            (None, Some(_)) => {
                let cond = and(&ran, &self.unknown("Bool"));
                let result = function.refined.result.as_ref();
                let result = result.unwrap_or(&function.result);
                let value = self.opaque(result, "returned in the loop");
                let failed = self.unknown("Int");
                Some(Ret {
                    cond,
                    value: self.ending(env, value, &failed),
                })
            }
        };
        // After the last round they hold, with the loop's name the last
        // number: said of values about which nothing else is known, since
        // what is said of known ones would be a fact where it is not proved.
        // A round that returned need not have kept them.
        env.lets[slot] = Some(Sym::Int(to.to_string()));
        let mut reached = and(&format!("(and true {})", self.guards.join(" ")), &ran);
        if let Some(returned) = &returned {
            reached = and(&reached, &self.not_ended(&returned.cond));
        }
        for invariant in invariants {
            let term = self.quietly(|unit| unit.boolean(env, &invariant.expr, None));
            self.learn(format!("(=> {reached} {term})"));
        }
        let some = known.iter().any(Option::is_some);
        for (cell, value) in changes.cells.iter().zip(known) {
            if let Some(value) = value {
                self.put(env, cell, value);
            }
        }
        self.again(env, &changes);
        // Where some of what they read is known and some is not, they are
        // what ties the one to the other. In a long row what is known of all
        // is long too, and they say what matters of it. What always fails is
        // found without what is proved.
        if some && (!all || self.joins.is_some()) && self.failing.is_none() {
            for invariant in invariants {
                let term = self.quietly(|unit| unit.boolean(env, &invariant.expr, None));
                self.learn(format!("(=> {reached} {term})"));
            }
        }
        self.kept_after(env, slot, (from, to), keeps, returned.as_ref());
        env.lets[slot] = None;
        if all {
            self.approximate = approximate;
        }
        // That the calls of every round ended well is known after the loop,
        // not in it.
        for (_, from) in &mut self.ended[calls_ended..read] {
            *from = self.obligations.len();
        }
        for merge in &mut self.merges[merges..] {
            merge.from = self.obligations.len();
        }
        // Nor is what is known of the values the rounds made: it rests on
        // what is proved of a round in the reading above.
        for fact in (self.extra[extra..stated].iter_mut())
            .chain(&mut self.round_facts[round_facts..round_stated])
        {
            if fact.learned {
                fact.from = self.obligations.len();
            }
        }
        self.passed.extend(passes);
        returned
    }

    /// While what rounds keep is looked for: that the invariants `keeps` of
    /// a loop hold here, before its first round or after one, or those of what
    /// is `returned`, of what a round returns.
    fn rounds_keep(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        path: Option<&[String]>,
        returned: Option<&Ret>,
    ) {
        let (Some(facts), Some(_)) = (path, &self.keeping) else {
            return;
        };
        let function = env.function.expect("a loop is in a function");
        for (k, kept) in parts.keeps.iter().enumerate() {
            let term = match (returned, kept.of_returned()) {
                (None, false) => self.guessed(env, kept),
                (Some(returned), true) => self.of_returned(env, kept, returned),
                _ => continue,
            };
            let about = (parts.slot, k, self.obligations.len());
            self.keeping.as_mut().expect("looked for").push(about);
            self.obligations.push(Obligation {
                site: 0,
                goal: Goal::Loop {
                    function: function.name.clone(),
                    name: kept.name.clone(),
                    first: false,
                },
                path: facts.to_vec(),
                term,
                approximate: true,
                aside: false,
                called_with: None,
            });
        }
    }

    /// States of what a loop `returned` what its rounds keep of that.
    fn returned_kept(&mut self, env: &Env<'p>, keeps: &[Guess], returned: &Ret) {
        for kept in keeps.iter().filter(|kept| kept.of_returned()) {
            let term = self.quietly(|unit| unit.of_returned(env, kept, returned));
            let here = self.guards.join(" ");
            self.learn(format!("(=> (and true {here}) {term})"));
        }
    }

    /// What `kept` says of what a round returns, said of `returned`.
    fn of_returned(&mut self, env: &Env<'p>, kept: &Guess, returned: &Ret) -> String {
        let mut when = returned.cond.clone();
        // A run that failed gave nothing.
        let value = match &returned.value {
            Sym::Choice { tag, cases } if Self::tells_failing(env.function) => {
                when = and(&when, &format!("(= {tag} 0)"));
                cases[0].clone()
            }
            value => value.clone(),
        };
        let mut inner = env.copy();
        inner.params.push(value);
        let term = self.guess(&inner, &kept.expr);
        format!("(=> {when} {term})")
    }

    /// Those of the invariants `keeps` of a loop that are taken to hold in its
    /// rounds and after it. What always fails is found without what is proved;
    /// and they are proved from the invariants as the body begins, so they are
    /// not known where those are not. Nor are they where a guess is read: what is
    /// guessed of what it calls would be read there once more for each guess, and
    /// what is guessed of what that calls for each of those.
    fn rounds_kept<'a>(&self, keeps: &'a [Guess]) -> &'a [Guess] {
        match self.guessing || self.failing.is_some() || self.rules.not_begun {
            true => &[],
            false => keeps,
        }
    }

    /// States after a loop what its rounds keep, `keeps`; `returned` is what it
    /// returned, and when. What says something of the number of the round, or of the items
    /// walked so far, is about the last one, `to`: where no round ran there is
    /// none, and what the loop changes is what it was.
    fn kept_after(
        &mut self,
        env: &mut Env<'p>,
        slot: usize,
        (from, to): (&str, &str),
        keeps: &[Guess],
        returned: Option<&Ret>,
    ) {
        if keeps.is_empty() {
            return;
        }
        let mut here = format!("(and true {})", self.guards.join(" "));
        if let Some(returned) = returned {
            self.returned_kept(env, keeps, returned);
            here = and(&here, &self.not_ended(&returned.cond));
        }
        let ran = and(&here, &format!("(<= {from} {to})"));
        let name = env.lets[slot].replace(Sym::Int(to.to_string()));
        // As many rounds as a list has items are not fewer than none.
        let rounds = sums::simplest(&format!("(+ (- {to} {from}) 1)"));
        let from_there = match is_count(&rounds, &self.sums.counts) {
            true => "true".to_string(),
            false => format!("(<= (- {from} 1) {to})"),
        };
        // What is in `env` is read only where the tests around it hold.
        let after = match returned {
            Some(returned) => and(&self.not_ended(&returned.cond), &from_there),
            None => from_there.clone(),
        };
        self.known_items(env, keeps, &after);
        for kept in keeps.iter().filter(|kept| !kept.of_returned()) {
            let term = self.quietly(|unit| unit.guessed(env, kept));
            let where_known = match kept.says_the_round(slot) {
                true => &ran,
                false => &here,
            };
            self.learn(format!("(=> {where_known} {term})"));
        }
        env.lets[slot] = name;
    }

    /// Reads a loop whose numbers are literals, as a call on known values
    /// gives them (SPEC.md §7.42.6), round by round: each round with its
    /// number, the slots what the round before left, the loop returning
    /// what the first round that returns does. `None` (read it as for any
    /// numbers) when the numbers are not literals, inside a reading "for
    /// every position", or past `UNROLLED` rounds. The proof of the
    /// function itself still reads the loop for any numbers, so its loop
    /// invariants are not needed here; with a `path`, where an example is run,
    /// they are asked before the first round and after each.
    fn unroll(
        &mut self,
        env: &mut Env<'p>,
        parts: &Loop<'_>,
        from: &str,
        to: &str,
        path: Option<&[String]>,
    ) -> Option<Option<Ret>> {
        let Loop { slot, body, .. } = *parts;
        if self.bound > 0 || !self.position.is_empty() || !self.reads_through() {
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
        if rounds > UNROLLED - self.unrolled || self.unrolled_items > UNROLLED_ITEMS {
            return None;
        }
        self.unrolled += rounds;
        let start = env.lets.clone();
        let before: Vec<bool> = env.lets.iter().map(Option::is_some).collect();
        let guards = self.guards.len();
        let mut earlier: Vec<Ret> = Vec::new();
        let mut last = None;
        let mut facts = path.map(<[String]>::to_vec);
        self.kept_in_run(env, parts, from.checked_sub(1), facts.as_deref());
        for number in from..=to {
            if !self.reads_through() || self.is_over() || self.too_long() {
                break;
            }
            if self.unrolled_items > UNROLLED_ITEMS {
                self.guards.truncate(guards);
                env.lets = start;
                return None;
            }
            env.lets[slot] = Some(Sym::Int(number.to_string()));
            self.unrolling += 1;
            let read = match number > least {
                true => {
                    let runs = format!("(<= {number} {last_term})");
                    let facts = facts.as_deref();
                    self.fork(env, &runs, Branch::Block(body), Branch::Block(&[]), facts)
                }
                false => self.block(env, body, facts.as_deref()),
            };
            self.unrolling -= 1;
            if read.as_ref().is_none_or(|ret| ret.cond != "true") {
                let not = read.as_ref().map(|ret| format!("(not {})", ret.cond));
                let ran = (number > least).then(|| format!("(<= {number} {last_term})"));
                let more: Vec<&str> = not.iter().chain(&ran).map(String::as_str).collect();
                let facts = with(&facts, &more);
                self.kept_in_run(env, parts, Some(number), facts.as_deref());
            }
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
            facts = with(&facts, &[&format!("(not {cond})")]);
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

    /// Asks the invariants of a loop that an example is run through, before its
    /// first round or after the round `number`, where `facts` hold.
    fn kept_in_run(
        &mut self,
        env: &mut Env<'p>,
        parts: &Loop<'_>,
        number: Option<i64>,
        facts: Option<&[String]>,
    ) {
        let (Some(facts), Some(number)) = (facts, number) else {
            return;
        };
        let function = env.function.expect("a loop is in a function");
        let first = env.lets[parts.slot].is_none();
        env.lets[parts.slot] = Some(Sym::Int(number.to_string()));
        for invariant in parts.invariants {
            let term = self.in_rule(|unit| unit.boolean(env, &invariant.expr, Some(facts)));
            self.obligations.push(Obligation {
                site: invariant.site,
                goal: Goal::Loop {
                    function: function.name.clone(),
                    name: invariant.name.clone(),
                    first,
                },
                path: facts.to_vec(),
                term,
                approximate: self.unsure(),
                aside: false,
                called_with: None,
            });
        }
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

    /// `term` with the names that stand for a number added to another one
    /// (`defined`) spelled out, and with `ends`, for an end of the rounds of
    /// a loop, also those that are one of several numbers, an `if`: the
    /// sum over the rounds is one for each (`Sums::sum`). So the count of a list is
    /// read alike whether it was named or not.
    fn spelled(&self, term: &str, ends: bool) -> String {
        let mut term = term.to_string();
        let mut ifs = 0;
        while let Some((name, is)) = names_in(&term).into_iter().find_map(|name| {
            let is = self.named_ints.get(name)?;
            let long = term.len() + term.matches(name).count() * is.len();
            let choice = is.starts_with("(ite ") && long < 8 * LONG_JOINED;
            let known = match parts(is)?.as_slice() {
                ["+" | "-", _, by] => literal(by).is_some(),
                _ => ends && choice && ifs < MOST_ENDS,
            };
            known.then(|| (name.to_string(), is))
        }) {
            ifs += usize::from(is.starts_with("(ite "));
            term = term.replace(&name, is);
        }
        term
    }

    /// Gives every slot that has a value a name of its own, so that the
    /// next round reads the name and not the whole term again.
    fn named(&mut self, env: &mut Env<'p>) {
        for s in 0..env.lets.len() {
            if let Some(sym) = env.lets[s].take() {
                if let Sym::List(items) = &sym {
                    let more = items.rest().len();
                    self.reading(more / 16);
                    self.unrolled_items += more;
                }
                env.lets[s] = Some(self.defined(sym));
            }
        }
    }

    /// The test of an `if`, with a name where it is long ([`Self::joined`]);
    /// where it is asked in every round of a loop, only where it reads what
    /// an `if` before it in the round left, so that a row of them is not said
    /// once for each way through it. One that is asked again as it was gets no
    /// name: it is the same term.
    fn tested(&mut self, cond: String, at: &FnStmt) -> String {
        let round = self.rounds.last().filter(|_| self.in_rounds()).cloned();
        let before = |(of, test): &(String, String)| {
            Some(of) == round.as_ref() && cond != *test && cond.contains(test.as_str())
        };
        let long = cond.len() >= LONG_JOINED;
        if long && self.tests.iter().any(before) && !cond.contains(changes::MARK) {
            let name = self.shared(TESTED, site_of(at));
            let name = self.constant(&name, "Bool", None);
            self.state(format!("(= {name} {cond})"));
            self.tests.extend(round.map(|round| (round, name.clone())));
            return name;
        }
        self.tests.extend(round.map(|round| (round, cond.clone())));
        let Sym::Bool(cond) = self.joined(Sym::Bool(cond)) else {
            unreachable!("a condition stays one");
        };
        cond
    }

    /// What a line of a body left (the value of a `let`, the test of an
    /// `if`, a slot after one), with names for its parts where one is long:
    /// the lines after it read a name, and not the whole term again each
    /// time, so what a body says grows with its length only.
    fn joined(&mut self, sym: Sym) -> Sym {
        /// Whether a list is made of others by more changes than are read
        /// again without a name.
        fn many(lists: &[ListDef], list: usize, changes: usize) -> bool {
            let more = |of: usize| many(lists, of, changes + 1);
            changes >= LONG_CHANGES
                || match &lists[list] {
                    ListDef::Named(..) | ListDef::Known(_) | ListDef::Rounded(_) => false,
                    ListDef::Append { of, .. } | ListDef::Picked { of, .. } => of.is_some_and(more),
                    ListDef::Set { of, .. }
                    | ListDef::RemoveAt { of, .. }
                    | ListDef::Map { of, .. }
                    | ListDef::First(of) => more(*of),
                    ListDef::Choose {
                        then, otherwise, ..
                    } => more(*then) || more(*otherwise),
                    // What a loop made of each item.
                    ListDef::Walked { item, .. } => long(item, lists, &mut Checked::default()),
                }
        }
        /// `short` are the lists that hold nothing long.
        fn long(sym: &Sym, lists: &[ListDef], short: &mut Checked) -> bool {
            let leaf = |t: &String| t.len() >= LONG_JOINED;
            if let Sym::List(items) = sym {
                return !items.settled()
                    && !short.every(items, |item, short| !long(item, lists, short));
            }
            let mut long = |sym: &Sym| long(sym, lists, short);
            match sym {
                Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => leaf(t),
                Sym::Record(_, parts) => parts.iter().any(long),
                Sym::Option { some, value } => leaf(some) || long(value),
                Sym::List(_) => unreachable!("looked at above"),
                Sym::Items(count, of) => leaf(count) || of.is_some_and(|of| many(lists, of, 0)),
                Sym::Choice { tag, cases } => leaf(tag) || cases.iter().any(long),
                Sym::Entity {
                    fields, tags, held, ..
                } => fields.iter().chain(held).any(long) || tags.iter().any(leaf),
            }
        }
        match self.bound == 0
            && self.position.is_empty()
            && self.named.is_none()
            && long(&sym, &self.lists, &mut self.short)
        {
            true => self.defined(sym),
            false => sym,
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
            let rounds = [this.rounds.as_slice(), &this.position].concat();
            let key = (this.one_value.term(&term), rounds);
            let first = (this.round_values.get(&key))
                .filter(|(name, _)| names_of(name).all(|n| this.consts.has(n) || this.funs.has(n)))
                .cloned();
            if let Some((name, of)) = &first
                && *of == term
            {
                return name.clone();
            }
            this.fresh += 1;
            let name = this.constant(&format!("round value {}", this.fresh), sort, None);
            this.state(format!("(= {name} {term})"));
            match first {
                Some((first, _)) => this.one_value.note_term(&first, &name),
                None => drop(this.round_values.insert(key, (name.clone(), term.clone()))),
            }
            if sort == "Real" {
                this.named_decimal(&name, &term);
            }
            if sort == "Int" {
                if is_count(&term, &this.sums.counts) {
                    this.sums.counts.insert(name.clone());
                }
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
            Sym::List(items) if items.settled() => Sym::List(items),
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
                    _ => self.one_list(count.clone(), ListDef::Rounded(of)),
                });
                Sym::Items(count, of)
            }
            Sym::Entity {
                entity,
                fields,
                tags,
                held,
            } => Sym::Entity {
                entity,
                fields: fields.into_iter().map(|f| self.defined(f)).collect(),
                tags: tags.into_iter().map(|t| leaf(self, t, "Int")).collect(),
                held: held.into_iter().map(|f| self.defined(f)).collect(),
            },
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
        let some = |unit: &mut Self, env: &Env<'p>, s: usize| {
            let unknown = unit.opaque(&function.refined.lets[s], "in the loop");
            unit.acted_on(env, &changes::Cell::Slot(s), body, unknown)
        };
        for &s in &slots {
            env.lets[s] = Some(some(self, env, s));
        }
        self.alone(|unit| unit.block(env, body, path));
        // The round that ends the command: read again, with no
        // obligations, with values of its own. The statement returns when
        // that round's `return` is reached: what gives it is known only of
        // what follows the loop (a promise of `ensures`), never of the
        // round read above.
        for &s in &slots {
            env.lets[s] = Some(some(self, env, s));
        }
        let returned = self.quietly(|unit| unit.alone(|unit| unit.block(env, body, None)));
        Some(match returned {
            Some(ret) => ret,
            // A block that never returns never ends the rounds.
            None => Ret {
                cond: "false".to_string(),
                value: self.nothing(env),
            },
        })
    }

    /// A marked place: what is built or called there, and with `path` the
    /// obligations it gives.
    fn at(&mut self, env: &Env, site: usize, of: &Expr, path: Option<&[String]>) -> Sym {
        let Some(facts) = path else {
            // A call is reported where it is written (SPEC.md §7.62).
            if let (Expr::Call { function, args, .. }, true) = (of, self.failing.is_some()) {
                let args = args.iter().map(|a| self.eval(env, a, None)).collect();
                let place = changes::site_of(of);
                let name = self.function(*function).name.clone();
                return self.within(env, Some(site), place, What::Function(name), |unit| {
                    unit.call(*function, args)
                });
            }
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
                    approximate: self.unsure(),
                    aside: false,
                    called_with: None,
                });
            }
            return built;
        }
        // The rule of `toInt` (SPEC.md §7.27.2): `isInt` is true of its
        // text.
        if let Expr::ToInt(text, _) = of {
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
                approximate: self.unsure(),
                aside: false,
                called_with: None,
            });
            return value;
        }
        // The rule of `at` (SPEC.md §7.40.2): the position is from 0 to
        // the count of the list less one.
        if let Expr::ListAt {
            of: list,
            position: asked,
            ..
        } = of
        {
            let count = Self::count(&self.eval(env, list, path));
            let Sym::Int(position) = self.eval(env, asked, path) else {
                unreachable!("an Int position");
            };
            // `list[identity]` finds the position itself (SPEC.md §7.14.3).
            let rule = match &**asked {
                Expr::ListFind { field: Some(_), .. } => entia_check::standard::FOUND,
                _ => ("at", entia_check::standard::IN_RANGE),
            };
            // What the item is may not be known; whether there is one is.
            let approximate = self.unsure();
            let value = self.eval(env, of, None);
            self.obligations.push(Obligation {
                site,
                goal: Goal::Requires {
                    function: rule.0.to_string(),
                    name: rule.1.to_string(),
                },
                path: facts.to_vec(),
                term: format!("(and (>= {position} 0) (< {position} {count}))"),
                approximate,
                aside: false,
                called_with: None,
            });
            return value;
        }
        // The rule of `remainder` (SPEC.md §7.26.7).
        if let Expr::Remainder(_, divisor, _) = of {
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
                approximate: self.unsure(),
                aside: false,
                called_with: None,
            });
            return value;
        }
        if let Expr::Call { function, args, .. } = of {
            let args: Vec<Sym> = args.iter().map(|a| self.eval(env, a, path)).collect();
            let callee = self.function(*function);
            // What a constructor needs is proved here; in the body of an
            // action or a constructor the line before asks it (SPEC.md
            // §7.15.1). What it gives is what any call gives.
            if callee.makes().is_some() && !self.tries {
                let known = (self.approximate, self.loose);
                self.called(
                    callee,
                    callee.name.clone(),
                    args.clone(),
                    Some((site, facts)),
                );
                (self.approximate, self.loose) = known;
            }
            // Nothing is changed yet while the first is as it was given.
            let changed = env.params.is_empty()
                || env
                    .lets
                    .first()
                    .is_some_and(|l| l.as_ref() != env.params.first());
            if self.changes_owner && changed && self.relies_on_rules(*function) {
                let types = callee.refined.params.iter();
                for (ty, arg) in types.zip(&args) {
                    for (goal, term) in self.owner_rules(ty, arg) {
                        self.obligations.push(Obligation {
                            site,
                            goal,
                            path: facts.to_vec(),
                            term,
                            approximate: self.unsure(),
                            aside: false,
                            called_with: None,
                        });
                    }
                }
            }
            for requires in &callee.requires {
                let inner = Env {
                    params: args.clone(),
                    lets: Vec::new(),
                    function: None,
                    runs: false,
                };
                let term = self.boolean(&inner, &requires.expr, None);
                self.obligations.push(Obligation {
                    site,
                    goal: match &requires.of {
                        Some(refinement) => Goal::Invariant {
                            value: refinement.clone(),
                            name: requires.name.clone(),
                        },
                        None => Goal::Requires {
                            function: callee.name.clone(),
                            name: requires.name.clone(),
                        },
                    },
                    path: facts.to_vec(),
                    term,
                    approximate: self.unsure(),
                    aside: false,
                    called_with: None,
                });
            }
            if self.stack.first().is_some_and(|r| r.function == *function) {
                self.self_calls.push(SelfCall {
                    site,
                    path: facts.to_vec(),
                    args: args.clone(),
                });
            }
            self.asks_given(of, &args, path);
            return self.call(*function, args);
        }
        let built = self.eval(env, of, path);
        // Any other value of its type was made elsewhere, where its rules are proved.
        let makes = matches!(of, Expr::Record { .. } | Expr::With { .. });
        if let (true, Sym::Record(value, fields)) = (makes, &built) {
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
                    approximate: self.unsure(),
                    aside: false,
                    called_with: None,
                });
            }
        }
        built
    }

    /// The SMT-LIB script that is unsatisfiable exactly when the
    /// obligation, number `index`, follows from the facts.
    fn script(&self, index: usize, assumed: &[String], obligation: &Obligation) -> String {
        let mut out = String::new();
        // What the compiler worked out of the texts written in the program
        // (their length, trim and number, below, or folded where they were
        // read) is taken on faith (SPEC.md §7.59.2): the script says so.
        let stated =
            self.uses_length || self.uses_trim || self.uses_to_int || !self.orders.is_empty();
        if self.folded_texts || (stated && !self.texts.is_empty()) {
            let _ = writeln!(out, "{TEXTS_WORKED_OUT}");
        }
        for (name, (), sort) in &self.consts.list {
            let _ = writeln!(out, "(declare-const {name} {sort})");
        }
        for (name, arity, sort) in &self.funs.list {
            if name.starts_with(changes::MARK) {
                continue;
            }
            let ints = vec!["Int"; *arity].join(" ");
            let _ = writeln!(out, "(declare-fun {name} ({ints}) {sort})");
        }
        for (_, name) in &self.kept_lists {
            let _ = writeln!(out, "(declare-const {name} Int)");
        }
        // What is asked of every position is asked of one that nothing more is known of.
        let asked: Vec<&str> = (obligation.path.iter().map(String::as_str))
            .chain([obligation.term.as_str()])
            .collect();
        for position in sums::outer(&asked.join(" ")) {
            let _ = writeln!(out, "(declare-const {position} Int)");
        }
        out.push_str(&self.names_from(0));
        for (name, sorts, sort) in &self.kept_funs {
            let _ = writeln!(out, "(declare-fun {name} ({}) {sort})", sorts.join(" "));
        }
        for (name, positions, term) in &self.long_lists {
            let positions: Vec<String> = positions.iter().map(|p| format!("({p} Int)")).collect();
            let _ = writeln!(
                out,
                "(define-fun {name} ({}) Int {term})",
                positions.join(" ")
            );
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
        for order in &self.orders {
            let place = order.place();
            let _ = writeln!(out, "(declare-fun {place} (Int) Real)");
            let _ = writeln!(out, "(declare-fun {} (Real) Int)", order.at());
            let _ = writeln!(out, "{}", order.one_each());
            let mut texts: Vec<(&str, usize)> = (self.texts.iter())
                .filter(|(text, _)| order.has(text))
                .map(|(text, code)| (text.as_str(), *code))
                .collect();
            texts.sort_by(|(a, _), (b, _)| order.compare(a, b));
            for pair in texts.windows(2) {
                let (a, b) = (pair[0].1, pair[1].1);
                let _ = writeln!(out, "(assert (< ({place} {a}) ({place} {b})))");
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
        let from_here = |f: &&Stated| f.from <= index;
        // Without anything known on the way, what was not proved is not proved here.
        let on_the_way = obligation.path.iter().any(|fact| fact != "true")
            || (!self.merged_where.is_empty() && sums::tells_ways_apart(&obligation.term));
        let merged_where = (self.merged_where.iter())
            .filter(|(_, _, tried)| on_the_way || !tried)
            .map(|(fact, from, _)| (fact, from));
        for fact in assumed
            .iter()
            .chain(self.extra.iter().filter(from_here).map(|f| &f.said))
            .chain(&self.definitions)
            .chain(self.round_facts.iter().filter(from_here).map(|f| &f.said))
            .chain(
                (self.merged.iter().map(|(fact, from)| (fact, from)))
                    .chain(merged_where)
                    .filter_map(|(fact, from)| (*from <= index).then_some(fact)),
            )
            .chain(&self.same_terms())
            .chain(&obligation.path)
        {
            let _ = writeln!(rest, "(assert {fact})");
        }
        let _ = writeln!(rest, "(assert (not {}))", obligation.term);
        self.sums.script(&rest, "", &mut out);
        out.push_str(&rest);
        self.ended_before(index, out)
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
                    aside: false,
                    called_with: None,
                };
                let script = self.script(usize::MAX, assumed, &obligation);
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
                certify::record(
                    subject.file(*site),
                    subject.sites[*site],
                    &what,
                    None,
                    script,
                );
            }
        }
        if !proved {
            out.push(Diagnostic::new(
                Code::MayNotEnd,
                subject.file(first.site),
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
/// stop at `BUDGET` (its nonlinear arithmetic, `nlsat`, and its search for a
/// model of the rules for all positions): a proof that takes
/// longer is not known (`E0311`). Far above what any proof within `BUDGET`
/// takes, so a result does not depend on the machine.
pub(crate) const TIMEOUT_MS: u32 = 20_000;

/// The limits of one check: `BUDGET` and the backstop `TIMEOUT_MS`.
pub(crate) fn limits() -> z3::Params {
    limits_of(BUDGET)
}

/// The limits of one check with `budget` steps: one with a part of `BUDGET` has
/// a quarter of the time, still far above what it takes.
pub(crate) fn limits_of(budget: u32) -> z3::Params {
    let mut params = z3::Params::new();
    params.set_u32("rlimit", budget);
    let part = if budget < BUDGET { 4 } else { 1 };
    params.set_u32("timeout", TIMEOUT_MS / part);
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
    solve_for(script, sums, Want::Example)
}

/// Whether `script` is proved, and how: no example is looked for, which can
/// take longer than the proof.
fn solve_proof(script: &str, sums: &sums::Sums) -> Answer {
    solve_for(script, sums, Want::Proof)
}

/// What a check of a script is for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Want {
    /// A proof that may also be found with more facts, with a tenth of the
    /// budget.
    Quick,
    /// A proof.
    Proof,
    /// A proof, or an example that breaks it.
    Example,
}

fn solve_for(script: &str, sums: &sums::Sums, want: Want) -> Answer {
    // Each check gets a context of its own, so what Z3 did for earlier
    // checks (its terms, their order) cannot change this answer: a proof
    // gives the same answer whatever else the program holds.
    z3::with_z3_config(&z3::Config::new(), || solve_sums_alone(script, sums, want))
}

/// Looks for a proof only, with a tenth of the budget and nothing more
/// said of the sums.
fn solve_quickly(script: &str, sums: &sums::Sums) -> Answer {
    z3::with_z3_config(&z3::Config::new(), || {
        solve_sums_once(script, sums, Want::Quick)
    })
}

/// Looks for a proof only, with a tenth of the budget and no look at models: that
/// takes no steps, so nothing but the clock would end it. The steps, and what is proved.
fn proved_plainly(script: &str, budget: u32) -> Option<(u32, String)> {
    let script = grounded(script).unwrap_or_else(|| script.to_string());
    match solved_directly(&script, budget, Models::None) {
        Direct::Proved(used) => Some((used, script)),
        _ => None,
    }
}

/// How much is done to prove a lemma.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lemma {
    /// Only what takes few steps.
    Easy,
    Any,
}

impl Lemma {
    fn solve(self, script: &str, sums: &sums::Sums) -> Answer {
        match self {
            Lemma::Easy => solve_near(script, sums, BUDGET / 25),
            Lemma::Any => solve_lemma(script, sums),
        }
    }
}

/// Looks for a proof of a lemma in `budget` steps, with only the facts nearest to what
/// is asked: it is then found, or not, whatever else there is to know (SPEC.md §7.43.5).
fn solve_near(script: &str, sums: &sums::Sums, budget: u32) -> Answer {
    let near = [
        near::nearest(script),
        sums.with_near_firsts(script),
        sums.with_near_two(script),
    ];
    (near.into_iter().flatten())
        .find_map(|more| proved_plainly(&more, budget))
        .map_or(Answer::Unknown, |(used, proved)| {
            Answer::Proved(used, Some(proved))
        })
}

/// Looks for a proof of a lemma only, with a tenth of the budget: first with the
/// nearest facts, then without what the sums say of their rounds that count (SPEC.md
/// §7.46.26), then with it.
fn solve_lemma(script: &str, sums: &sums::Sums) -> Answer {
    if sums.lemmas.tried(script) {
        return Answer::Unknown;
    }
    if let near @ Answer::Proved(..) = solve_near(script, sums, BUDGET / 10) {
        return near;
    }
    if sums.lemmas.failed(goal_of(script)) {
        return Answer::Unknown;
    }
    let mut answer = Answer::Unknown;
    let all = [Some(script.to_string()), sums.with_counted(script)];
    for more in all.into_iter().flatten() {
        answer = solve_quickly(&more, sums);
        if let Answer::Proved(used, proved) = answer {
            let proved = proved.or_else(|| (more != script).then_some(more));
            return Answer::Proved(used, proved);
        }
    }
    sums.lemmas.fails(goal_of(script));
    sums.lemmas.not_again(script);
    answer
}

fn solve_sums_alone(script: &str, sums: &sums::Sums, want: Want) -> Answer {
    // What a few steps prove of two rounds that count (SPEC.md §7.46.26) comes first: what is
    // tried after it may take all of its time.
    if let Some(two) = sums.with_two(script) {
        if let answer @ Answer::Proved(..) = solve_sums_once(script, sums, Want::Quick) {
            return answer;
        }
        if let Some((used, proved)) = proved_plainly(&two, BUDGET / 20) {
            return Answer::Proved(used, Some(proved));
        }
    }
    // More of the sums only when it is not proved without that.
    let all = sums.with_more(script, sums::More::All);
    let tried = all.is_some();
    if let Some(all) = all {
        if let answer @ Answer::Proved(..) = solve_sums_once(script, sums, Want::Quick) {
            return answer;
        }
        // Comparing them proves in few steps what it proves.
        let compared = sums.with_more(script, sums::More::Compared);
        let compared = compared.filter(|more| proved_within(more, BUDGET / 20));
        let opaque = sums.with_more(script, sums::More::Opaque);
        for more in [compared, Some(all), opaque].into_iter().flatten() {
            if let Answer::Proved(used, proved) = solve_sums_once(&more, sums, Want::Quick) {
                return Answer::Proved(used, Some(proved.unwrap_or(more)));
            }
        }
    }
    // With what the sums say of their rounds that count, and the first round of the others
    // for the positions the goal's rules read (SPEC.md §7.46.8, §7.46.26), only when it is
    // not proved without them: a proof is not given more to read than it needs.
    let Some(more) = sums.with_counted(script) else {
        return solve_sums_once(script, sums, want);
    };
    if !tried && let answer @ Answer::Proved(..) = solve_sums_once(script, sums, Want::Quick) {
        return answer;
    }
    // What its sums say of their rounds follows from the rest: an example is found more
    // easily without it.
    if want == Want::Example
        && sums.are_in(script)
        && let example @ Answer::Broken(..) = small_example(script, sums, whole_budget(script))
    {
        return example;
    }
    match solve_sums_once(&more, sums, want) {
        Answer::Proved(used, proved) => Answer::Proved(used, Some(proved.unwrap_or(more))),
        answer => answer,
    }
}

fn solve_sums_once(script: &str, sums: &sums::Sums, want: Want) -> Answer {
    // The rules of `length` and `trim` for all texts first stated for the
    // texts the script names only (SPEC.md §7.23.8): quick, and a model of
    // that is an example. What that leaves open is asked with the rules
    // for all texts.
    if let Some(ground) = grounded(script) {
        match solve_script(&ground, sums, want) {
            Answer::Unknown => {}
            Answer::Proved(used, _) => return Answer::Proved(used, Some(ground)),
            answer => return answer,
        }
    }
    solve_script(script, sums, want)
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
pub const FACTS: [Fact; 5] = [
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
    Fact {
        about: "|place of text|",
        says: "the texts are in one order, each at a place of its own",
        smt: TEXTS_IN_PLACES,
        lean: Some("Entia.Text.texts_in_places"),
    },
    Fact {
        about: "|place of instant|",
        says: "the instants are in one order, each at a place of its own",
        smt: INSTANTS_IN_PLACES,
        lean: Some("Entia.Text.instants_in_places"),
    },
];

/// An order of texts (SPEC.md §7.17.7). The scripts give each text a place, a
/// number: a text is before another exactly when its place is less.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Order {
    /// Of texts and dates, by their characters.
    Texts,
    /// Of instants: by their characters without the `Z`.
    Instants,
}

impl Order {
    const ALL: [Order; 2] = [Order::Texts, Order::Instants];

    /// The function that gives a text its place.
    fn place(self) -> &'static str {
        match self {
            Order::Texts => "|place of text|",
            Order::Instants => "|place of instant|",
        }
    }

    /// The function that gives the text at a place.
    fn at(self) -> &'static str {
        match self {
            Order::Texts => "|text at|",
            Order::Instants => "|instant at|",
        }
    }

    /// That each text has a place of its own, for all texts.
    fn one_each(self) -> &'static str {
        match self {
            Order::Texts => TEXTS_IN_PLACES,
            Order::Instants => INSTANTS_IN_PLACES,
        }
    }

    /// Whether `text` is one of those it orders.
    fn has(self, text: &str) -> bool {
        self == Order::Texts || text.ends_with('Z')
    }

    fn compare(self, a: &str, b: &str) -> std::cmp::Ordering {
        match self {
            Order::Texts => a.cmp(b),
            Order::Instants => a[..a.len() - 1].cmp(&b[..b.len() - 1]),
        }
    }
}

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
    "; the compiler worked out length, trim, number and order of texts written in the program";

/// Whether the proof whose script is `script` relied on what the compiler
/// worked out of texts written in the program.
pub fn texts_worked_out(script: &str) -> bool {
    script.lines().any(|line| line == TEXTS_WORKED_OUT)
}

/// `length` is at least 0 (SPEC.md §7.23.7).
const LENGTH_AT_LEAST_0: &str = "(assert (forall ((t Int)) (>= (|length| t) 0)))";

/// Two texts at one place are one text (SPEC.md §7.17.7).
const TEXTS_IN_PLACES: &str = "(assert (forall ((t Int)) (! (= (|text at| (|place of text| t)) \
                               t) :pattern ((|place of text| t)))))";
const INSTANTS_IN_PLACES: &str = "(assert (forall ((t Int)) (! (= (|instant at| (|place of \
                                  instant| t)) t) :pattern ((|place of instant| t)))))";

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
    for order in Order::ALL {
        if lines.contains(&order.one_each()) {
            let (place, at) = (order.place(), order.at());
            let mut placed = Vec::new();
            call_args(&body, place, &mut placed);
            for x in &placed {
                let _ = writeln!(out, "(assert (= ({at} ({place} {x})) {x}))");
            }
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

/// How long a script may be written out ([`written_out`]).
const MAX_WRITTEN: usize = 5_000_000;

/// How long `script` is with each function it defines written out where it is
/// used, as Z3 reads it: what a change of a list leaves is read through the
/// changes before it, more than once each, so a script that is not long can
/// say more than can be read, and no budget ends that.
fn written_out(script: &str) -> usize {
    let mut functions: HashMap<&str, usize> = HashMap::new();
    let mut whole: usize = 0;
    for line in script.lines() {
        let defined = line
            .strip_prefix("(define-fun ")
            .and_then(|l| names_of(l).next().map(|name| (name, &l[name.len()..])));
        let body = defined.map_or(line, |(_, rest)| rest);
        let long = names_of(body)
            .filter_map(|name| functions.get(name))
            .fold(body.len(), |sum, more| sum.saturating_add(*more));
        if let Some((name, rest)) = defined
            && !rest.starts_with(" () ")
        {
            functions.insert(name, long);
        }
        whole = whole.saturating_add(long);
    }
    whole
}

/// Gives `solver` the script to read; whether it did, which only the length of the
/// script is a reason for not to.
fn load(solver: &z3::Solver, script: String) -> bool {
    if written_out(&script) > MAX_WRITTEN {
        return false;
    }
    let read = solver.load_smtlib2(script);
    debug_assert!(read.is_ok(), "a script that Z3 cannot read: {read:?}");
    read.is_ok()
}

/// Whether `script`, as it is, is proved in `budget` steps.
fn proved_within(script: &str, budget: u32) -> bool {
    z3::with_z3_config(&z3::Config::new(), || {
        let solver = z3::Solver::new();
        solver.set_params(&limits_of(budget)).is_ok()
            && load(&solver, script.to_string())
            && solver.check() == z3::SatResult::Unsat
    })
}

/// Whether every number of an example is one that an `Int` or a `Decimal` can be: no
/// third, no root of 2, and no `Int` past the largest (SPEC.md §7.46.15).
fn has_values(model: &str) -> bool {
    if model.contains("root-obj") {
        return false;
    }
    let digits = |t: &str| t.strip_suffix(".0").unwrap_or(t).to_string();
    let words: Vec<String> = (model.split(|c: char| c.is_whitespace() || c == '(' || c == ')'))
        .filter(|word| !word.is_empty())
        .map(digits)
        .collect();
    let numbers = (words.iter()).filter(|word| word.bytes().all(|b| b.is_ascii_digit()));
    // The least `Int` is one further from 0 than the largest.
    let small = numbers.into_iter().all(|n| n.parse::<i64>().is_ok());
    let ended = words
        .windows(3)
        .filter(|three| three[0] == "/")
        .all(|three| {
            let (Ok(over), Ok(mut under)) = (three[1].parse::<i128>(), three[2].parse::<i128>())
            else {
                return false;
            };
            for prime in [2, 5] {
                while under % prime == 0 && under != 0 {
                    under /= prime;
                }
            }
            under != 0 && over % under == 0
        });
    small && ended
}

/// `script` where every number a model gives a name is an `Int` or a `Decimal` of at
/// most three digits after the point, also in lists, which are short: a model of that is
/// one of `script`.
fn with_values(script: &str) -> String {
    let limits = |term: &str, sort: &str| match sort {
        "Int" => format!(
            "(assert (<= (- {}) {term} {}))\n",
            i64::MIN.unsigned_abs(),
            i64::MAX
        ),
        "Real" => format!("(assert (is_int (* 1000.0 {term})))\n"),
        _ => String::new(),
    };
    // Before what it asks, its last line.
    let goal = goal_of(script);
    let mut out = script
        .trim_end()
        .strip_suffix(goal)
        .unwrap_or(script)
        .to_string();
    for line in script.lines() {
        let Some(name) = names_of(line).next() else {
            continue;
        };
        let rest = &line[line.find(name).unwrap_or(0) + name.len()..];
        let sort = rest.trim_end_matches(')').rsplit(' ').next().unwrap_or("");
        if line.starts_with("(declare-const ") {
            out.push_str(&limits(name, sort));
        } else if line.starts_with("(declare-fun ") && rest.starts_with(" (Int) ") {
            for k in 0..3 {
                out.push_str(&limits(&format!("({name} {k})"), sort));
            }
        }
    }
    let mut out = short_lists(&out).unwrap_or(out);
    let _ = writeln!(out, "{goal}");
    out
}

/// The steps that `script` may take. What reads the items that rounds appended to a
/// list is proved in few steps or not at all, and each step takes longer: more of them
/// only make a refusal wait.
fn whole_budget(script: &str) -> u32 {
    match script.contains("(declare-fun |rank ") {
        true => BUDGET / 3,
        false => BUDGET,
    }
}

/// What `script` asks: its last line.
fn goal_of(script: &str) -> &str {
    script.trim_end().lines().last().unwrap_or_default()
}

/// Looks for a proof of `script`, or an example, unless as good a try found none.
fn solve_script(script: &str, sums: &sums::Sums, want: Want) -> Answer {
    // A tenth of the budget where a proof may also be found with more facts: that
    // check comes after.
    let budget = match want {
        // What was not proved without guesses has a short proof with them, or none;
        // an example was looked for.
        _ if sums.again => BUDGET / 20,
        Want::Quick => BUDGET / 10,
        Want::Proof | Want::Example => whole_budget(script),
    };
    let want = match want {
        Want::Example if sums.again => Want::Proof,
        want => want,
    };
    let tried = (sums.unproved.lock().ok()).and_then(|tried| tried.get(script).copied());
    if want != Want::Example && tried.is_some_and(|tried| tried >= budget) {
        return Answer::Unknown;
    }
    let mut answer = solve_within(script, sums, want, budget);
    // An example has values that their types have, or is none.
    if matches!(&answer, Answer::Broken(model) if !has_values(model)) {
        answer = match solve_within(&with_values(script), sums, want, budget) {
            answer @ Answer::Broken(..)
                if let Answer::Broken(model) = &answer
                    && has_values(model) =>
            {
                answer
            }
            _ => Answer::Unknown,
        };
    }
    if let (Answer::Unknown, Ok(mut tried)) = (&answer, sums.unproved.lock()) {
        tried.insert(script.to_string(), budget);
    }
    answer
}

fn solve_within(script: &str, sums: &sums::Sums, want: Want, budget: u32) -> Answer {
    // The solver warns on the console when a term it was told to match on
    // reads as an `if` once its name is looked up (`|term 1|`), and picks
    // terms itself: nothing a programmer can use.
    static QUIET: std::sync::Once = std::sync::Once::new();
    QUIET.call_once(|| z3::set_global_param("warning", "false"));
    let full = script.to_string();
    let solver = z3::Solver::new();
    // Where Z3 looks for a model of what this goal reads for longer than it may,
    // which takes no steps, it does so with other facts beside it as well.
    let goal = goal_of(script);
    let known = (sums.endless.lock().ok()).and_then(|goals| goals.get(goal).copied());
    // So it does for the most part where two lists are compared item by item.
    if known.is_some() || compares_lists(goal) {
        let tried = (sums.unproved.lock().ok()).and_then(|tried| tried.get(script).copied());
        if tried.is_none_or(|tried| tried < budget) {
            // Without looking for a model it says soon that it has no proof: most are found
            // so, some only with a few. Where that ran out of time it is not done again, nor
            // where a quick try used up its steps without one.
            let endless = known == Some(true);
            let mut used_up = false;
            if want == Want::Quick || endless {
                match solved_directly(&full, budget, Models::None) {
                    Direct::Proved(used) => return Answer::Proved(used, None),
                    Direct::OutOfSteps => used_up = true,
                    Direct::OutOfTime | Direct::Unknown => {}
                }
            }
            if !endless && !used_up {
                match solved_directly(&full, budget, Models::Few) {
                    Direct::Proved(used) => return Answer::Proved(used, None),
                    Direct::OutOfTime => {
                        if let Ok(mut goals) = sums.endless.lock() {
                            goals.insert(goal.to_string(), true);
                        }
                    }
                    Direct::OutOfSteps | Direct::Unknown => {}
                }
            }
        }
        return match want == Want::Example {
            true if sums.are_in(&full) => small_example(&full, sums, budget),
            true => short_example(&full, budget),
            false => Answer::Unknown,
        };
    }
    let params = limits_of(budget);
    if solver.set_params(&params).is_err() || !load(&solver, full.clone()) {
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
            let out_of_time = stopped(&solver) && steps(&solver).saturating_sub(before) < budget;
            if out_of_time && let Ok(mut goals) = sums.endless.lock() {
                goals.insert(goal.to_string(), false);
            }
            let models = match out_of_time || want == Want::Quick {
                true => Models::None,
                false => Models::Any,
            };
            if let Direct::Proved(used) = solved_directly(&full, budget, models) {
                return Answer::Proved(used, None);
            }
            if want != Want::Example || sums.are_in(&full) {
                return Answer::Unknown;
            }
            if !out_of_time
                && let Some(simple) = sums::simple_rounds(&full)
                && let example @ Answer::Broken(_) = an_example(simple, budget)
            {
                return example;
            }
            // Then one of short lists, which is quick to find where there is one.
            return short_example(&full, budget / 10);
        }
        z3::SatResult::Sat if !sums.are_in(&full) => {
            return match solver.get_model() {
                Some(model) => Answer::Broken(model.to_string()),
                None => Answer::Unknown,
            };
        }
        z3::SatResult::Sat if want != Want::Example => return Answer::Unknown,
        z3::SatResult::Sat => {}
    }
    small_example(&full, sums, budget)
}

/// One where the numbers that the sums of `script` are taken to are small, so that a
/// model's sums are those of a list.
fn small_example(script: &str, sums: &sums::Sums, budget: u32) -> Answer {
    for limit in sums::SMALL {
        let solver = z3::Solver::new();
        if solver.set_params(&limits_of(budget)).is_err()
            || !load(&solver, sums.small(script, limit))
        {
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

/// An example that breaks what `script` says, looked for within `budget`.
fn an_example(script: String, budget: u32) -> Answer {
    let solver = z3::Solver::new();
    if solver.set_params(&limits_of(budget)).is_ok()
        && load(&solver, script)
        && solver.check() == z3::SatResult::Sat
        && let Some(model) = solver.get_model()
    {
        return Answer::Broken(model.to_string());
    }
    Answer::Unknown
}

/// One where every list is short.
fn short_example(script: &str, budget: u32) -> Answer {
    short_lists(script).map_or(Answer::Unknown, |script| an_example(script, budget))
}

/// [`positions::short_lists`] of at most 2 items.
fn short_lists(script: &str) -> Option<String> {
    positions::short_lists(script, 2)
}

/// The steps of a proof of `script`, with `budget` of them at most, by the
/// solver without the rewriting it does before it starts: that takes the
/// `if`s of a list changed several times in a row apart, more of them for
/// each change, and a proof that is short without it is not found.
///
/// `models` says how often it may look for a model.
fn solved_directly(script: &str, budget: u32, models: Models) -> Direct {
    solved_in(script, budget, models).0
}

/// [`solved_directly`], with the steps it took also where it found no proof.
fn solved_in(script: &str, budget: u32, models: Models) -> (Direct, u32) {
    // In a context of its own, as in `solve_sums`.
    z3::with_z3_config(&z3::Config::new(), || {
        let solver = z3::Solver::new();
        // With a scope to go back to it reads what it is given as it is.
        solver.push();
        let mut limits = limits_of(budget);
        // Looking for none, or only a few, it takes its steps far sooner, or none any more.
        match models {
            Models::Any => {}
            Models::Few => limits.set_u32("mbqi.max_iterations", 30),
            Models::None => limits.set_bool("mbqi", false),
        }
        if models != Models::Any {
            limits.set_u32("timeout", TIMEOUT_MS / 4);
        }
        if solver.set_params(&limits).is_err() || !load(&solver, script.to_string()) {
            return (Direct::Unknown, 0);
        }
        let before = steps(&solver);
        let result = solver.check();
        let used = steps(&solver).saturating_sub(before);
        let found = match result {
            z3::SatResult::Unsat => Direct::Proved(used),
            _ if models != Models::Any && stopped(&solver) && used < budget => Direct::OutOfTime,
            _ if stopped(&solver) => Direct::OutOfSteps,
            _ => Direct::Unknown,
        };
        (found, used)
    })
}

/// The steps of a proof of `script` that takes few, at most `budget`, by the
/// solver reading each fact at every place it matches at once, also where nothing
/// says yet that the place matters: a proof through the facts of several loops is
/// found so in few steps, or not at all.
fn solved_eagerly(script: &str, budget: u32) -> Option<u32> {
    z3::with_z3_config(&z3::Config::new(), || {
        let solver = z3::Solver::new();
        solver.push();
        let mut limits = limits_of(budget);
        limits.set_bool("mbqi", false);
        limits.set_u32("relevancy", 0);
        if solver.set_params(&limits).is_err() || !load(&solver, script.to_string()) {
            return None;
        }
        let before = steps(&solver);
        let proved = solver.check() == z3::SatResult::Unsat;
        proved.then(|| steps(&solver).saturating_sub(before))
    })
}

/// How often Z3 looks for a model of the rules for all positions, where it finds
/// nothing else to do. It may go on with that without end.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Models {
    Any,
    Few,
    None,
}

/// What `solved_directly` finds.
enum Direct {
    /// A proof, that took so many steps.
    Proved(u32),
    Unknown,
    /// None with all its steps.
    OutOfSteps,
    /// None before its time was up, with steps left.
    OutOfTime,
}

/// Whether the last check of `solver` was stopped: it was out of time, or had taken
/// all its steps, of which Z3 says the same.
fn stopped(solver: &z3::Solver) -> bool {
    (solver.get_reason_unknown()).is_some_and(|why| why == "timeout" || why == "canceled")
}

/// Whether `goal` says of the items at every position of lists that rounds
/// appended to what they are (SPEC.md §7.46.14), or reads how many items two of them
/// have.
fn compares_lists(goal: &str) -> bool {
    let mut counts = names_of(goal).filter(|name| name.starts_with("|appended "));
    match counts.next() {
        Some(one) => counts.any(|other| other != one) || goal.contains("(forall ((|each "),
        None => false,
    }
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
        let named = |tags: &[(String, Vec<String>)], constant: &str, value: &str| {
            let (_, names) = tags.iter().find(|(tag, _)| tag == constant)?;
            names.get(value.trim().parse::<usize>().ok()?).cloned()
        };
        // Which case each that is one of a few is: what is known of it as
        // another case is not shown.
        let mut cases: Vec<(String, String)> = Vec::new();
        // Those that are none: what would be in them is not shown either.
        let mut unset: Vec<String> = Vec::new();
        for (constant, name) in &self.shown {
            let Some(value) = model_value(model, constant) else {
                continue;
            };
            let Some(name) = in_its_case(name, &cases) else {
                continue;
            };
            if (unset.iter()).any(|of| part_of(&name, of)) {
                continue;
            }
            if let (Some(of), "false") = (name.strip_suffix(" is set"), value.trim()) {
                unset.push(of.to_string());
            }
            let name = &name;
            let case = named(&self.case_tags, constant, value);
            if let Some(case) = &case {
                cases.push((name.clone(), case.clone()));
            }
            let sort = self
                .consts
                .list
                .iter()
                .find(|(c, ..)| c == constant)
                .map_or("Int", |(_, _, s)| s);
            let text = self.texts.iter().find(|(_, id)| id.to_string() == value);
            // A function kept in a field is named (SPEC.md §7.50.6).
            let kept = named(&self.kept_tags, constant, value);
            let state = named(&self.state_tags, constant, value).or(case);
            if let Some(state) = state {
                parts.push(ExampleValue {
                    name: name.clone(),
                    value: state,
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
                    Some((text, _)) => entia_check::texts::literal(text),
                    None => format!("\"text {}\"", shown_value(value)),
                },
                _ => shown_value(value),
            };
            // What it is says which case it is.
            if cases.iter().any(|(of, _)| of == name) {
                parts.retain(|p: &ExampleValue| p.name != *name);
            }
            // The same argument of a function may be asked about twice.
            if parts.iter().any(|p| p.name == *name && p.value == value) {
                continue;
            }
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

    fn is_text(&self, constant: &str) -> bool {
        self.text_names.iter().any(|c| c == constant)
    }
}

/// How many values an example shows at most.
const MOST_SHOWN: usize = 6;

/// One function or invariant to prove: its file, the places of its marks,
/// its parameters (name and type), what is assumed, and its expressions.
struct Subject<'p> {
    /// Proved without what the invariants say of the entities and
    /// aggregates it is given (`Unit::relies_on_rules`).
    without_rules: bool,
    /// Only what the functions written in it need is proved: a constant whose run
    /// checked the rest (SPEC.md §7.42.6.2).
    only_written: bool,
    path: &'p str,
    sites: &'p [Span],
    params: Vec<(&'p str, &'p Ty)>,
    requires: &'p [Requires],
    refine_sites: &'p [(usize, usize)],
    body: Body<'p>,
}

impl<'p> Subject<'p> {
    /// The file the place `site` is in.
    fn file(&self, site: usize) -> &'p str {
        match &self.body {
            Body::Action(function) => function.file(site),
            _ => self.path,
        }
    }

    /// The file and the place of `site`, also where that is in a function that is
    /// written in it.
    fn place(&self, program: &'p Proving<'_>, site: usize) -> (&'p str, Span) {
        inside::elsewhere(program, site).unwrap_or_else(|| (self.file(site), self.sites[site]))
    }

    /// `diagnostic`, of the rule `asked` that is false at its site when the body is given
    /// these values, at the part that makes it false (SPEC.md §10.4).
    fn pointed(
        &self,
        program: &Proving<'_>,
        given: &[Given],
        asked: Asked<'_>,
        diagnostic: Diagnostic,
        steps: &mut usize,
    ) -> Diagnostic {
        let body = match self.body {
            Body::Function(k) => decided::Body::Function(&program.functions[k]),
            Body::Command(k) => decided::Body::Function(&program.commands[k]),
            Body::Action(function) => decided::Body::Function(function),
            Body::Expr(expr) | Body::Rule(expr) => decided::Body::Rule {
                expr,
                path: self.path,
                sites: self.sites,
            },
            // It is about no value that is written.
            Body::Agrees { .. } => return diagnostic,
        };
        decided::pointed(program, body, given, asked, diagnostic, steps)
    }

    /// For a place in what the body calls: the outermost one called on the
    /// way there, and where the body calls it.
    fn called(&self, site: usize) -> Option<(&'p str, &'p (String, Span))> {
        let Body::Action(function) = &self.body else {
            return None;
        };
        // An inner one ends before the one around it does.
        let around = function.pasted.iter().rfind(|p| p.sites.contains(&site))?;
        Some((around.via.first()?, &around.called))
    }
}

/// The function `index`, as what is proved of it is read.
fn function_subject<'p>(
    program: &'p Proving<'p>,
    index: usize,
    without_rules: bool,
) -> Subject<'p> {
    let function = &program.functions[index];
    Subject {
        without_rules,
        only_written: false,
        path: &function.path,
        sites: &function.sites,
        // With their refinements (SPEC.md §7.23.5).
        params: (function.params.iter())
            .zip(&function.refined.params)
            .map(|(p, ty)| (p.name.as_str(), ty))
            .collect(),
        requires: &function.requires,
        refine_sites: &function.refined.sites,
        body: Body::Function(index),
    }
}

/// The command `index`, as what is proved of it is read.
fn command_subject<'p>(program: &'p Proving<'p>, index: usize) -> Subject<'p> {
    let command = &program.commands[index];
    Subject {
        without_rules: false,
        only_written: false,
        path: &command.path,
        sites: &command.sites,
        params: (command.params.iter())
            .zip(&command.refined.params)
            .map(|(p, ty)| (p.name.as_str(), ty))
            .collect(),
        requires: &[],
        refine_sites: &command.refined.sites,
        body: Body::Command(index),
    }
}

/// The invariant `invariant` of a value, as what is proved of it is read.
fn invariant_subject<'p>(program: &'p Proving<'p>, invariant: &'p Invariant) -> Subject<'p> {
    Subject {
        without_rules: false,
        only_written: false,
        path: &invariant.path,
        sites: &invariant.sites,
        params: match invariant.refinement {
            true => vec![("value", &program.refinements[invariant.value].base)],
            false => program.values[invariant.value]
                .fields
                .iter()
                .zip(&program.value_fields[invariant.value])
                .enumerate()
                .map(
                    |(k, (f, ty))| match program.boxed.field(invariant.value, k) {
                        true => (f.name.as_str(), Boxed::item_type(ty)),
                        false => (f.name.as_str(), ty),
                    },
                )
                .collect(),
        },
        requires: &[],
        refine_sites: &invariant.refined.sites,
        body: Body::Expr(&invariant.expr),
    }
}

/// The type of the entity or aggregate `owner`.
fn owner_type(program: &Proving<'_>, owner: usize) -> Ty {
    let name = Owner::of(program, owner).name.to_string();
    match owner < program.entities.len() {
        true => Ty::EntityRef(name),
        false => Ty::Aggregate(name),
    }
}

/// The invariants of entities and aggregates, each with the type it is of.
fn own_rules<'p>(program: &'p Proving<'p>) -> Vec<(&'p OwnRule, Ty)> {
    (0..program.entities.len() + program.aggregates.len())
        .flat_map(|owner| {
            let of = Owner::of(program, owner);
            let whole = owner_type(program, owner);
            of.rules().iter().map(move |rule| (rule, whole.clone()))
        })
        .collect()
}

/// The invariant `rule` of an entity or an aggregate of type `whole`.
fn rule_subject<'p>(rule: &'p OwnRule, whole: &'p Ty) -> Subject<'p> {
    Subject {
        without_rules: false,
        only_written: false,
        path: &rule.path,
        sites: &rule.sites,
        params: vec![("", whole)],
        requires: &[],
        refine_sites: &rule.refine_sites,
        body: Body::Rule(&rule.expr),
    }
}

enum Body<'p> {
    /// An invariant of a value.
    Expr(&'p Expr),
    /// An invariant of an aggregate or an entity, on it as parameter 0.
    Rule(&'p Expr),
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

/// Starts reading `subject`: what it is read in, and what holds of its
/// parameters.
fn begun<'p>(
    constants: Constants,
    program: &'p Proving<'p>,
    subject: &Subject<'p>,
    settled: &'p Settled,
) -> (Unit<'p>, Env<'p>, Vec<String>) {
    begun_given(
        contradict::Rules::default(),
        constants,
        program,
        subject,
        settled,
        example::Inputs::Any,
        BTreeMap::new(),
    )
}

/// `begun`, with only the rules that `rules` says.
fn begun_with<'p>(
    rules: contradict::Rules,
    program: &'p Proving<'p>,
    subject: &Subject<'p>,
    settled: &'p Settled,
) -> (Unit<'p>, Env<'p>, Vec<String>) {
    begun_given(
        rules,
        Constants::Read,
        program,
        subject,
        settled,
        example::Inputs::Any,
        BTreeMap::new(),
    )
}

/// `begun_with`, where the parameters have the values that are given, with the
/// texts that those name.
fn begun_given<'p>(
    rules: contradict::Rules,
    constants: Constants,
    program: &'p Proving<'p>,
    subject: &Subject<'p>,
    settled: &'p Settled,
    inputs: example::Inputs,
    texts: BTreeMap<String, usize>,
) -> (Unit<'p>, Env<'p>, Vec<String>) {
    let mut unit = Unit::new(program, subject.refine_sites);
    unit.rules = rules;
    unit.take_constants(constants);
    // A constructor makes something new and changes nothing.
    unit.changes_owner = matches!(subject.body, Body::Action(f) if f.makes().is_none());
    unit.tries = matches!(subject.body, Body::Action(_));
    unit.settled = Some(settled);
    unit.asks_written(subject);
    unit.unknown_entities = subject.without_rules;
    unit.inputs = inputs;
    unit.texts = texts;
    let params: Vec<Sym> = (subject.params.iter())
        .map(|(name, ty)| {
            let any = unit.any(ty, name, true);
            unit.note_given(&any);
            unit.input(ty, any)
        })
        .collect();
    // Values are always valid, and `requires` holds inside the function
    // (SPEC.md §7.19.4).
    let mut assumed = Vec::new();
    let function = match subject.body {
        Body::Expr(_) | Body::Rule(_) | Body::Agrees { .. } => None,
        Body::Function(k) => Some(&program.functions[k]),
        Body::Command(k) => Some(&program.commands[k]),
        Body::Action(function) => Some(function),
    };
    for (k, (param, (_, ty))) in params.iter().zip(&subject.params).enumerate() {
        unit.when_valid(Vec::new(), |unit| match (&subject.body, function) {
            // What an invariant builds is proved without the invariants.
            (Body::Rule(_), _) => unit.valid_parts(param, &mut assumed),
            (_, Some(function)) => unit.valid_param(function, k, param, &mut assumed),
            _ => unit.valid(ty, param, &mut assumed),
        });
    }
    let env = Env {
        params,
        lets: function.map_or(Vec::new(), |f| vec![None; f.let_types.len()]),
        function,
        runs: false,
    };
    (unit, env, assumed)
}

/// Whether `out` has a report of the same mistake at the same place.
fn said_in(said: &Diagnostic, out: &[Diagnostic]) -> bool {
    (out.iter()).any(|o| o.code == said.code && o.file == said.file && o.span == said.span)
}

/// What `Goal::Apart` asks, in the list of what was proved.
const NOT_THE_SAME: &str = "that two aggregates are not the same";

/// What is assumed of what a body is given.
struct Assumed {
    /// What holds of the parameters, and then what `requires` says.
    all: Vec<String>,
    about_parameters: usize,
    /// How many obligations are of `requires` itself: the first ones.
    in_requires: usize,
}

impl Assumed {
    /// Where nothing `requires`.
    fn only(all: Vec<String>) -> Self {
        Assumed {
            about_parameters: all.len(),
            all,
            in_requires: 0,
        }
    }

    fn of_parameters(&self) -> &[String] {
        &self.all[..self.about_parameters]
    }

    /// What is assumed where the obligation `index` is asked: what `requires`
    /// itself builds or calls is proved without it.
    fn at(&self, index: usize) -> &[String] {
        match index < self.in_requires {
            true => self.of_parameters(),
            false => &self.all,
        }
    }
}

impl<'p> Unit<'p> {
    /// What `read` gives, which reads a rule of a block of rules: on its own,
    /// without what the others say (SPEC.md §7.19.9).
    fn in_rule<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let from = self.obligations.len();
        let term = read(self);
        self.in_rules.push(from..self.obligations.len());
        term
    }

    /// Reads the `requires` of `subject`, and asks what it needs itself: first
    /// in every reading of a body, of which `begun` gave `assumed`.
    fn requires(&mut self, env: &Env<'p>, subject: &Subject<'p>, assumed: Vec<String>) -> Assumed {
        let (about_parameters, mut all) = (assumed.len(), assumed);
        for requires in subject.requires {
            all.push(self.in_rule(|unit| unit.rule(env, &requires.expr, Some(&[]))));
        }
        Assumed {
            all,
            about_parameters,
            in_requires: self.obligations.len(),
        }
    }

    /// Reads the body of `subject`, a function, a command or an action, with
    /// what it promises at its end.
    fn body(&mut self, env: &mut Env<'p>, subject: &Subject<'p>) {
        if let Body::Function(k) = subject.body {
            self.stack.push(Entered::whole(k));
        }
        let function = env.function.expect("a body");
        if self.changes_owner {
            self.known.push(env.params[0].clone());
            let new = (env.params.iter().zip(&function.refined.new)).skip(1);
            (self.known).extend(new.filter(|(_, new)| **new).map(|(param, _)| param.clone()));
        }
        let returned = self.block(env, &function.body, Some(&[]));
        if let (Some(returned), Body::Function(_) | Body::Command(_)) = (returned, &subject.body) {
            self.promises(env, returned, &[], false);
        }
    }

    /// Reads all of `subject` after its `requires`, which asked the first
    /// `in_requires` of what is to be proved.
    fn whole(&mut self, env: &mut Env<'p>, subject: &Subject<'p>, in_requires: usize) {
        match subject.body {
            Body::Expr(body) | Body::Rule(body) => {
                self.in_rule(|unit| unit.eval(env, body, Some(&[])));
            }
            Body::Agrees {
                expr,
                site,
                function,
                shape,
            } => {
                let term = self.boolean(env, expr, Some(&[]));
                // The two give the same where both have a meaning: where what the
                // calls need holds.
                let needed: Vec<String> = (self.obligations.drain(in_requires..))
                    .map(|needed| known_where(&needed.path, &needed.term))
                    .collect();
                // What may rest on these may help the rule, which assumes them.
                for stated in &mut self.extra {
                    stated.from = stated.from.min(in_requires);
                }
                for merge in &mut self.merges {
                    merge.from = merge.from.min(in_requires);
                }
                self.obligations.push(Obligation {
                    site,
                    goal: Goal::Agrees {
                        function: function.to_string(),
                        shape: shape.to_string(),
                    },
                    path: needed,
                    term,
                    approximate: self.approximate,
                    aside: false,
                    called_with: None,
                });
            }
            Body::Function(_) | Body::Command(_) | Body::Action(_) => self.body(env, subject),
        }
        if subject.only_written {
            self.leave_own_out();
        }
    }
}

/// A reading in which each call is compared with those of the same function before it
/// (SPEC.md §7.43.5), for what is not proved without that.
struct Compared<'p> {
    unit: Unit<'p>,
    assumed: Assumed,
    /// The names of what the body is given.
    inputs: HashSet<String>,
    /// What was asked about calls that were given the same alone, by its place.
    asked: HashSet<usize>,
}

impl<'p> Compared<'p> {
    /// `unit`, which has read only what the body is given, of which `assumed` holds.
    fn new(mut unit: Unit<'p>, assumed: Assumed) -> Self {
        unit.compares_calls = true;
        let inputs = (unit.consts.list.iter()).map(|(name, ..)| name.clone());
        Compared {
            inputs: inputs.collect(),
            asked: HashSet::new(),
            unit,
            assumed,
        }
    }

    /// All of `subject`.
    fn whole(
        constants: Constants,
        program: &'p Proving<'p>,
        subject: &Subject<'p>,
        settled: &'p Settled,
    ) -> Self {
        let (unit, mut env, assumed) = begun(constants, program, subject, settled);
        let mut read = Compared::new(unit, Assumed::only(Vec::new()));
        read.assumed = read.unit.requires(&env, subject, assumed);
        let in_requires = read.assumed.in_requires;
        read.unit.whole(&mut env, subject, in_requires);
        read
    }

    /// All of `subject`, read once.
    fn read<'c>(
        read: &'c mut Option<Self>,
        program: &'p Proving<'p>,
        subject: &Subject<'p>,
        settled: &'p Settled,
    ) -> &'c mut Self {
        read.get_or_insert_with(|| Self::whole(Constants::Read, program, subject, settled))
    }

    /// The obligation `index` where it is `asked`, one of another reading of the same.
    fn same_asked(&self, index: usize, asked: &Obligation) -> Option<Obligation> {
        (self.unit.obligations.get(index))
            .filter(|o| joins::goal_key(o) == joins::goal_key(asked))
            .cloned()
    }

    /// The proof of `asked`, which is the obligation `index` of another reading of the
    /// same, by that an earlier call was given the same.
    fn alike(&mut self, index: usize, asked: &Obligation) -> Option<(u32, String)> {
        let obligation = self.same_asked(index, asked)?;
        if !self.asked.insert(index) {
            return None;
        }
        let script = self.script(index, &obligation)?;
        self.unit.proved_alike(index, &script)
    }

    /// The proof of `asked`, which is the obligation `index` of another reading of the
    /// same.
    fn again(&mut self, index: usize, asked: &Obligation) -> Option<(u32, String)> {
        let obligation = self.same_asked(index, asked)?;
        (self.alike(index, asked)).or_else(|| self.proved(index, &obligation))
    }

    /// The proof of `obligation`, which is asked after all of this reading.
    fn of(&mut self, obligation: &Obligation) -> Option<(u32, String)> {
        let script = self.script(usize::MAX, obligation)?;
        (self.unit.proved_alike(usize::MAX, &script))
            .or_else(|| self.proved(usize::MAX, obligation))
    }

    /// The script of `obligation` of this reading, at `index`, where it is about what
    /// one of the compared calls gave.
    fn script(&mut self, index: usize, obligation: &Obligation) -> Option<String> {
        if !self.unit.compared_calls || !self.reads_call(&obligation.term) {
            return None;
        }
        // There are many lists to compare here: none of what they have in common is
        // proved first, which could take minutes where the goal is false.
        self.unit.compare_later();
        let merges = std::mem::take(&mut self.unit.merges);
        self.unit.merge_where(merges);
        Some((self.unit).script(index, self.assumed.at(index), obligation))
    }

    /// The proof of `obligation` of this reading, at `index`, with what each compared
    /// call gave.
    fn proved(&mut self, index: usize, obligation: &Obligation) -> Option<(u32, String)> {
        let script = self.script(index, obligation)?;
        let given = [self.assumed.at(index), &obligation.path];
        // Without that it was tried before.
        (self.unit).proved_tied(index, &script, &given)
    }

    /// Whether `term` reads what one of the compared calls gave, itself or in what a
    /// name in it stands for.
    fn reads_call(&self, term: &str) -> bool {
        let unit = &self.unit;
        let mut terms = Vec::new();
        for call in &unit.read_calls {
            if unit.met.contains_key(&call.function) {
                terms_of(&call.result, &mut terms);
            }
        }
        let given: HashSet<&str> = (terms.into_iter().flat_map(names_of))
            .filter(|name| !self.inputs.contains(*name))
            .collect();
        let stated: HashMap<&str, &str> = (unit.extra.iter())
            .filter_map(|fact| {
                let said = fact
                    .said
                    .strip_prefix("(= ")
                    .filter(|s| s.starts_with('|'))?;
                Some((names_of(said).next()?, said))
            })
            .collect();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut left: Vec<&str> = names_of(term).collect();
        while let Some(name) = left.pop() {
            if given.contains(name) {
                return true;
            }
            if seen.insert(name)
                && let Some(said) = stated.get(name)
            {
                left.extend(names_of(said));
            }
        }
        false
    }
}

/// The rule that `goal` asks about, as it is reported.
fn rule_of(goal: &Goal) -> Option<Rule> {
    Some(match goal {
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
        Goal::Needs(need) => need.rule.clone(),
        Goal::Begins(_) | Goal::Ends(_) | Goal::Apart(_) => return None,
    })
}

fn prove_subject(
    program: &Proving<'_>,
    subject: &Subject<'_>,
    settled: &Settled,
    out: &mut Vec<Diagnostic>,
) {
    // The body read with its calls compared, where one is made again.
    let mut compared: Option<Compared<'_>> = None;
    let joins::InRows {
        proved,
        resting,
        all,
    } = match program.again || program.briefly {
        true => joins::InRows::default(),
        false => joins::proved_in_rows(program, subject, settled, &mut compared),
    };
    if let Some(needs) = all {
        follow(program, subject, settled, needs);
        return;
    }
    let (mut unit, mut env, assumed) = begun(Constants::Read, program, subject, settled);
    let assumed = unit.requires(&env, subject, assumed);
    unit.whole(&mut env, subject, assumed.in_requires);
    if let Body::Function(k) = subject.body {
        let name = &program.functions[k].name;
        unit.ends(&env.params, &assumed.all, subject, name, out);
    }

    // What lists loops over the same rounds have in common, from what
    // holds of the parameters (SPEC.md §7.46.9).
    if let (false, Some(span)) = (unit.compares_none(), subject.sites.first()) {
        unit.settle_merges(&|from| assumed.at(from), subject.path, *span);
    }
    // What the body needs, and whether it follows there.
    let mut wanted: BTreeMap<usize, bool> = BTreeMap::new();
    // The calls that keep the invariants.
    let mut keep: HashSet<usize> = HashSet::new();
    // The body run on examples, where one is looked for.
    let mut runs: Option<example::Runs<'_, '_>> = None;
    // What finding the parts that break the rules may still take.
    let mut steps = decided::STEPS;
    // The first obligation that is reported.
    let mut reported = usize::MAX;
    let ended = OnceCell::new();
    let mut answered = Answered::of(subject, program, &unit.obligations);
    for (index, obligation) in unit.obligations.iter().enumerate() {
        if obligation.aside {
            continue;
        }
        let (answer_of, alike) = answered.next(obligation);
        if let Body::Action(function) = subject.body
            && follows_from_call(&unit, function, obligation, &keep)
        {
            if let Goal::Needs(Needs {
                tried: Some(need), ..
            }) = &obligation.goal
            {
                wanted.entry(*need).or_insert(true);
            }
            continue;
        }
        // What an action it calls never has is reported there.
        if let (
            Body::Action(function),
            Goal::Needs(Needs {
                tried: Some(id), ..
            }),
        ) = (&subject.body, &obligation.goal)
            && never_there(function, *id, settled)
        {
            wanted.entry(*id).or_insert(true);
            continue;
        }
        if proved.contains(&joins::goal_key(obligation)) {
            match &obligation.goal {
                Goal::Begins(call) => {
                    keep.insert(*call);
                }
                Goal::Needs(Needs {
                    tried: Some(need), ..
                }) => {
                    wanted.entry(*need).or_insert(true);
                }
                _ => {}
            }
            continue;
        }
        let assumed = assumed.at(index);
        let alone = match &obligation.goal {
            // Too many calls to ask about each, or said already.
            Goal::Apart(Said(said))
                if obligation.term == "true" || said.iter().all(|said| said_in(said, out)) =>
            {
                continue;
            }
            Goal::Apart(_) => unit.alone_script(obligation),
            _ => None,
        };
        let alone = alone.and_then(|script| match solve_lemma(&script, &unit.sums) {
            Answer::Proved(used, proved) if !fragile(used) => Some(proved.unwrap_or(script)),
            _ => None,
        });
        if let Some(script) = alone {
            let (file, at) = subject.place(program, obligation.site);
            certify::record(file, at, NOT_THE_SAME, None, &script);
            continue;
        }
        let script = match (&obligation.goal, &obligation.term[..]) {
            (Goal::Begins(_), "true") => String::new(),
            _ => unit.script(index, assumed, obligation),
        };
        if let Goal::Begins(call) = &obligation.goal {
            let proof = match (script.is_empty(), solve_lemma(&script, &unit.sums)) {
                (true, _) => Some((0, None)),
                (_, Answer::Proved(used, proved)) => Some((used, Some(proved.unwrap_or(script)))),
                (_, Answer::Broken(_)) => None,
                (_, Answer::Unknown) => (unit.prove_focused(&script)).map(|(n, s)| (n, Some(s))),
            };
            if let Some((used, script)) = proof
                && !fragile(used)
            {
                if let Some(script) = script {
                    let (file, at) = subject.place(program, obligation.site);
                    let what = "the invariants where the call begins";
                    certify::record(file, at, what, None, &script);
                }
                keep.insert(*call);
            }
            continue;
        }
        if let Goal::Apart(Said(said)) = &obligation.goal {
            let proof = match solve_lemma(&script, &unit.sums) {
                Answer::Proved(used, proved) if !fragile(used) => {
                    Some(vec![proved.unwrap_or(script)])
                }
                Answer::Broken(_) => None,
                _ => (unit.prove_parts(&script, 2)).map(|(_, scripts)| scripts),
            };
            let Some(scripts) = proof else {
                for said in said.iter() {
                    if !said_in(said, out) {
                        out.push(said.clone());
                        reported = reported.min(index);
                    }
                }
                continue;
            };
            let (file, at) = subject.place(program, obligation.site);
            for script in &scripts {
                certify::record(file, at, NOT_THE_SAME, None, script);
            }
            continue;
        }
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
                "{} gives what the one written for every `{shape}` in the standard library gives",
                function_text(function)
            ),
            Goal::Needs(need) => need.what.clone(),
            Goal::Begins(_) | Goal::Ends(_) | Goal::Apart(_) => unreachable!("read apart"),
        };
        let rule = rule_of(&obligation.goal).expect("read apart");
        let (holds, fails, tried, written) = match &obligation.goal {
            Goal::Needs(need) => (&*need.holds, &*need.fails, need.tried, Some(&need.written)),
            _ => ("holds", "does not hold", None, None),
        };
        let read_before = program.again || program.items != Items::First;
        if read_before && tried.is_none() {
            let settled = settled.lock().expect("no proof panicked");
            if let Some((as_many, said)) = settled.answered.get(&answer_of)
                && *as_many == alike
            {
                if said.iter().any(|d| d.severity == Severity::Error) {
                    reported = reported.min(index);
                }
                out.extend(said.iter().cloned());
                continue;
            }
        }
        let agrees = matches!(obligation.goal, Goal::Agrees { .. });
        let ensures = matches!(obligation.goal, Goal::Ensures { .. });
        let (file, span) = subject.place(program, obligation.site);
        // Where some facts are about loops the goal does not read, a
        // proof is first looked for quickly (a tenth of the budget) with
        // every fact, then with only the facts about what the goal reads:
        // a solver given every fact may spend its whole budget on what the
        // proof does not need (SPEC.md §7.46.9).
        // What is read of the body may be less than what a run makes: an example
        // is shown when a run breaks the rule too (SPEC.md §7.46.15).
        let run_on = !unit.reads_all(obligation, &script);
        if program.briefly && tried.is_none() {
            match solve_near(&script, &unit.sums, BUDGET / 25) {
                Answer::Proved(used, proved) if !fragile(used) => {
                    let proved = proved.unwrap_or(script);
                    certify::record(file, span, &what, Some(&rule), &proved);
                }
                _ => out.push(
                    Diagnostic::new(Code::CannotProve, file, span, what).with_rule(rule, vec![]),
                ),
            }
            continue;
        }
        // No proof is looked for of what is tried where there plainly is none.
        if let Some(need) = tried
            && unit.is_open(obligation, &script)
        {
            wanted.insert(need, false);
            continue;
        }
        let plain = (unit.repeats(&obligation.term))
            .then(|| Compared::read(&mut compared, program, subject, settled))
            .and_then(|compared| compared.alike(index, obligation))
            .or_else(|| unit.proved_first(index, &script, &[assumed, &obligation.path]));
        // It may be that what those calls give is needed: that is tried first.
        if plain.is_none() && program.items == Items::First && READ_ALONE.get() {
            LEFT.set(true);
            return;
        }
        let parts = run_on
            || unit.focused(&script, 0).is_some()
            || unit.focused(&script, usize::MAX).is_some();
        let quick = match plain {
            None if parts => match solve_lemma(&script, &unit.sums) {
                Answer::Proved(used, proved) => Some((used, proved.unwrap_or(script.clone()))),
                _ => None,
            },
            plain => plain,
        };
        // One of short lists is found in a moment, where the solver may look for a
        // proof as long as it may.
        let short = match quick {
            None if run_on || tried.is_some() || unit.goes_on_reading() => {
                let runs = &mut runs;
                let runs =
                    runs.get_or_insert_with(|| example::Runs::of(program, subject, settled, &unit));
                let sizes = match run_on || tried.is_some() {
                    true => example::SHORT.len(),
                    false => example::SHORTEST,
                };
                runs.short(obligation, sizes)
            }
            _ => None,
        };
        let early = match quick {
            Some(quick) => Some(Some(quick)),
            None if parts && short.is_none() => Some(unit.prove_focused(&script)),
            None => None,
        };
        // Of what is tried only whether it is proved is asked.
        let ask = match tried {
            Some(_) => solve_proof,
            None => solve_sums,
        };
        let answer = match early {
            Some(Some((used, proved))) if !fragile(used) => {
                certify::record(file, span, &what, Some(&rule), &proved);
                Answer::Proved(used, None)
            }
            _ if let Some(found) = short => Answer::Broken(found.model),
            _ => match ask(&script, &unit.sums) {
                Answer::Broken(_) if run_on => (runs.as_ref())
                    .and_then(|runs| runs.of_solver(&unit.sums, &script, obligation))
                    .map_or(Answer::Unknown, |found| Answer::Broken(found.model)),
                // Not known with every fact: each part of the goal on its own,
                // with the facts about what it reads (SPEC.md §7.46.9); those
                // with only the facts it reads were tried above when `early`.
                Answer::Unknown => match unit.prove_parts_after(&script, 2, early.clone()) {
                    Some((used, scripts)) => {
                        for script in &scripts {
                            certify::record(file, span, &what, Some(&rule), script);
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
                            certify::record(file, span, &what, Some(&rule), script);
                        }
                        Answer::Proved(parts, None)
                    }
                    _ => {
                        let script = proved.unwrap_or_else(|| script.clone());
                        certify::record(file, span, &what, Some(&rule), &script);
                        Answer::Proved(used, None)
                    }
                },
                Answer::Broken(model) => match tried {
                    Some(_) => Answer::Broken(model),
                    None => {
                        unit.that_ends(&ended, (index, assumed, obligation), Answer::Broken(model))
                    }
                },
            },
        };
        // The same function on equal values gives the same (SPEC.md §7.43.5).
        let answer = match answer {
            Answer::Unknown if unit.calls_again() => {
                match Compared::read(&mut compared, program, subject, settled)
                    .again(index, obligation)
                {
                    Some((used, script)) => {
                        certify::record(file, span, &what, Some(&rule), &script);
                        Answer::Proved(used, None)
                    }
                    None => Answer::Unknown,
                }
            }
            answer => answer,
        };
        if let Some(need) = tried {
            let proved = matches!(answer, Answer::Proved(used, _) if !fragile(used));
            let known = wanted.entry(need).or_insert(true);
            *known &= proved;
            continue;
        }
        // Something needed that no example breaks may still be known to be
        // false on every run (SPEC.md §7.15.1).
        let never = match &answer {
            Answer::Proved(..) => false,
            Answer::Broken(_) => false,
            _ if written.is_none() => false,
            _ => {
                let mut opposite = obligation.clone();
                opposite.term = format!("(not {})", obligation.term);
                let script = unit.script(index, assumed, &opposite);
                matches!(solve_proof(&script, &unit.sums), Answer::Proved(..))
            }
        };
        // What another rule says is no help to this one.
        let of_a_rule = unit.in_rules.iter().any(|asked| asked.contains(&index));
        let alone = match of_a_rule {
            true => {
                "; a rule is read without the others beside it: say in this one when it \
                 applies, as in `... implies ...`"
            }
            false => "",
        };
        let broken = |example: &str| match example.is_empty() {
            true => format!("{what} {fails} here{alone}"),
            false => format!("{what} {fails} here when {example}{alone}"),
        };
        let before = out.len();
        // What rests on what is reported is asked again with that.
        let mut open = matches!(answer, Answer::Unknown) && !never;
        match answer {
            Answer::Proved(used, _) => {
                if fragile(used) {
                    open = true;
                    out.push(fragile_warning(file, span, used, rule));
                }
            }
            _ if never => {
                let mut diagnostic = Diagnostic::new(Code::RuleBroken, file, span, broken(""));
                if let Some((path, at, said)) = written {
                    diagnostic = diagnostic.with_related(path, *at, *said);
                }
                // Any run that comes to it breaks it.
                let types: Vec<Ty> = subject.params.iter().map(|(_, ty)| (*ty).clone()).collect();
                let script = unit.comes_there(index, assumed, &obligation.path);
                let asked = Asked {
                    site: obligation.site,
                    of_call: false,
                    rule: &rule,
                    kept: None,
                };
                diagnostic = match (unit.inside(obligation, (&script, "")))
                    .filter(inside::Inside::is_written)
                {
                    Some(inside) => inside.pointed(program, asked, diagnostic, &mut steps),
                    None => {
                        let given = unit.values((&script, ""), &types, &env.params);
                        subject.pointed(program, &given, asked, diagnostic, &mut steps)
                    }
                };
                out.push(diagnostic.with_rule(rule, Vec::new()));
            }
            Answer::Broken(model) => {
                let mut values = unit.example(&model);
                let inside = unit.inside(obligation, (&script, &model));
                if let Some(inside) = &inside {
                    inside.shown(program, &mut values);
                }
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
                    (false, _) => broken(&example),
                };
                let mut diagnostic = Diagnostic::new(Code::RuleBroken, file, span, message);
                if !example.is_empty() {
                    diagnostic = diagnostic.with_found(example);
                }
                if let Some((path, at, said)) = written {
                    diagnostic = diagnostic.with_related(path, *at, *said);
                }
                let types: Vec<Ty> = subject.params.iter().map(|(_, ty)| (*ty).clone()).collect();
                let asked = Asked {
                    site: obligation.site,
                    of_call: false,
                    rule: &rule,
                    kept: None,
                };
                diagnostic = match inside.filter(inside::Inside::is_written) {
                    Some(inside) => inside.pointed(program, asked, diagnostic, &mut steps),
                    None => {
                        let given = unit.values((&script, &model), &types, &env.params);
                        subject.pointed(program, &given, asked, diagnostic, &mut steps)
                    }
                };
                out.push(diagnostic.with_rule(rule, values));
            }
            // It holds where the `invariants` do that are reported.
            _ if resting.contains(&joins::goal_key(obligation)) => {}
            Answer::Unknown if agrees => out.push(
                Diagnostic::new(
                    Code::CannotProve,
                    file,
                    span,
                    format!(
                        "cannot prove that {what}; an operator that is also written once \
                         for a shape must give the same"
                    ),
                )
                .with_rule(rule, Vec::new()),
            ),
            Answer::Unknown if ensures => out.push(
                Diagnostic::new(
                    Code::CannotProve,
                    file,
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
            Answer::Unknown => {
                if obligation.called_with.is_some() {
                    lambdas_open(&unit, program, subject);
                }
                let mut diagnostic = Diagnostic::new(
                    Code::CannotProve,
                    file,
                    span,
                    match subject.body {
                        // A command has no `requires` (SPEC.md §7.52.2).
                        Body::Command(_) => format!(
                            "cannot prove that {what} {holds} here; test it before this, or state \
                             what makes it true in the `ensures` of a function or command it \
                             calls, in an invariant of a value it reads, or in the `invariants` \
                             of a loop before it"
                        ),
                        _ if of_a_rule => format!("cannot prove that {what} {holds} here{alone}"),
                        _ => format!(
                            "cannot prove that {what} {holds} here; state what makes it true in a \
                             `requires`, in an invariant of a value it reads, or in the \
                             `invariants` of a loop before it"
                        ),
                    },
                )
                .with_rule(rule, Vec::new());
                if let Some((path, at, said)) = written {
                    diagnostic = diagnostic.with_related(path, *at, *said);
                }
                out.push(diagnostic);
            }
        }
        if out[before..].iter().any(|d| d.severity == Severity::Error) {
            reported = reported.min(index);
        }
        if let Some((called, (path, at))) = subject.called(obligation.site) {
            for d in &mut out[before..] {
                let part = (std::mem::replace(&mut d.file, path.clone()), d.span);
                d.span = *at;
                let there = d.asked_at.get_or_insert_with(|| part.clone()).clone();
                // What breaks it is in what is called, or was done before the call.
                let (there, before) = match part.0 == there.0 {
                    true => (part, None),
                    false => (there, Some(part)),
                };
                d.message = format!("in `{called}`, called here: {}", d.message);
                *d = d.clone().with_related(&there.0, there.1, THERE);
                if let Some((file, at)) = before {
                    *d = d.clone().with_related(&file, at, decided::TOGETHER);
                }
            }
        }
        if !open && !program.again {
            let mut settled = settled.lock().expect("no proof panicked");
            let said = out[before..].to_vec();
            settled.answered.insert(answer_of, (alike, said));
        }
    }
    // What is not asked where it is written is reported as it was of any values.
    if let Some(written) = &unit.written {
        let before = out.len();
        out.extend(written.left_out(program, subject));
        if out.len() > before {
            lambdas_open(&unit, program, subject);
        }
    }
    // What it leaves to its callers, and no call can give it.
    let open = (wanted.iter()).filter_map(|(id, proved)| (!proved).then_some(*id));
    for never in contradict::never_given(program, subject, settled, &open.collect(), reported) {
        out.push(never.diagnostic);
        for id in never.needs {
            wanted.insert(id, true);
            if let Body::Action(function) = subject.body {
                let place = place_of(function, need_of(function, id).expect("one of its own"));
                let mut settled = settled.lock().expect("no proof panicked");
                settled.never.insert((function.path.clone(), place));
            }
        }
    }
    let proved = wanted.into_iter().filter(|(_, proved)| *proved);
    follow(program, subject, settled, proved.map(|(id, _)| id));
}

/// Says that what a lambda in `subject` needs is not proved there, as `unit` read it.
fn lambdas_open(unit: &Unit<'_>, program: &Proving<'_>, subject: &Subject<'_>) {
    let written = unit.written.as_ref().expect("it asks");
    LAMBDAS_OPEN.with_borrow_mut(|open| open.extend(written.all_asked(program, subject)));
}

/// The need of `function` with this `need_id`.
fn need_of(function: &Function, id: usize) -> Option<&Need> {
    let mut needs = Vec::new();
    checks_in(&function.body, &mut needs);
    needs.into_iter().find(|need| need_id(need) == id)
}

/// Whether the need `id` of the action `function` is written in one it calls,
/// where it is reported that it never holds.
fn never_there(function: &Function, id: usize, settled: &Settled) -> bool {
    let settled = settled.lock().expect("no proof panicked");
    !settled.never.is_empty()
        && need_of(function, id).is_some_and(|need| {
            let place = place_of(function, need);
            (function.pasted.iter())
                .filter(|p| p.sites.contains(&need.site))
                .any(|p| settled.never.contains(&(p.path.clone(), place.clone())))
        })
}

/// `needs`, by their `need_id`, are proved in the body of `subject`.
fn follow(
    program: &Proving<'_>,
    subject: &Subject<'_>,
    settled: &Settled,
    needs: impl IntoIterator<Item = usize>,
) {
    let mut settled = settled.lock().expect("no proof panicked");
    settled.needs.extend(needs);
    if let Body::Action(function) = subject.body {
        let unit = Unit::new(program, &[]);
        let mut needs = Vec::new();
        checks_in(&function.body, &mut needs);
        for need in needs {
            let follows = unit.is_in(&settled.needs, need);
            let place = (function.path.clone(), place_of(function, need));
            *settled.places.entry(place).or_insert(true) &= follows;
        }
    }
}

/// Whether `obligation`, of the action `function`, is part of a call where the
/// invariants hold as it begins (`keep`): then it is what is proved of the
/// called action on its own (SPEC.md §7.13.5). What that one needs of its
/// callers is not.
fn follows_from_call(
    unit: &Unit<'_>,
    function: &Function,
    obligation: &Obligation,
    keep: &HashSet<usize>,
) -> bool {
    let kept = |call: Option<usize>| call.is_some_and(|call| keep.contains(&call));
    if let Goal::Needs(Needs { after, .. }) = &obligation.goal
        && kept(*after)
    {
        return true;
    }
    let mut around =
        (function.pasted.iter()).filter(|p| p.sites.contains(&obligation.site) && kept(p.call));
    let Goal::Needs(Needs {
        tried: Some(id), ..
    }) = &obligation.goal
    else {
        return around.next().is_some();
    };
    let Some((settled, need)) = unit.settled.zip(need_of(function, *id)) else {
        return false;
    };
    let place = place_of(function, need);
    let settled = settled.lock().expect("no proof panicked");
    around.any(|p| settled.places.get(&(p.path.clone(), place.clone())) == Some(&true))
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
struct Job<'p> {
    /// What it reads.
    reads: Reads<'p>,
    run: Run<'p>,
}

impl<'p> Job<'p> {
    fn new(reads: Reads<'p>, run: impl Fn(&mut Vec<Diagnostic>) + Send + Sync + 'p) -> Self {
        Job {
            reads,
            run: Box::new(run),
        }
    }
}

type Run<'p> = Box<dyn Fn(&mut Vec<Diagnostic>) + Send + Sync + 'p>;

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
    let given = program;
    let whole = &*boxed::boxed(given);
    let settled = Settled::default();
    let failing = failing::AllFound::default();
    let (program, mut proved) = match part {
        Part::Only(_) => (Proving::of(whole), Vec::new()),
        _ => guess::with_kept_rounds(Proving::of(whole)),
    };
    let lambdas = program.lambdas.clone();
    let groups = inside::made(&program, part);
    let made: BTreeSet<usize> = groups.iter().flatten().copied().collect();
    let constants = match part {
        Part::Except(skip) => skip,
        _ => &[],
    };
    // In a turn of its own: what is found here changes no proof.
    let failing_jobs = failing_jobs(&program, part, &failing);
    let rest = Which::But(&made);
    let rest: usize = (proofs(&program, part, &settled, rest, None)
        .iter()
        .map(Vec::len))
    .sum();
    let total = made.len() + rest + failing_jobs.len();
    progress(Progress { done: 0, total });
    let done = std::sync::atomic::AtomicUsize::new(0);
    let one_more = || {
        let done = done.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
        progress(Progress { done, total });
    };
    let mut passes = Passes {
        whole,
        part,
        settled: &settled,
        one_more: &one_more,
        program: program.asking(&lambdas),
        in_rounds: None,
        only: None,
        proved: Vec::new(),
    };
    let mut outcomes: Vec<Vec<Outcome>> = Vec::new();
    let mut out = Vec::new();
    // What is written where it is given first, and what is not soon proved of it for
    // whatever it may be given there (SPEC.md §7.46.25). Most that is so for anything is
    // proved in few steps, and a long search for what is not would find nothing.
    let mut lambdas = lambdas;
    for group in &groups {
        let mut of_group = passes.prove_briefly(Which::Only(group), &lambdas);
        let of_each = of_group.iter_mut().flatten();
        lambdas = Arc::new(lambdas.with_open(group.iter().copied().zip(of_each)));
        outcomes.extend(of_group);
    }
    let mut of_bodies = passes.prove(Which::But(&made), &lambdas);
    if !lambdas.all_proved() {
        let as_written = inside::as_written(given);
        let as_written = &*boxed::boxed(&as_written);
        let mut moved = Arc::new(lambdas.moved_to(as_written));
        let writes = moved.written_by(as_written, constants);
        let mut of_constants = Passes {
            whole: as_written,
            part: Part::Only(&[]),
            settled: &settled,
            one_more: &|| {},
            program: Proving::of(as_written),
            in_rounds: None,
            only: None,
            proved: Vec::new(),
        };
        let mut constants = of_constants.prove(Which::Written(&writes), &moved);
        // What is not proved where it is written may be so for anything, with a longer search.
        let mut open = moved.written_nowhere(as_written);
        for outcome in of_bodies.iter().chain(&constants).flatten() {
            open.extend(&outcome.lambdas);
        }
        if !open.is_empty() {
            let open = lambdas.with_written(whole, open);
            let before = lambdas.clone();
            for group in &groups {
                let group: BTreeSet<usize> = group.intersection(&open).copied().collect();
                let mut of_group = passes.prove(Which::Only(&group), &lambdas);
                let of_each = of_group.iter_mut().flatten();
                lambdas = Arc::new(lambdas.with_open(group.iter().copied().zip(of_each)));
                outcomes.extend(of_group);
            }
            lambdas.keep_same(&before, whole, &mut of_bodies);
            lambdas.keep_same(&before, whole, &mut constants);
            passes.prove_with_lambdas(Which::But(&made), &lambdas, &mut of_bodies);
            moved = Arc::new(lambdas.moved_to(as_written));
            of_constants.prove_with_lambdas(Which::Written(&writes), &moved, &mut constants);
        }
        outcomes.extend(constants);
        proved.extend(of_constants.proved);
        out.extend(moved.reported(moved.written_nowhere(as_written)).cloned());
    }
    outcomes.extend(of_bodies);
    proved.extend(passes.proved);
    let runs: Vec<&Run<'_>> = failing_jobs.iter().collect();
    outcomes.push(in_parallel(&runs, &one_more));
    drop(failing_jobs);
    for outcome in outcomes.into_iter().flatten() {
        out.extend(outcome.diagnostics);
        proved.extend(outcome.proved);
    }
    out.extend(failing.diagnostics());
    said_there(&mut out);
    (finished(out), proved)
}

/// Which of the functions are proved.
#[derive(Clone, Copy)]
enum Which<'p> {
    /// Only these, and nothing else.
    Only(&'p BTreeSet<usize>),
    /// All but these, and the rest of the program.
    But(&'p BTreeSet<usize>),
    /// Of these only what the functions written in them need, and nothing else.
    Written(&'p BTreeSet<usize>),
}

/// The ways the proofs of a program are tried, one after the other.
struct Passes<'a, 's> {
    whole: &'a Program,
    part: Part<'s>,
    settled: &'s Settled,
    one_more: &'s (dyn Fn() + Sync),
    program: Proving<'a>,
    /// With calls read for what they give, once it is wanted.
    in_rounds: Option<Proving<'a>>,
    /// Only these of the proofs, each by its turn and its place in it.
    only: Option<HashSet<(usize, usize)>>,
    proved: Vec<certify::Proved>,
}

impl<'a> Passes<'a, '_> {
    /// What of `which` is proved in few steps.
    fn prove_briefly(&self, which: Which<'_>, lambdas: &Arc<inside::Lambdas>) -> Vec<Vec<Outcome>> {
        let mut program = self.program.asking(lambdas);
        program.briefly = true;
        (proofs(&program, self.part, self.settled, which, None).iter())
            .map(|jobs| {
                let runs: Vec<&Run<'_>> = jobs.iter().map(|job| &job.run).collect();
                in_parallel(&runs, self.one_more)
            })
            .collect()
    }

    /// Proves again those of `outcomes`, which are of `which`, where what a lambda needs is
    /// not proved, now that `lambdas` were proved by themselves.
    fn prove_with_lambdas(
        &mut self,
        which: Which<'_>,
        lambdas: &Arc<inside::Lambdas>,
        outcomes: &mut [Vec<Outcome>],
    ) {
        let mut places = Vec::new();
        for (turn, of_turn) in outcomes.iter().enumerate() {
            let open = of_turn.iter().enumerate();
            let open = open.filter(|(_, outcome)| !outcome.lambdas.is_empty());
            places.extend(open.map(|(k, _)| (turn, k)));
        }
        if places.is_empty() {
            return;
        }
        self.only = Some(places.iter().copied().collect());
        let again = self.prove(which, lambdas);
        self.only = None;
        for ((turn, k), again) in places.into_iter().zip(again.into_iter().flatten()) {
            outcomes[turn][k] = again;
        }
    }

    /// Proves `which`, in turns, where those of `lambdas` that are not proved are asked
    /// where they are given.
    fn prove(&mut self, which: Which<'_>, lambdas: &Arc<inside::Lambdas>) -> Vec<Vec<Outcome>> {
        let (part, settled) = (self.part, self.settled);
        let program = self.program.asking(lambdas);
        let by_calls = program.reading(Items::ByCalls);
        let only = self.only.clone();
        let only = only.as_ref();
        let turns = proofs(&program, part, settled, which, only);
        let mut in_rounds: Option<Proving<'_>> = None;
        let mut outcomes: Vec<Vec<Outcome>> = Vec::new();
        for (turn, jobs) in turns.iter().enumerate() {
            let runs: Vec<&Run<'_>> = jobs.iter().map(|job| &job.run).collect();
            let mut outcomes_here = in_parallel(&runs, self.one_more);
            // Before the next turn, which goes by what was proved in this one.
            let left: Vec<bool> = outcomes_here.iter().map(|outcome| outcome.left).collect();
            if outcomes_here.iter().any(Outcome::wants_more) {
                let with_more = in_rounds.get_or_insert_with(|| self.in_rounds().asking(lambdas));
                let again = proofs(with_more, part, settled, which, only);
                prove_again(&again[turn], &mut outcomes_here, |_, o| o.wants_more());
            }
            if (outcomes_here.iter().zip(&left)).any(|(o, left)| *left && o.open() > 0) {
                let again = proofs(&by_calls, part, settled, which, only);
                prove_again(&again[turn], &mut outcomes_here, |k, o| {
                    left[k] && o.open() > 0
                });
            }
            outcomes.push(outcomes_here);
        }
        // What is left is tried with what the rounds of the loops may keep guessed.
        let mut guessed =
            self.with_guesses(&by_calls, which, &turns, &mut outcomes, |o| o.open() > 0);
        if let Some(program) = &in_rounds {
            let wanted = Outcome::wants_more;
            let more = self.with_guesses(program, which, &turns, &mut outcomes, wanted);
            if let Some((_, more_proved)) = &mut guessed
                && let Some((program, more)) = more
            {
                more_proved.extend(more);
                guessed = guessed.map(|(_, proved)| (program, proved));
            }
        }
        if let Some((program, more)) = guessed {
            for (jobs, outcomes) in turns.iter().zip(&mut outcomes) {
                for (job, outcome) in jobs.iter().zip(outcomes) {
                    missing::said(&program, &job.reads, &mut outcome.diagnostics);
                }
            }
            self.proved.extend(more);
        }
        outcomes
    }

    /// [`Self::in_rounds`], made when it is first asked for.
    fn in_rounds(&mut self) -> &Proving<'a> {
        let (whole, part) = (self.whole, self.part);
        let more = &mut self.proved;
        self.in_rounds.get_or_insert_with(|| {
            let program = Proving::of(whole).reading(Items::InRounds);
            match part {
                Part::Only(_) => program,
                _ => {
                    let (program, proved) = guess::with_kept_rounds(program);
                    more.extend(proved);
                    program
                }
            }
        })
    }

    /// Proves again which of `outcomes`, those of `turns`, are `wanted`, with what the
    /// rounds of the loops that they read may keep guessed (SPEC.md §7.46.16): only once they
    /// were not proved without, so that a program that is takes no longer. `program` with
    /// what is guessed, and what was proved of it; `None` where nothing is wanted.
    fn with_guesses<'b>(
        &self,
        program: &Proving<'b>,
        which: Which<'_>,
        turns: &[Vec<Job<'_>>],
        outcomes: &mut [Vec<Outcome>],
        wanted: impl Fn(&Outcome) -> bool,
    ) -> Option<(Proving<'b>, Vec<certify::Proved>)> {
        let mut places: Vec<(usize, usize)> = Vec::new();
        let mut reads: Vec<Reads<'_>> = Vec::new();
        for (turn, (jobs, outcomes)) in turns.iter().zip(&*outcomes).enumerate() {
            for (k, (job, outcome)) in jobs.iter().zip(outcomes).enumerate() {
                if wanted(outcome) {
                    places.push((turn, k));
                    reads.push(job.reads.clone());
                }
            }
        }
        if reads.is_empty() {
            return None;
        }
        let (program, helps, proved) = guess::guessed(program, &reads);
        let helped: HashSet<(usize, usize)> = (places.into_iter().zip(helps))
            .filter_map(|(place, helps)| helps.then_some(place))
            .collect();
        if !helped.is_empty() {
            let again = proofs(&program, self.part, self.settled, which, self.only.as_ref());
            for (turn, (jobs, outcomes)) in again.iter().zip(outcomes).enumerate() {
                prove_again(jobs, outcomes, |k, _| helped.contains(&(turn, k)));
            }
        }
        Some((program, proved))
    }
}

thread_local! {
    /// Whether the proof on this thread read a call by its arguments alone that can be
    /// read for what it gives ([`Unit::every_item`]).
    static READ_ALONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };

    /// Whether it was left for that ([`Items::First`]).
    static LEFT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };

    /// The lambdas that it asked, where what one of them needs is not proved.
    static LAMBDAS_OPEN: std::cell::RefCell<BTreeSet<usize>> =
        const { std::cell::RefCell::new(BTreeSet::new()) };
}

/// What a proof says and what it proved.
struct Outcome {
    diagnostics: Vec<Diagnostic>,
    proved: Vec<certify::Proved>,
    /// Whether it may be proved with calls read for what they give (`READ_ALONE`).
    read_alone: bool,
    /// Whether it ended before all was tried (`LEFT`).
    left: bool,
    /// The lambdas that may have to be proved by themselves (`LAMBDAS_OPEN`).
    lambdas: BTreeSet<usize>,
}

impl Outcome {
    /// Whether what calls give may help.
    fn wants_more(&self) -> bool {
        self.read_alone && (self.left || self.open() > 0)
    }

    /// Takes `again`, another proof of the same, where less is not proved.
    fn or(&mut self, again: Outcome) {
        if self.left || again.open() < self.open() {
            let first = std::mem::replace(self, again);
            self.proved.extend(first.proved);
            self.read_alone |= first.read_alone;
        }
    }

    /// How much is not proved.
    fn open(&self) -> usize {
        // Also that two names do not hold the same aggregate, which is only refused where
        // it is not proved.
        let codes = [Code::CannotProve.id(), Code::OutOfDate.id()];
        let open = |d: &&Diagnostic| codes.contains(&d.code);
        self.diagnostics.iter().filter(open).count()
    }
}

/// Runs the `jobs` whose `outcomes` are `wanted`, and keeps what says that less is not
/// proved.
fn prove_again(
    jobs: &[Job<'_>],
    outcomes: &mut [Outcome],
    wanted: impl Fn(usize, &Outcome) -> bool,
) {
    let wanted: Vec<usize> = (0..jobs.len())
        .filter(|k| wanted(*k, &outcomes[*k]))
        .collect();
    let runs: Vec<&Run<'_>> = wanted.iter().map(|k| &jobs[*k].run).collect();
    for (k, again) in wanted.into_iter().zip(in_parallel(&runs, &|| {})) {
        outcomes[k].or(again);
    }
}

/// The proofs of what `part` names, those of each turn after those of the turns
/// before it.
fn proofs<'p>(
    program: &'p Proving<'p>,
    part: Part<'p>,
    settled: &'p Settled,
    which: Which<'p>,
    only: Option<&HashSet<(usize, usize)>>,
) -> Vec<Vec<Job<'p>>> {
    let mut turns = match which {
        Which::Only(_) | Which::Written(_) => Vec::new(),
        Which::But(_) => body_jobs(program, part, settled),
    };
    turns.push(jobs(program, part, settled, which));
    if let Some(only) = only {
        for (turn, jobs) in turns.iter_mut().enumerate() {
            let mut k = 0..;
            jobs.retain(|_| only.contains(&(turn, k.next().expect("endless"))));
        }
    }
    turns
}

/// What each of `jobs` gives, in their order; `done` after each.
fn in_parallel(jobs: &[&Run<'_>], done: &(dyn Fn() + Sync)) -> Vec<Outcome> {
    let total = jobs.len();
    let next = std::sync::atomic::AtomicUsize::new(0);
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
            READ_ALONE.set(false);
            LEFT.set(false);
            LAMBDAS_OPEN.take();
            let (diagnostics, proved) = certify::collect(run);
            let outcome = Outcome {
                diagnostics,
                proved,
                read_alone: READ_ALONE.get(),
                left: LEFT.get(),
                lambdas: LAMBDAS_OPEN.take(),
            };
            results.lock().expect("no proof panicked")[k] = Some(outcome);
            done();
        }
    };
    std::thread::scope(|scope| {
        let running: Vec<_> = (0..workers.max(1))
            .map(|_| {
                std::thread::Builder::new()
                    // Proofs go deep: nested terms, the solver's own
                    // recursion, and calls as deep as a run may nest them
                    // (SPEC.md §7.62.3).
                    .stack_size(256 * 1024 * 1024)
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
    let results = results.into_inner().expect("no proof panicked");
    (results.into_iter())
        .map(|outcome| outcome.expect("every proof ran"))
        .collect()
}

/// The proofs of the bodies of constructors, actions and deletions (SPEC.md
/// §7.12.11): before those of the commands that call them, which prove what
/// does not follow there. The constructors of each group, then the rest,
/// after those they call: what was proved in one is not asked again.
fn body_jobs<'p>(
    program: &'p Proving<'p>,
    part: Part<'p>,
    settled: &'p Settled,
) -> Vec<Vec<Job<'p>>> {
    if let Part::Only(_) = part {
        return Vec::new();
    }
    let mut bodies: Vec<Vec<&Function>> = entia_check::needs::called_first(&program.functions)
        .into_iter()
        .map(|group| group.into_iter().map(|k| &program.functions[k]).collect())
        .collect();
    // An action after those it calls, as what follows there is not asked again
    // where it is called (`follows_from_call`).
    let mut changed: BTreeMap<usize, Vec<&Function>> = BTreeMap::new();
    for f in (program.bodies.iter()).flat_map(|b| b.actions.iter().chain(&b.deletions)) {
        let height = f.pasted.iter().map(|p| p.via.len()).max().unwrap_or(0);
        changed.entry(height).or_default().push(f);
    }
    bodies.extend(changed.into_values());
    let prove = |function: &'p Function| -> Job<'p> {
        Job::new(Reads::body(function), move |out| {
            prove_subject(program, &action_subject(function), settled, out);
        })
    };
    (bodies.into_iter())
        .map(|group| group.into_iter().map(prove).collect())
        .collect()
}

/// The body of an action, a constructor or a deletion.
fn action_subject(function: &Function) -> Subject<'_> {
    Subject {
        without_rules: false,
        only_written: false,
        path: &function.path,
        sites: &function.sites,
        params: (function.params.iter())
            .zip(&function.refined.params)
            .map(|(p, ty)| (p.name.as_str(), ty))
            .collect(),
        requires: &[],
        refine_sites: &function.refined.sites,
        body: Body::Action(function),
    }
}

/// The proofs of the obligations `part` names, one per declaration, in
/// the order they were always proved in.
fn jobs<'p>(
    program: &'p Proving<'p>,
    part: Part<'p>,
    settled: &'p Settled,
    which: Which<'p>,
) -> Vec<Job<'p>> {
    let mut jobs: Vec<Job<'p>> = Vec::new();
    let mut add = |job: Job<'p>| jobs.push(job);
    for index in 0..program.functions.len() {
        let only_written = matches!(which, Which::Written(_));
        let wanted = match (which, part) {
            (Which::Only(only) | Which::Written(only), _) => only.contains(&index),
            (Which::But(made), _) if made.contains(&index) => false,
            (_, Part::All) => true,
            (_, Part::Except(skip)) => !skip.contains(&index),
            (_, Part::Only(only)) => only.contains(&index),
        };
        // The bodies of constructors are proved with those of actions.
        if !wanted || program.functions[index].role != Role::Plain {
            continue;
        }
        add(Job::new(
            Reads::body(&program.functions[index]),
            move |out| {
                let subject = Subject {
                    only_written,
                    ..function_subject(program, index, false)
                };
                let before = out.len();
                prove_subject(program, &subject, settled, out);
                at_what_was_given(program, &program.functions[index], &mut out[before..]);
            },
        ));
    }
    if matches!(part, Part::Only(_)) || !matches!(which, Which::But(_)) {
        return jobs;
    }
    // The commands: their parameters and answers are valid
    // (SPEC.md §7.26.4).
    for (index, command) in program.commands.iter().enumerate() {
        add(Job::new(Reads::body(command), move |out| {
            let subject = command_subject(program, index);
            prove_subject(program, &subject, settled, out);
        }));
    }
    for invariant in &program.invariants {
        add(Job::new(Reads::rule(&invariant.expr), move |out| {
            let subject = invariant_subject(program, invariant);
            prove_subject(program, &subject, settled, out);
        }));
    }
    // The invariants of aggregates and entities (SPEC.md §7.44, §7.45):
    // what their own expressions build and call, then that every
    // constructor and every change action keeps them.
    for (rule, whole) in own_rules(program) {
        add(Job::new(Reads::rule(&rule.expr), move |out| {
            prove_subject(program, &rule_subject(rule, &whole), settled, out);
        }));
    }
    for owner in 0..program.entities.len() + program.aggregates.len() {
        if steps::has_rules(program, owner) {
            let steps = steps::steps_of(program, owner);
            for step in steps.into_iter().chain(steps::starts_of(program, owner)) {
                let mut reads = Reads::body(step.function);
                let kept = steps::kept_by(program, owner);
                reads.rules.extend(kept.iter().map(|kept| &kept.rule.expr));
                add(Job::new(reads, move |out| {
                    steps::prove_step(program, &step, out)
                }));
            }
        }
    }
    for agreement in &program.agreements {
        let names: Vec<String> = (0..agreement.params.len())
            .map(|k| agreement.names.get(k).cloned().unwrap_or_default())
            .collect();
        add(Job::new(Reads::rule(&agreement.expr), move |out| {
            let subject = Subject {
                without_rules: false,
                only_written: false,
                path: &agreement.path,
                sites: &agreement.sites,
                params: names
                    .iter()
                    .map(String::as_str)
                    .zip(&agreement.params)
                    .collect(),
                requires: &[],
                refine_sites: &agreement.refine_sites,
                body: Body::Agrees {
                    expr: &agreement.expr,
                    site: agreement.site,
                    function: &agreement.name,
                    shape: &agreement.shape,
                },
            };
            prove_subject(program, &subject, settled, out);
        }));
    }
    jobs
}

/// The readings for what always fails (SPEC.md §7.62), one per body that a
/// run does.
fn failing_jobs<'p>(
    program: &'p Proving<'p>,
    part: Part<'p>,
    found: &'p failing::AllFound,
) -> Vec<Run<'p>> {
    let mut subjects: Vec<Subject<'p>> = Vec::new();
    if let Part::Only(_) = part {
        return Vec::new();
    }
    for index in 0..program.functions.len() {
        let skipped = matches!(part, Part::Except(skip) if skip.contains(&index));
        if skipped || program.functions[index].asks().is_some() {
            continue;
        }
        subjects.push(function_subject(program, index, false));
    }
    let changed = (program.bodies.iter()).flat_map(|b| b.actions.iter().chain(&b.deletions));
    let commands = (0..program.commands.len()).map(|k| (&program.commands[k], Body::Command(k)));
    for (function, body) in changed.map(|f| (f, Body::Action(f))).chain(commands) {
        subjects.push(Subject {
            without_rules: false,
            only_written: false,
            path: &function.path,
            sites: &function.sites,
            params: (function.params.iter())
                .zip(&function.refined.params)
                .map(|(p, ty)| (p.name.as_str(), ty))
                .collect(),
            requires: &[],
            refine_sites: &function.refined.sites,
            body,
        });
    }
    for invariant in &program.invariants {
        subjects.push(invariant_subject(program, invariant));
    }
    let mut jobs: Vec<Run<'p>> = Vec::new();
    for subject in subjects {
        jobs.push(Box::new(move |_| failing::find(program, &subject, found)));
    }
    for (rule, whole) in own_rules(program) {
        jobs.push(Box::new(move |_| {
            failing::find(program, &rule_subject(rule, &whole), found);
        }));
    }
    jobs
}

/// Says what is wrong in `function`, of the standard library, at what the program
/// gave it for its types: the operators and functions that a shape asks for (SPEC.md
/// §7.24.3). The library is right for every type that has what it takes, and it is
/// not what a program can change.
fn at_what_was_given(program: &Program, function: &Function, diagnostics: &mut [Diagnostic]) {
    if diagnostics.is_empty() || not_standard(&function.path) {
        return;
    }
    let mut given: Vec<(&Function, Span)> = Vec::new();
    let mut see = |e: &Expr| {
        if let Expr::Call { function, .. } = e
            && let given_one = &program.functions[*function]
            && not_standard(&given_one.path)
            && let Some(at) = given_one.declared
            && !given.iter().any(|(f, _)| std::ptr::eq(*f, given_one))
        {
            given.push((given_one, at));
        }
    };
    guess::every_statement(&function.body, &mut |s| {
        for e in s.exprs() {
            guess::every_expr(e, &mut see);
        }
    });
    let Some(((first, at), others)) = given.split_first() else {
        return;
    };
    let named = |f: &Function| {
        let text = function_text(&f.name);
        text.split(" for ").next().unwrap_or(&text).to_string()
    };
    let called = declared_name(&function.name);
    // `<List<Int>>` of `max<List<Int>>`, and what is before the functions of
    // `orderBy<Int, Int>(demo.lambda1)`.
    let types = &function.name[called.len()..];
    let types = types.find(">(").map_or(types, |end| &types[..=end]);
    let types = (types.strip_prefix('<'))
        .and_then(|types| types.strip_suffix('>'))
        .unwrap_or(types);
    for d in diagnostics {
        let Some(rule) = d.rule.as_ref().filter(|_| d.severity == Severity::Error) else {
            continue;
        };
        let promised = (function.refined.ensures.iter()).find(|e| e.name == rule.name);
        let Some(promised) = promised else { continue };
        let with = named(first);
        d.message = match (d.code == Code::RuleBroken.id(), &d.found) {
            (true, Some(example)) => format!(
                "with this {with}, `{called}` for `{types}` does not keep its promise \
                 `{}` when {example}",
                rule.name
            ),
            (true, None) => format!(
                "with this {with}, `{called}` for `{types}` does not keep its promise `{}`",
                rule.name
            ),
            (false, _) => format!(
                "cannot prove that `{called}` for `{types}` keeps its promise `{}` with this \
                 {with}: it may be right, so write it in a simpler way, or a loop of your own in \
                 place of `{called}`",
                rule.name
            ),
        };
        d.file = first.path.clone();
        d.span = *at;
        d.related = vec![entia_diagnostics::Related {
            file: function.path.clone(),
            span: function.sites[promised.site],
            message: "what it promises".to_string(),
        }];
        for (other, at) in others {
            *d = (d.clone()).with_related(
                &other.path,
                *at,
                format!("and with this {}", named(other)),
            );
        }
    }
}

/// Leaves out what is reported of an action where another one calls it
/// (SPEC.md §7.13.6) when it is reported of the called one too: that is one
/// mistake. A warning (`W0310`, of a proof that was found) says nothing of an
/// error, so only an error stands for one.
fn said_there(out: &mut Vec<Diagnostic>) {
    let rule = |d: &Diagnostic| d.rule.as_ref().map(|r| (r.name.clone(), r.of.clone()));
    let of_call = |message: &str| [CALLED, THERE].contains(&message);
    let all = out.clone();
    let own = |d: &&Diagnostic| !d.related.iter().any(|r| of_call(&r.message));
    // Which part of it is wrong may differ from one example to another.
    let asked_at =
        |d: &Diagnostic| (d.asked_at.clone()).unwrap_or_else(|| (d.file.clone(), d.span));
    let there = |d: &&Diagnostic| !d.related.iter().any(|r| r.message == THERE);
    out.retain(|d| {
        let stands = |o: &&Diagnostic| {
            rule(o) == rule(d) && (o.severity == Severity::Error || d.severity != Severity::Error)
        };
        !d.related.iter().any(|r| {
            let mut of_rule = all.iter().filter(stands);
            match r.message.as_str() {
                CALLED => of_rule.any(|o| own(&o) && asked_at(o) == (r.file.clone(), r.span)),
                THERE => of_rule.any(|o| there(&o) && asked_at(o) == asked_at(d)),
                _ => false,
            }
        })
    });
}

/// The diagnostics in the order of their places, each once.
fn finished(mut out: Vec<Diagnostic>) -> Vec<Diagnostic> {
    out.sort_by(|a, b| (&a.file, a.span.start).cmp(&(&b.file, b.span.start)));
    // A generic function is proved once for each list of
    // types it is used with (SPEC.md §7.22.6): what does not hold in
    // several of them is reported once. Runs that end in two actions are two
    // mistakes, though the rule has one place (SPEC.md §7.8).
    let last = |d: &Diagnostic| {
        let step = d.path.as_ref().and_then(|path| path.last());
        step.map(|step| step.action.clone())
    };
    out.dedup_by(|b, a| {
        a.code == b.code
            && a.file == b.file
            && a.span == b.span
            && a.rule.as_ref().map(|r| (&r.name, &r.of))
                == b.rule.as_ref().map(|r| (&r.name, &r.of))
            // One call may need two things of one name, each at its place.
            && a.related == b.related
            && last(a) == last(b)
    });
    out
}

/// `term` where `cond` is known to be `holds`: each `(ite cond x y)` in it
/// is one side. A line that changes the same item again would leave what
/// the one before made of the others in every reading of it.
fn where_known<'t>(term: &'t str, cond: &str, holds: bool) -> Cow<'t, str> {
    fn walk(mut term: &str, start: &str, holds: bool, out: &mut String) {
        while let Some(at) = term.find(start) {
            out.push_str(&term[..at]);
            let (then, rest) = first_term(&term[at + start.len()..]);
            let (otherwise, rest) = first_term(rest.trim_start());
            walk(if holds { then } else { otherwise }, start, holds, out);
            term = rest.strip_prefix(')').expect("an `ite` has two sides");
        }
        out.push_str(term);
    }
    let start = format!("(ite {cond} ");
    if !term.contains(&start) {
        return term.into();
    }
    let mut out = String::with_capacity(term.len());
    walk(term, &start, holds, &mut out);
    out.into()
}

/// The first term of `text`, and what follows it.
fn first_term(text: &str) -> (&str, &str) {
    let (mut depth, mut quoted) = (0, false);
    for (at, c) in text.char_indices() {
        match c {
            '|' => quoted = !quoted,
            _ if quoted => {}
            '(' => depth += 1,
            ')' if depth == 0 => return text.split_at(at),
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return text.split_at(at + 1);
                }
            }
            ' ' if depth == 0 => return text.split_at(at),
            _ => {}
        }
    }
    (text, "")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Regressions: an error of the called action, at the change that breaks the rule,
    /// did not stand for the one at the call; and a warning that its own proof is fragile hid
    /// the error that the call breaks the invariant.
    #[test]
    fn only_an_error_stands_for_the_error_at_a_call() {
        let span = |line| {
            let at = entia_diagnostics::Position { line, column: 1 };
            Span { start: at, end: at }
        };
        let rule = || Rule {
            kind: "invariant",
            name: "right".to_string(),
            of: "Order".to_string(),
        };
        let (own, call) = ("Order.touch.action.entia", "Order.t.action.entia");
        for message in [CALLED, THERE] {
            let left = |own: Diagnostic| {
                let mut at_call = Diagnostic::new(Code::RuleBroken, call, span(5), "broken")
                    .with_rule(rule(), Vec::new())
                    .with_related("Order.touch.action.entia", span(1), message);
                at_call.asked_at = Some(("Order.touch.action.entia".to_string(), span(1)));
                let mut out = vec![own, at_call];
                said_there(&mut out);
                out.iter().map(|d| d.code).collect::<Vec<_>>()
            };
            let fragile = fragile_warning(own, span(1), BUDGET, rule());
            assert_eq!(left(fragile), ["W0310", "E0310"]);
            let broken = Diagnostic::new(Code::CannotProve, own, span(1), "not proved")
                .with_rule(rule(), Vec::new());
            assert_eq!(left(broken), ["E0311"]);
            let mut pointed = Diagnostic::new(Code::RuleBroken, own, span(3), "broken")
                .with_rule(rule(), Vec::new());
            pointed.asked_at = Some((own.to_string(), span(1)));
            assert_eq!(left(pointed), ["E0310"]);
        }
    }

    /// A goal is split at `and` and at `if` with a `false` branch
    /// (SPEC.md §7.46.9); anything else is one part.
    #[test]
    fn goals_split_into_their_parts() {
        assert_eq!(conjuncts("(and a (and b c))"), ["a", "b", "c"]);
        assert_eq!(conjuncts("(ite c false x)"), ["(not c)", "x"]);
        assert_eq!(conjuncts("(ite c (and x y) false)"), ["c", "x", "y"]);
        assert_eq!(conjuncts("(or a b)"), ["(or a b)"]);
        assert_eq!(conjuncts("(ite c false true)"), ["(not c)"]);
    }

    #[test]
    fn a_part_of_at_most_one_item_is_a_condition() {
        let cond = |size: &str| at_most_one(size);
        assert_eq!(cond("0").as_deref(), Some("false"));
        assert_eq!(cond("(ite c 1 0)").as_deref(), Some("c"));
        assert_eq!(cond("(ite c 0 1)").as_deref(), Some("(not c)"));
        assert_eq!(
            cond("(ite c (ite d 1 0) 1)").as_deref(),
            Some("(ite c d true)")
        );
        for more in ["2", "(+ 1 (ite c 1 0))", "(ite c 2 0)", "|appended 3|"] {
            assert_eq!(cond(more), None, "{more}");
        }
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
