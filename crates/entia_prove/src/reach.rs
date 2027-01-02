//! Is the example of an action's step one a program can reach (SPEC.md
//! §7.47, V4)? The step of a change action (§7.44.3) is proved one action
//! at a time: an example that breaks it starts from an aggregate that
//! keeps every invariant, but no run of the program may ever make that
//! aggregate. So before such an example is shown as `E0310`:
//!
//! - `search` looks for a real run: a constructor, then up to `MIDDLE`
//!   change actions, then the action, each with arguments of its types
//!   that keep its rules, every invariant holding until the action breaks
//!   one. The steps are read one after the other, in one formula per
//!   length that picks the constructor and the action at each place, so
//!   every run of up to `MIDDLE + 2` calls is looked at, by the same
//!   reading as the proofs.
//! - `helper` looks for what rules the example out when there is no such
//!   run: invariants of simple forms (a field against a number or another
//!   field, a `Bool` field, each alone or under `d is S implies`; which
//!   states go together, of the aggregate and the entities it owns) that
//!   every constructor makes true and every change action keeps (the
//!   greatest such set, found by dropping what a step breaks until
//!   nothing is dropped) and with which the action is proved. Only the
//!   ones the proof needs are named, so the author can write them.
//!
//! Nothing here proves anything: an `E0310` with a run rejects the
//! program, and so does the `E0311` that names a helper.

use super::steps::{Kept, Step, starts_of, steps_of, taken};
use super::*;
use entia_check::core::Ty;
use entia_check::dates::DAY;
use entia_check::run::{Avoid, Broken};
use entia_diagnostics::{Call, PathStep};

mod any;
mod path;

/// Change actions before the one an example is about, looked at first.
pub(super) const MIDDLE: usize = 3;
/// Change actions before it looked at when runs of any length are known
/// to get there (SPEC.md §7.47.4).
pub(super) const LONG: usize = 12;
/// The longest formula, in bytes, a run is looked for in: a longer one uses
/// up the budget of the solver before it is read, at every length after it.
const LARGEST: usize = 4_000_000;
/// Numbers in a run are first looked for from 0 to this, so that what is
/// shown reads well and a command can write it (it has no literal below
/// 0).
const SMALL: i64 = 100;
/// The most entities in a list given to a constructor of a run.
const GIVEN: usize = 2;
/// The most helper invariants tried for one aggregate.
const CANDIDATES: usize = 2000;

/// A way a constructor of an entity makes an entity given to a call of a
/// run: shown as that call when the model takes it.
struct Made<'p> {
    entity: Sym,
    constructor: Step<'p>,
    params: Vec<Sym>,
    /// Whether the model takes this way.
    flag: String,
}

/// The parameters of the calls of a run.
struct Calls<'p> {
    made: Vec<Made<'p>>,
    /// Whether every value given so far can be written by a command.
    real: bool,
    /// The entities a constructor of which is being called.
    within: Vec<usize>,
    /// Whether a constructor given an entity it can itself be used to make
    /// was left out.
    fewer: bool,
    /// Whether the run is to break a rule over states.
    states: bool,
    /// How many entities are in each list of them given to a constructor;
    /// and whether there was such a list.
    given: usize,
    lists: bool,
}

impl<'p> Unit<'p> {
    /// The parameters of a call of a run: an entity given to it is one a
    /// constructor of its entity makes (SPEC.md §7.47.1), and every other
    /// value one a command can write.
    fn call_params(
        &mut self,
        step: &Step<'p>,
        before: Option<Sym>,
        name: &dyn Fn(&str) -> String,
        show: bool,
        assumed: &mut Vec<String>,
        calls: &mut Calls<'p>,
    ) -> Vec<Sym> {
        let mut params: Vec<Sym> = before.into_iter().collect();
        let types = &step.function.refined.params;
        for (k, (param, ty)) in (step.function.params.iter().zip(types))
            .enumerate()
            .skip(params.len())
        {
            let name = name(&param.name);
            params.push(match self.holds_owner(ty) {
                true => self.made_value(ty, &name, assumed, calls),
                false => {
                    calls.real &= plain(self.program, ty, 0);
                    let value = self.any(ty, &name, show);
                    let value = self.input(ty, value);
                    self.valid_param(step.function, k, &value, assumed);
                    value
                }
            });
        }
        params
    }

    /// A value of type `ty` with entities in it, each made by one of its
    /// constructors.
    fn made_value(
        &mut self,
        ty: &Ty,
        name: &str,
        assumed: &mut Vec<String>,
        calls: &mut Calls<'p>,
    ) -> Sym {
        match ty {
            Ty::EntityRef(entity) => {
                let index = self.owner_index(entity);
                self.made_entity(index, name, assumed, calls)
            }
            Ty::Option(inner) => Sym::Option {
                some: {
                    let set = self.constant(&format!("{name} is set"), "Bool", None);
                    self.chosen_input(set)
                },
                value: Box::new(self.made_value(inner, name, assumed, calls)),
            },
            Ty::List(inner) => {
                calls.lists = true;
                // One in what is itself in such a list is empty: a run would
                // else have calls without end.
                let again = self.of_one(inner, &calls.within);
                calls.fewer |= again;
                let many = if again { 0 } else { calls.given };
                Sym::List(Rc::new(
                    (1..=many)
                        .map(|k| self.made_value(inner, &format!("{name} {k}"), assumed, calls))
                        .collect(),
                ))
            }
            // No command gives a step one of these.
            _ => {
                calls.real = false;
                self.any(ty, name, false)
            }
        }
    }

    /// Whether a value of type `ty` has an entity of `owners` right in it.
    fn of_one(&self, ty: &Ty, owners: &[usize]) -> bool {
        match ty {
            Ty::EntityRef(entity) => owners.contains(&self.owner_index(entity)),
            Ty::Option(inner) | Ty::List(inner) => self.of_one(inner, owners),
            _ => false,
        }
    }

    /// An entity that one of its constructors makes; where it has none, one in
    /// start states, which no command can make yet. One given to a call that
    /// makes an entity like it is made by a constructor that takes none of
    /// those again: a run would else have calls without end.
    fn made_entity(
        &mut self,
        index: usize,
        name: &str,
        assumed: &mut Vec<String>,
        calls: &mut Calls<'p>,
    ) -> Sym {
        let drafts = |s: &Step<'_>| {
            let bodies = Owner::of(self.program, index).bodies.expect("a step");
            let drafts = bodies.drafts.iter().map(|d| &self.program.functions[*d]);
            { drafts }.any(|d| std::ptr::eq(d, s.function))
        };
        let mut ways: Vec<Step<'p>> = (steps_of(self.program, index).into_iter())
            .filter(|s| s.create && !drafts(s))
            .collect();
        if calls.within.contains(&index) {
            let all = ways.len();
            ways.retain(|way| {
                let mut types = way.function.refined.params.iter();
                !types.any(|ty| match ty {
                    Ty::EntityRef(entity) => calls.within.contains(&self.owner_index(entity)),
                    _ => false,
                })
            });
            calls.fewer |= ways.len() < all;
        }
        // One without a constructor yet is in the states it may start in, of
        // which only a rule over states is asked.
        if ways.is_empty() && !steps_of(self.program, index).iter().any(|s| s.create) {
            calls.real &= calls.states;
            ways = starts_of(self.program, index);
        }
        if ways.is_empty() {
            calls.real = false;
            let some = self.any_owner(index, &|part| format!("{name}.{part}"), false);
            self.valid_owner(&some, assumed);
            return some;
        }
        calls.within.push(index);
        self.fresh += 1;
        let pick = format!("made {}", self.fresh);
        let mut out: Option<Sym> = None;
        // Where these ways are in `made`: those of what they are given are
        // between them.
        let mut these = Vec::new();
        let mut flags = Vec::new();
        for (k, way) in ways.iter().enumerate().rev() {
            let flag = self.constant(&format!("{pick} by {k}"), "Bool", None);
            let flag = self.chosen_input(flag);
            flags.push(flag.clone());
            let mut facts = Vec::new();
            let inner = |part: &str| format!("{name}.{}.{part}", way.name());
            let params = self.call_params(way, None, &inner, false, &mut facts, calls);
            let read = self.read_step(way, params, &mut facts);
            assumed.push(format!("(=> {flag} (and true {}))", facts.join(" ")));
            out = Some(match out {
                None => {
                    // The last way where no other is taken.
                    read.after.clone()
                }
                Some(other) => self.choose(&flag, read.after.clone(), other),
            });
            these.push(calls.made.len());
            calls.made.push(Made {
                entity: read.after,
                constructor: *way,
                params: read.params,
                flag,
            });
        }
        calls.within.pop();
        // One of them is taken.
        flags.reverse();
        for (k, flag) in flags.iter().enumerate() {
            let others: Vec<String> = (flags.iter().enumerate())
                .filter(|(j, _)| *j != k)
                .map(|(_, f)| format!("(not {f})"))
                .collect();
            if !others.is_empty() {
                assumed.push(format!("(=> {flag} (and true {}))", others.join(" ")));
            }
        }
        assumed.push(format!("(or false {})", flags.join(" ")));
        let out = out.expect("a constructor");
        for made in these {
            calls.made[made].entity = out.clone();
        }
        out
    }

    /// Whether `kept` holds of `whole`: of the aggregate itself, or of the
    /// entity at some position of each list on the way.
    fn kept_somewhere(
        &mut self,
        kept: &Kept<'_>,
        whole: &Sym,
        assumed: &mut Vec<String>,
    ) -> String {
        let mut at = whole.clone();
        for (depth, field) in kept.path.iter().enumerate() {
            let Sym::Entity { entity, fields, .. } = &at else {
                unreachable!("an entity, not {at:?}")
            };
            let Ty::List(element) = &self.owner(*entity).fields[*field].ty else {
                unreachable!("an owned list")
            };
            let list = fields[*field].clone();
            let Some(of) = self.by_position(&list) else {
                // An empty list: no entity of it breaks anything. Items not
                // known: the run is not read exactly.
                self.approximate |= !Self::is_empty(&list);
                return "true".to_string();
            };
            let position = self.constant(&format!("position {depth}"), "Int", None);
            let count = Self::count(&list);
            assumed.push(format!("(and (<= 0 {position}) (< {position} {count}))"));
            at = self.item_at(of, element, &position);
        }
        self.rule_on(kept.rule, &at)
    }

    /// Shown constants, named `name`, for the parts of `sym` an example
    /// shows (SPEC.md §7.44.4): numbers, truth values, texts, whether an
    /// option is set, and the count of a list.
    pub(super) fn probe(&mut self, sym: &Sym, name: &str, assumed: &mut Vec<String>) {
        let mut equal = |unit: &mut Self, sort: &'static str, term: &str, shown: &str| {
            let c = unit.constant(shown, sort, Some(shown));
            assumed.push(format!("(= {c} {term})"));
            c
        };
        match sym {
            Sym::Bool(t) => {
                equal(self, "Bool", t, name);
            }
            Sym::Int(t) => {
                equal(self, "Int", t, name);
            }
            Sym::Dec(t) => {
                equal(self, "Real", t, name);
            }
            Sym::Text(t) => {
                let c = equal(self, "Int", t, name);
                self.text_names.push(c);
            }
            Sym::Option { some, value } => {
                equal(self, "Bool", some, &format!("{name} is set"));
                self.probe(&value.clone(), name, assumed);
            }
            Sym::Items(count, _) => {
                equal(self, "Int", count, &format!("count({name})"));
            }
            Sym::List(items) => {
                let count = items.len().to_string();
                equal(self, "Int", &count, &format!("count({name})"));
            }
            _ => {}
        }
    }
}

/// A run that breaks an invariant (SPEC.md §7.47.1): the calls, and the
/// example of the action's step that the run reaches.
pub(super) struct Run {
    /// Whose steps they are, and whether the first is a constructor.
    pub owner: usize,
    pub created: bool,
    pub calls: Vec<Call>,
    /// The example of the action's step, as `Unit::example` gives it.
    pub example: Vec<ExampleValue>,
    /// What the last step is given in it.
    pub given: Vec<Given>,
    /// The names in it that are the state of a dimension.
    pub states: Vec<String>,
    /// What each step does to the states, and the states it ends in; read
    /// for a rule over states.
    pub path: Option<(Vec<PathStep>, String)>,
}

/// What the search for a run gives.
pub(super) enum Search {
    Run(Run),
    /// Some run gets there (SPEC.md §7.47.4), but none of up to `LONG + 2`
    /// calls was shown. `complete`: none of those gets there.
    Longer {
        complete: bool,
    },
    /// No run was shown. `complete`: there is none of up to `MIDDLE + 2`
    /// calls that keeps the invariants until its last call. `never`: there
    /// is none of any length; `lemmas` are what rules the example out, as
    /// the solver found it (each as an SMT term over the parts of an
    /// aggregate, and as Entia writes it).
    None {
        complete: bool,
        never: bool,
        lemmas: Vec<Lemma>,
    },
}

/// A part of what the solver found to rule an example out (SPEC.md
/// §7.47.4).
#[derive(Clone, Debug)]
pub(super) struct Lemma {
    smt: String,
    text: String,
}

/// Whether a value of type `ty` given to a call can be written by a
/// command: an entity only as itself, made by a constructor (checked
/// where it is made); none inside a list, an option or a value.
fn plain(program: &Proving<'_>, ty: &Ty, depth: usize) -> bool {
    match ty {
        Ty::EntityRef(_) => false,
        Ty::List(inner) | Ty::Option(inner) => plain(program, inner, depth + 1),
        Ty::Refined { base, .. } | Ty::Identity { base, .. } => plain(program, base, depth),
        Ty::ValueRef(name) if depth < 8 => program
            .values
            .iter()
            .position(|v| &v.name == name)
            .is_none_or(|v| {
                program.value_fields[v]
                    .iter()
                    .all(|t| plain(program, t, depth + 1))
            }),
        Ty::ValueRef(_) => false,
        _ => true,
    }
}

/// Looks for a run that ends with `target` breaking the invariant of
/// `goal`, the shortest first: for each length, one formula that picks
/// the constructor and the action at each place, so that every run of
/// that length is looked at.
pub(super) fn search(program: &Proving<'_>, target: &Step<'_>, goal: &Kept<'_>) -> Search {
    if !steps_of(program, target.owner).iter().any(|s| s.create) {
        // Nothing makes one yet: that no run gets there says nothing.
        return Search::None {
            complete: false,
            never: false,
            lemmas: Vec::new(),
        };
    }
    let (found, complete) = deepen(program, target, goal, 0, MIDDLE);
    if let Some(run) = found {
        return Search::Run(run);
    }
    // Is there a longer one? (SPEC.md §7.47.4)
    match any::any_length(program, target, goal) {
        any::Any::Reached => match deepen(program, target, goal, MIDDLE + 1, LONG) {
            (Some(run), _) => Search::Run(run),
            (None, longer) => Search::Longer {
                complete: complete && longer,
            },
        },
        any::Any::Unreached { lemmas } => Search::None {
            complete: true,
            never: true,
            lemmas,
        },
        any::Any::Unknown => Search::None {
            complete,
            never: false,
            lemmas: Vec::new(),
        },
    }
}

/// Looks for a run with `from` to `to` change actions before `target`,
/// the shortest first; and whether none was left out.
fn deepen(
    program: &Proving<'_>,
    target: &Step<'_>,
    goal: &Kept<'_>,
    from: usize,
    to: usize,
) -> (Option<Run>, bool) {
    let steps = steps_of(program, target.owner);
    let (creates, actions): (Vec<Step<'_>>, Vec<_>) = steps.into_iter().partition(|s| s.create);
    let mut complete = true;
    for length in from..=to {
        if length > 0 && actions.is_empty() {
            break;
        }
        let mut before = vec![&creates[..]];
        before.resize(length + 1, &actions[..]);
        for try_ in tries() {
            let end = Some((target, goal));
            let read = |inputs, texts| {
                run_script(program, target.owner, &before, end, try_, inputs, texts)
            };
            let mut script = read(example::Inputs::Any, BTreeMap::new());
            complete &= !script.excluded;
            if script.text.len() > LARGEST {
                return (None, false);
            }
            let lists = script.lists;
            match script.solve(&read) {
                Answer::Broken(model) => {
                    if let Some(run) = finish(script, model) {
                        return (Some(run), complete);
                    }
                    // A model that is not a run says nothing either way.
                    complete = false;
                    break;
                }
                // Without lists of entities the other tries are the same.
                Answer::Proved(..) if !lists && !try_.small => break,
                Answer::Proved(..) => {}
                Answer::Unknown => {
                    complete = false;
                    break;
                }
            }
        }
    }
    (None, complete)
}

/// What a run is looked for among.
#[derive(Clone, Copy)]
struct Try {
    /// How many entities are in each list of them given to a constructor.
    given: usize,
    /// Only numbers from 0 to [`SMALL`].
    small: bool,
}

/// Numbers from 0 to [`SMALL`] first, then any; with ever more entities in
/// the lists given to constructors.
fn tries() -> impl Iterator<Item = Try> {
    (0..=GIVEN).flat_map(|given| [true, false].map(|small| Try { given, small }))
}

/// The most ways to a state that are tried for one rule and step.
const WAYS: usize = 24;
/// How many calls are read for them together: a way as long as there are
/// states to go through takes long to try. No other way is begun after that.
const CALLS: usize = 300;

/// The run `first` of the state checker, the last step of which is `target`,
/// when it is one: with arguments that keep every `requires`, and every
/// invariant holding until the last call breaks the one of `goal`. When it is
/// not, the next that the state checker finds without what no run can do.
pub(super) fn replayed(
    program: &Proving<'_>,
    first: &Broken,
    target: &Step<'_>,
    goal: &Kept<'_>,
) -> Option<Run> {
    let mut next = Some(first.run.clone());
    let mut avoid = Avoid::default();
    let mut unknown = 0;
    let mut calls = 0;
    for _ in 0..WAYS {
        if calls > CALLS {
            return None;
        }
        let names = next.take()?;
        let places = places_of(program, &names, target);
        let end = Some((target, goal));
        match replay(program, target.owner, &places, end, &mut calls) {
            Replay::Run(run) => return Some(run),
            Replay::Unknown => {
                // The solver is slow where it does not know.
                unknown += 1;
                if unknown > 2 {
                    return None;
                }
                avoid.runs.push(names);
            }
            Replay::Never => {
                // The shortest start of it that no run has.
                let lead = places.len() - (names.len() - 1);
                let (mut can, mut cannot) = (0, names.len());
                while cannot - can > 1 {
                    let middle = (can + cannot) / 2;
                    let start = &places[..(middle + lead).min(places.len())];
                    match replay(program, target.owner, start, None, &mut calls) {
                        Replay::Never => cannot = middle,
                        _ => can = middle,
                    }
                }
                let start = names[..cannot].to_vec();
                // A step that did not go twice hangs on something that is not
                // in the states: it is not tried again.
                let step = &start[cannot - 1];
                let before = |run: &Vec<String>| cannot > 1 && run.last() == Some(step);
                if Some(step) != names.last() && avoid.runs.iter().any(before) {
                    avoid.steps.push(step.clone());
                }
                avoid.runs.push(start);
            }
        }
        next = entia_check::model::other(program, first, &avoid);
    }
    None
}

/// The steps that may be called at each place of the run `names` before its
/// last, which is `target`.
fn places_of<'p>(
    program: &'p Proving<'p>,
    names: &[String],
    target: &Step<'_>,
) -> Vec<Vec<Step<'p>>> {
    let owner = Owner::of(program, target.owner).name;
    let steps = steps_of(program, target.owner);
    let mut places: Vec<Vec<Step<'_>>> = (names.iter())
        .map(|name| {
            let called = |s: &&Step<'_>| *name == format!("{owner}.{}", s.name());
            steps.iter().filter(called).copied().collect()
        })
        .collect();
    // Without a constructor among them it may be any, or the states it starts
    // in where it has none.
    if !matches!(places.first().map(|p| &p[..]), Some([first, ..]) if first.create) {
        let creates = steps.iter().filter(|s| s.create).copied().collect();
        let starts = starts_of(program, target.owner);
        places.insert(0, if starts.is_empty() { creates } else { starts });
    }
    places.pop();
    places
}

/// What becomes of a run of some steps.
enum Replay {
    /// It is one, and this is how.
    Run(Run),
    /// No arguments make it one, of those that are tried.
    Never,
    /// It cannot be told, or not be shown.
    Unknown,
}

/// A run of one of the steps of each of `places`, that ends as `end` says.
/// Without that it is not shown: [`Replay::Unknown`] where there is one. The
/// calls that were read are added to `calls`.
fn replay<'p>(
    program: &'p Proving<'p>,
    owner: usize,
    places: &[Vec<Step<'p>>],
    end: Option<(&Step<'p>, &Kept<'_>)>,
    calls: &mut usize,
) -> Replay {
    let places: Vec<&[Step<'_>]> = places.iter().map(|p| &p[..]).collect();
    for try_ in tries() {
        *calls += places.len() + usize::from(end.is_some());
        let read = |inputs, texts| run_script(program, owner, &places, end, try_, inputs, texts);
        let mut script = read(example::Inputs::Any, BTreeMap::new());
        let lists = script.lists;
        match script.solve(&read) {
            Answer::Broken(model) if end.is_some() => {
                return finish(script, model).map_or(Replay::Unknown, Replay::Run);
            }
            Answer::Proved(..) if lists || try_.small => {}
            // Read only partly, it may still be one.
            Answer::Proved(..) if !script.excluded => return Replay::Never,
            _ => return Replay::Unknown,
        }
    }
    Replay::Never
}

/// One place of a run: the steps that may be called there, each read
/// after the aggregate before it.
struct Place<'p> {
    /// The constant that says which step is called; none for one step.
    pick: Option<String>,
    steps: Vec<Step<'p>>,
    /// Per step: its parameters, and whether it is read exactly.
    params: Vec<Vec<Sym>>,
    real: Vec<bool>,
}

/// The formula of the runs of one of the steps of each place and then
/// `target`.
struct RunScript<'p> {
    text: String,
    /// The same with everything given to a call that is not written by its
    /// number one of a few that are written out ([`Unit::chosen`]): with
    /// ever more to choose from.
    written: Vec<String>,
    /// What `text` assumes, and the rule that it says is broken.
    assumed: Vec<String>,
    obligation: Obligation,
    /// How many texts the program itself writes.
    texts: usize,
    unit: Unit<'p>,
    places: Vec<Place<'p>>,
    made: Vec<Made<'p>>,
    /// A call, or a way to make what it is given, was left out.
    excluded: bool,
    /// A list of entities is given to a constructor.
    lists: bool,
    /// Of the aggregate after each place, for a rule over states.
    probes: Vec<path::Probe>,
}

impl<'p> Unit<'p> {
    /// Reads a call of a run after the aggregate `before`; whether it is
    /// read exactly, and whether that is all the call can be.
    fn read_call(
        &mut self,
        step: &Step<'p>,
        before: Option<Sym>,
        name: &dyn Fn(&str) -> String,
        show: bool,
        facts: &mut Vec<String>,
        (made, states, given, lists): (&mut Vec<Made<'p>>, bool, usize, &mut bool),
    ) -> (steps::Read, bool, bool) {
        let approximate = std::mem::replace(&mut self.approximate, false);
        // A call of an unknown kept function (SPEC.md §7.50.6) is not read
        // exactly either.
        let kept = std::mem::replace(&mut self.kept_called, false);
        let mut calls = Calls {
            made: std::mem::take(made),
            real: true,
            within: Vec::new(),
            fewer: false,
            states,
            given,
            lists: false,
        };
        let params = self.call_params(step, before, name, show, facts, &mut calls);
        let read = self.read_step(step, params, facts);
        *made = calls.made;
        *lists |= calls.lists;
        let real = calls.real && !self.approximate && !self.kept_called;
        self.approximate = approximate;
        self.kept_called |= kept;
        (read, real, real && !calls.fewer && !calls.lists)
    }
}

/// Reads the runs of a [`RunScript`] with these inputs and texts.
type ReadRuns<'r, 'p> = dyn Fn(example::Inputs, BTreeMap<String, usize>) -> RunScript<'p> + 'r;

impl<'p> RunScript<'p> {
    /// Looks for a run: first one that can be written out, which can be shown
    /// where the proofs read what is in a text. `read` reads the same runs again.
    fn solve(&mut self, read: &ReadRuns<'_, 'p>) -> Answer {
        for written in &self.written {
            if let answer @ Answer::Broken(_) = self.run_of(written, read) {
                return answer;
            }
        }
        // A number stands for no text of those to choose from here.
        self.unit.texts.retain(|_, code| *code < self.texts);
        self.run_of(&self.text, read)
    }

    /// A model of `script` that is a run: where less is read than a run makes, it
    /// is run (SPEC.md §7.46.15).
    fn run_of(&self, script: &str, read: &ReadRuns<'_, 'p>) -> Answer {
        let answer = solve_sums(script, &self.unit.sums);
        if !matches!(answer, Answer::Broken(_)) || !example::reads_less(script) {
            return answer;
        }
        let texts = &self.unit.texts;
        let asked = read(example::Inputs::Asked(Vec::new()), texts.clone());
        let runs = example::Runs::new(asked.unit.inputs, |inputs| {
            let script = read(inputs, texts.clone());
            example::Run {
                ended: OnceCell::new(),
                unit: script.unit,
                assumed: Assumed::only(script.assumed),
                goals: vec![(usize::MAX, script.obligation)],
                step: None,
            }
        });
        (runs.of_solver(&self.unit.sums, script, &self.obligation))
            .map_or(Answer::Unknown, |found| Answer::Broken(found.model))
    }
}

/// The formula of the runs of one of the steps `before` at each place, of the
/// aggregate `owner`, and then the step of `end`, which breaks its rule. What the
/// calls are given is as `inputs` says; `texts` are those it may name.
fn run_script<'p>(
    program: &'p Proving<'p>,
    owner: usize,
    before: &[&[Step<'p>]],
    end: Option<(&Step<'p>, &Kept<'_>)>,
    Try { given, small }: Try,
    inputs: example::Inputs,
    texts: BTreeMap<String, usize>,
) -> RunScript<'p> {
    let owner = Owner::of(program, owner);
    let over_states = end.is_none_or(|(_, goal)| !goal.rule.data);
    let mut unit = Unit::new(program, &[]);
    unit.named = Some(Named::default());
    unit.inputs = inputs;
    unit.texts = texts;
    let mut assumed = Vec::new();
    let mut made = Vec::new();
    let mut places = Vec::new();
    let mut excluded = false;
    let mut lists = false;
    let mut probes = Vec::new();
    // A list gets at most one entity more in a step.
    let most = given + before.len() + 1;
    let mut state: Option<Sym> = None;
    for (k, steps) in before.iter().enumerate() {
        let pick = (steps.len() > 1).then(|| {
            let pick = unit.constant(&format!("pick {k}"), "Int", None);
            let pick = unit.chosen_input(pick);
            assumed.push(format!("(and (<= 0 {pick}) (< {pick} {}))", steps.len()));
            pick
        });
        let mut place = Place {
            pick: pick.clone(),
            steps: steps.to_vec(),
            params: Vec::new(),
            real: Vec::new(),
        };
        let mut after: Option<Sym> = None;
        let one = pick.as_deref().and_then(literal);
        for (j, step) in steps.iter().enumerate().rev() {
            // An example has one call here.
            if one.is_some_and(|one| usize::try_from(one) != Ok(j)) {
                continue;
            }
            let chosen = match &pick {
                Some(pick) => format!("(= {pick} {j})"),
                None => "true".to_string(),
            };
            unit.guards.push(chosen.clone());
            let prefix = format!("#{}.{j} ", k + 1);
            let mut facts = Vec::new();
            let name = |n: &str| format!("{prefix}{n}");
            let given = (&mut made, over_states, given, &mut lists);
            let (read, real, whole) =
                unit.read_call(step, state.clone(), &name, false, &mut facts, given);
            unit.guards.pop();
            assumed.push(format!("(=> {chosen} (and true {}))", facts.join(" ")));
            // A call that is not read exactly is not picked: the runs
            // looked at are then only some of them.
            if !real {
                assumed.push(format!("(not {chosen})"));
            }
            excluded |= !whole;
            place.params.insert(0, read.params);
            place.real.insert(0, real);
            after = Some(match after {
                None => read.after,
                Some(later) => unit.choose(&chosen, read.after, later),
            });
        }
        let after = after.expect("a step at every place");
        // Every invariant holds until the action breaks one, those of the
        // entities of its lists too (`valid`). Where that is not read exactly
        // one may be broken earlier: no run goes through here.
        let approximate = std::mem::replace(&mut unit.approximate, false);
        unit.valid_owner(&after, &mut assumed);
        if unit.approximate {
            place.real.fill(false);
            excluded = true;
        }
        if over_states && end.is_some() {
            probes.push(unit.probe_whole(&after, &format!("after {k}"), most, &mut assumed));
        }
        unit.approximate = approximate;
        places.push(place);
        state = Some(after);
    }
    // The aggregate before the action, shown as the example of §7.44.4.
    if let (Some(state), Some((target, _))) = (&state, end) {
        let shown = |part: &str| match taken(target, part) {
            true => format!("{part} before"),
            false => part.to_string(),
        };
        let Sym::Entity { fields, tags, .. } = state else {
            unreachable!("an aggregate, not {state:?}")
        };
        for (k, (field, sym)) in owner.fields.iter().zip(fields).enumerate() {
            // The identity is the constructor's argument, shown in the run.
            if k != owner.key {
                unit.probe(sym, &shown(&field.name), &mut assumed);
            }
        }
        for (dim, tag) in owner.dims.iter().zip(tags) {
            unit.probe_state(dim, tag, &shown(&dim.name), &mut assumed);
        }
    }
    let mut term = "false".to_string();
    let mut goal_of = (owner.name.to_string(), String::new());
    if let Some((target, goal)) = end {
        let (read, mut real, whole) = unit.read_call(
            target,
            state,
            &|n| n.to_string(),
            true,
            &mut assumed,
            (&mut made, over_states, given, &mut lists),
        );
        let outer = std::mem::replace(&mut unit.approximate, false);
        let outer_kept = std::mem::replace(&mut unit.kept_called, false);
        excluded |= !whole;
        term = unit.kept_somewhere(goal, &read.after, &mut assumed);
        goal_of.1.clone_from(&goal.rule.name);
        real &= !unit.approximate && !unit.kept_called;
        if over_states {
            probes.push(unit.probe_whole(&read.after, "after", most, &mut assumed));
        }
        unit.approximate = outer;
        unit.kept_called |= outer_kept;
        places.push(Place {
            pick: None,
            steps: vec![*target],
            params: vec![read.params],
            real: vec![real],
        });
    }
    if small {
        for (constant, (), sort) in unit.consts.list.clone() {
            if sort == "Int" || sort == "Real" {
                let bound = match sort {
                    "Real" => format!("{SMALL}.0"),
                    _ => SMALL.to_string(),
                };
                // Where a lookup finds nothing, its place is -1.
                let least = match constant.starts_with("|found ") {
                    true => "(- 1)",
                    false => "0",
                };
                // A text is shown by its number too.
                assumed.push(format!("(<= {least} {constant} {bound})"));
            }
        }
    }
    let obligation = Obligation {
        site: 0,
        goal: Goal::Invariant {
            value: goal_of.0,
            name: goal_of.1,
        },
        path: Vec::new(),
        term,
        approximate: false,
        aside: false,
        called_with: None,
    };
    let text = unit.script(usize::MAX, &assumed, &obligation);
    let texts = unit.texts.len();
    let known: Vec<String> = unit.texts.keys().cloned().collect();
    let mut written = Vec::new();
    let ways: &[bool] = match unit.inputs {
        example::Inputs::Any => &[false, true],
        _ => &[],
    };
    for &all in ways {
        let chosen = unit.chosen(&places, &made, (&text, &known), all);
        if !chosen.is_empty() {
            let mut assumed = assumed.clone();
            assumed.extend(chosen);
            written.push(unit.script(usize::MAX, &assumed, &obligation));
        }
    }
    RunScript {
        text,
        written,
        assumed,
        obligation,
        texts,
        unit,
        places,
        made,
        excluded,
        lists,
        probes,
    }
}

/// The run a model of a run's formula picks; `None` when a step it
/// picks is not read exactly, or it makes up a text whose contents the
/// proofs read.
fn finish(script: RunScript<'_>, model: String) -> Option<Run> {
    let RunScript {
        text,
        unit,
        places,
        made,
        probes,
        ..
    } = script;
    let mut steps = Vec::new();
    let mut calls: Vec<Call> = Vec::new();
    let mut lets = 0;
    for place in &places {
        let j = match &place.pick {
            Some(pick) => value_of(&model, pick)
                .and_then(|v| v.parse::<usize>().ok())
                .unwrap_or(0),
            None => 0,
        };
        if !place.real.get(j).copied().unwrap_or(false) {
            return None;
        }
        steps.push(place.steps[j]);
        if place.steps[j].declared() {
            calls.extend(unit.call_of(&place.steps[j], &place.params[j], &made, &model, &mut lets));
        }
    }
    // A text the run makes up is shown by its number; where the proofs
    // read what is in a text, that is not the text the model means.
    let made_up = calls.iter().flat_map(|c| &c.arguments).any(|a| {
        a.value.starts_with("\"text ") && !unit.texts.contains_key(&a.value[1..a.value.len() - 1])
    });
    if unit.reads_texts() && made_up {
        return None;
    }
    // Every field and state of the aggregate before the action, and the
    // action's arguments: what the run shows it gets to.
    let example = unit.example_up_to(&model, usize::MAX);
    let last = places.last().expect("a run has a step");
    let types = &steps[steps.len() - 1].function.refined.params;
    let given = unit.values((&text, &model), types, last.params.last().expect("a step"));
    Some(Run {
        owner: steps[0].owner,
        created: steps[0].declared(),
        calls,
        example,
        given,
        states: unit.shown_states(),
        path: match probes.is_empty() {
            true => None,
            false => Some(path::path(unit.program, &steps, &probes, &model)?),
        },
    })
}

/// Texts to write where a run may be given any, and more for where none of
/// those will do.
const TEXTS: [&str; 3] = ["text 1", "text 2", "text 3"];
const MORE_TEXTS: [&str; 8] = ["", "1", "2", "3", " text 1", "text 1 ", " text 2 ", " "];
const DATE: &str = "2026-01-01";
const INSTANT: &str = "2026-01-01T12:00:00Z";
/// How many days before and after a date there are to choose from, and
/// seconds and days around an instant: first a few, then more; one where the
/// program writes many.
const AROUND: [i64; 2] = [2, 6];
const MANY: usize = 10;
/// The longest text to write, and how many lengths are tried.
const LONGEST: usize = 200;
const LENGTHS: usize = 12;

/// The dates or instants to choose from: the one to `begin` with, those the
/// program writes, and those just before and after each.
fn moments(begin: &str, written: &[&String], steps: &[i64], all: bool) -> Vec<String> {
    let around = if written.len() > MANY {
        1
    } else {
        AROUND[usize::from(all)]
    };
    let near = |text: &str| -> Vec<String> {
        let moved = |by: i64| steps.iter().map(move |step| by * step);
        (-around..=around)
            .flat_map(moved)
            .filter_map(|by| entia_check::dates::later(text, by))
            .collect()
    };
    (written.iter().flat_map(|text| near(text)))
        .chain(near(begin))
        .collect()
}

/// Texts of the lengths that the formula `script` compares one with: several
/// of each, as a rule may ask for different ones.
fn texts_as_long(script: &str) -> Vec<String> {
    let read = script.lines().filter(|line| line.contains("(|length|"));
    let numbers = read.flat_map(|line| line.split(|c: char| !c.is_alphanumeric()));
    let lengths: BTreeSet<usize> = numbers
        .filter_map(|n| n.parse::<usize>().ok())
        .flat_map(|n| [n.saturating_sub(1), n, n.saturating_add(1)])
        .filter(|n| (1..=LONGEST).contains(n))
        .collect();
    (lengths.into_iter().take(LENGTHS))
        .flat_map(|n| ["a", "b", "c", "d", "e", "f"].map(|letter| letter.repeat(n)))
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Text,
    Date,
    Instant,
    /// How many items a list has, of which no more is known.
    Count,
}

/// The parts of a value of type `ty` that a model gives a number for which
/// Entia writes something else.
fn unwritten_in(program: &Proving<'_>, ty: &Ty, sym: &Sym, out: &mut Vec<(Kind, String)>) {
    match (ty, sym) {
        (Ty::String, Sym::Text(term)) => out.push((Kind::Text, term.clone())),
        (Ty::Date, Sym::Text(term)) => out.push((Kind::Date, term.clone())),
        (Ty::Instant, Sym::Text(term)) => out.push((Kind::Instant, term.clone())),
        (Ty::Refined { base, .. } | Ty::Identity { base, .. }, sym) => {
            unwritten_in(program, base, sym, out);
        }
        (Ty::Option(inner), Sym::Option { value, .. }) => unwritten_in(program, inner, value, out),
        // A part of a value that contains itself is one item (`boxed`).
        (Ty::List(_), Sym::Items(count, _)) if literal(count).is_none() => {
            out.push((Kind::Count, count.clone()))
        }
        (Ty::List(inner), Sym::List(items)) => {
            items
                .iter()
                .for_each(|item| unwritten_in(program, inner, item, out));
        }
        (Ty::ValueRef(_), Sym::Record(value, fields)) => {
            let types = &program.value_fields[*value];
            (types.iter().zip(fields)).for_each(|(ty, sym)| unwritten_in(program, ty, sym, out));
        }
        (Ty::Choice(name), Sym::Choice { cases, .. }) => {
            let choice = program.choices.iter().find(|c| c.name == *name);
            let types = choice.into_iter().flat_map(|c| &c.cases);
            (types.zip(cases)).for_each(|(ty, sym)| unwritten_in(program, ty, sym, out));
        }
        _ => {}
    }
}

impl Unit<'_> {
    /// Whether the proofs read what is in a text.
    fn reads_texts(&self) -> bool {
        self.uses_length || self.uses_trim || self.uses_to_int || !self.orders.is_empty()
    }

    /// For what is given to the calls of a run, that it can be written out: a
    /// date is one of a few or one the program writes, and so is a text where
    /// the proofs read what is in it; a list has no items. With `all` there
    /// are more texts. `script` is the formula of the run, and `known` are the
    /// texts the program writes.
    fn chosen(
        &mut self,
        places: &[Place<'_>],
        made: &[Made<'_>],
        (script, known): (&str, &[String]),
        all: bool,
    ) -> Vec<String> {
        let mut found = Vec::new();
        let mut of = |step: &Step<'_>, params: &[Sym]| {
            let types = step.function.refined.params.iter().zip(params);
            for (ty, sym) in types.skip(usize::from(!step.create)) {
                unwritten_in(self.program, ty, sym, &mut found);
            }
        };
        for place in places {
            (place.steps.iter().zip(&place.params)).for_each(|(step, params)| of(step, params));
        }
        made.iter().for_each(|m| of(&m.constructor, &m.params));
        // Where one text is written, no other is shown by its number.
        let written = |(kind, _): &(Kind, String)| matches!(kind, Kind::Date | Kind::Instant);
        let texts = self.reads_texts() || found.iter().any(written);
        found.retain(|(kind, _)| texts || *kind != Kind::Text);
        let texts_of = |kind: Kind| -> BTreeSet<String> {
            let known = |fits: fn(&str) -> bool| -> Vec<&String> {
                known.iter().filter(|text| fits(text)).collect()
            };
            match kind {
                Kind::Date => moments(DATE, &known(entia_check::dates::is_date), &[DAY], all),
                Kind::Instant => moments(
                    INSTANT,
                    &known(entia_check::dates::is_instant),
                    &[1, DAY],
                    all,
                ),
                _ => {
                    let more: &[&str] = if all { &MORE_TEXTS } else { &[] };
                    let lengths = if all {
                        texts_as_long(script)
                    } else {
                        Vec::new()
                    };
                    (TEXTS.iter().chain(more).map(ToString::to_string))
                        .chain(lengths)
                        .chain(known(|_| true).into_iter().cloned())
                        .collect()
                }
            }
            .into_iter()
            .collect()
        };
        let (texts, dates, instants) = (
            texts_of(Kind::Text),
            texts_of(Kind::Date),
            texts_of(Kind::Instant),
        );
        let mut out = Vec::new();
        for (kind, term) in found {
            let texts = match kind {
                Kind::Count => {
                    out.push(format!("(= {term} 0)"));
                    continue;
                }
                Kind::Text => &texts,
                Kind::Date => &dates,
                Kind::Instant => &instants,
            };
            let one: Vec<String> = (texts.iter())
                .map(|text| format!("(= {term} {})", self.text(text)))
                .collect();
            out.push(format!("(or false {})", one.join(" ")));
        }
        out
    }

    /// A call of a run as Entia writes it in a command: `let account :=
    /// Account.open("a", 1, 0)` for the constructor, `account.freeze()`
    /// for an action. An entity a constructor makes for an argument is
    /// made by its own call first, as a command makes it (SPEC.md
    /// §7.16.2): `let orderLine1 := OrderLine.create("L1", 1, 1)`, then
    /// `order.addLine(orderLine1)`; `lets` numbers those across the run.
    fn call_of(
        &self,
        step: &Step<'_>,
        params: &[Sym],
        made: &[Made<'_>],
        model: &str,
        lets: &mut usize,
    ) -> Vec<Call> {
        let owner = self.owner(step.owner).name;
        let (mut calls, arguments, texts) = self.arguments(step, params, made, model, lets);
        let action = step.name();
        let variable = lower_first(owner);
        let text = match step.create {
            true => format!("let {variable} := {owner}.{action}({})", texts.join(", ")),
            false => format!("{variable}.{action}({})", texts.join(", ")),
        };
        calls.push(Call {
            action: format!("{owner}.{action}"),
            arguments,
            text,
        });
        calls
    }

    /// What a call is given: the calls that make the entities among it,
    /// the arguments by name, and as they are written.
    fn arguments(
        &self,
        step: &Step<'_>,
        params: &[Sym],
        made: &[Made<'_>],
        model: &str,
        lets: &mut usize,
    ) -> (Vec<Call>, Vec<ExampleValue>, Vec<String>) {
        let mut calls = Vec::new();
        let mut arguments = Vec::new();
        let mut texts = Vec::new();
        let given = step.function.params.iter().zip(params);
        for (param, sym) in given.skip(usize::from(!step.create)) {
            if let Some((before, value)) = self.given(&param.ty, sym, made, model, lets) {
                texts.push(value.clone());
                arguments.push(ExampleValue {
                    name: param.name.clone(),
                    value,
                });
                calls.extend(before);
            } else {
                texts.push(param.name.clone());
                self.leaves(sym, &param.name, model, &mut arguments);
            }
        }
        (calls, arguments, texts)
    }

    /// An argument as a command writes it, after the calls that make the
    /// entities in it; `None` for one without a one-line literal.
    fn given(
        &self,
        ty: &Ty,
        sym: &Sym,
        made: &[Made<'_>],
        model: &str,
        lets: &mut usize,
    ) -> Option<(Vec<Call>, String)> {
        if let Some(value) = self.render(sym, model) {
            return Some((Vec::new(), value));
        }
        match (ty, sym) {
            (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => {
                self.given(base, sym, made, model, lets)
            }
            (_, Sym::Entity { .. }) => self.made_by(sym, made, model, lets),
            (Ty::Option(of), Sym::Option { value, .. }) => self.given(of, value, made, model, lets),
            (Ty::List(of), Sym::List(items)) => {
                let mut calls = Vec::new();
                let mut texts = Vec::new();
                for item in items.iter() {
                    let (before, text) = self.given(of, item, made, model, lets)?;
                    calls.extend(before);
                    texts.push(text);
                }
                Some((calls, format!("[{}]", texts.join(", "))))
            }
            (_, Sym::Record(index, fields)) => {
                let index = *index;
                let value = &self.program.values[index];
                let mut calls = Vec::new();
                let mut text = format!("{} {{\n", value.name);
                for (k, (field, sym)) in value.fields.iter().zip(fields).enumerate() {
                    let one = self.program.boxed.field(index, k);
                    let (ty, sym) = boxed::written(one, &field.ty, sym)?;
                    let (before, given) = self.given(ty, sym, made, model, lets)?;
                    calls.extend(before);
                    let given = given.replace('\n', "\n    ");
                    let _ = writeln!(text, "    {} := {given}", field.name);
                }
                Some((calls, format!("{text}}}")))
            }
            (Ty::Choice(name), Sym::Choice { tag, cases }) => {
                let case = value_of(model, tag)?.parse::<usize>().ok()?;
                let choice = self.choice_index(name);
                let ty = &self.program.choices[choice].cases[case];
                let one = self.program.boxed.case(choice, case);
                let (ty, sym) = boxed::written(one, ty, cases.get(case)?)?;
                self.given(ty, sym, made, model, lets)
            }
            _ => None,
        }
    }

    /// A value of a model as Entia writes it; `None` for one it has no
    /// one-line literal for.
    fn render(&self, sym: &Sym, model: &str) -> Option<String> {
        let value = |term: &str| value_of(model, term);
        Some(match sym {
            Sym::Bool(t) => value(t).unwrap_or_else(|| "false".to_string()),
            Sym::Int(t) => value(t).map_or_else(|| "0".to_string(), |v| shown_value(&v)),
            Sym::Dec(t) => {
                let v = value(t).map_or_else(|| "0.0".to_string(), |v| shown_value(&v));
                match v.contains('.') {
                    true => v,
                    false => format!("{v}.0"),
                }
            }
            Sym::Text(t) => {
                let code = value(t).unwrap_or_else(|| "0".to_string());
                match self.texts.iter().find(|(_, id)| id.to_string() == code) {
                    Some((text, _)) => entia_check::texts::literal(text),
                    None => format!("\"text {}\"", shown_value(&code)),
                }
            }
            Sym::Option { some, value: inner } => match value(some).as_deref() {
                Some("true") => self.render(inner, model)?,
                _ => "none".to_string(),
            },
            Sym::Items(count, _) if value(count).is_none_or(|n| n == "0") => "[]".to_string(),
            _ => return None,
        })
    }

    /// The call of the constructor that makes an entity in the model, as
    /// a `let` of its own after those of what it is given, and its name.
    fn made_by(
        &self,
        sym: &Sym,
        made: &[Made<'_>],
        model: &str,
        lets: &mut usize,
    ) -> Option<(Vec<Call>, String)> {
        let way = made
            .iter()
            .find(|m| m.entity == *sym && value_of(model, &m.flag).as_deref() == Some("true"))?;
        let entity = self.owner(way.constructor.owner).name;
        let (mut calls, arguments, texts) =
            self.arguments(&way.constructor, &way.params, made, model, lets);
        *lets += 1;
        let variable = format!("{}{}", lower_first(entity), lets);
        let called = format!("{entity}.{}", way.constructor.name());
        if way.constructor.declared() {
            calls.push(Call {
                text: format!("let {variable} := {called}({})", texts.join(", ")),
                action: called,
                arguments,
            });
        }
        Some((calls, variable))
    }

    /// The parts of a value that has no one-line literal, as `name =
    /// value` (SPEC.md §7.44.4).
    fn leaves(&self, sym: &Sym, name: &str, model: &str, out: &mut Vec<ExampleValue>) {
        match sym {
            Sym::Record(value, fields) => {
                let names = &self.program.values[*value].fields;
                for (k, (field, sym)) in names.iter().zip(fields).enumerate() {
                    let one = self.program.boxed.field(*value, k);
                    if let Some((_, sym)) = boxed::written(one, &field.ty, sym) {
                        self.leaves(sym, &format!("{name}.{}", field.name), model, out);
                    }
                }
            }
            Sym::Entity { entity, fields, .. } => {
                let decl = self.owner(*entity);
                for (field, sym) in decl.fields.iter().zip(fields) {
                    self.leaves(sym, &format!("{name}.{}", field.name), model, out);
                }
            }
            Sym::Items(count, _) => out.push(ExampleValue {
                name: format!("count({name})"),
                value: value_of(model, count).unwrap_or_else(|| "0".to_string()),
            }),
            other => {
                if let Some(value) = self.render(other, model) {
                    out.push(ExampleValue {
                        name: name.to_string(),
                        value,
                    });
                }
            }
        }
    }
}

fn lower_first(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) => first.to_lowercase().chain(chars).collect(),
        None => String::new(),
    }
}

/// `name`, with a number where it is a word of the language, one of `used` or a
/// function: a name of a lambda must not hide them (SPEC.md §7.17.2, §7.39).
pub(super) fn free_name(program: &Program, name: &str, used: &[String]) -> String {
    let free = |name: &String| {
        !entia_check::names::is_keyword(name)
            && !used.contains(name)
            && !(program.functions.iter())
                .any(|f| f.name.split(['.', '<', '(']).next() == Some(name))
    };
    let numbered = (2..).map(|n| format!("{name}{n}"));
    (std::iter::once(name.to_string()).chain(numbered))
        .find(free)
        .expect("a number that is free")
}

/// What is a name in the bodies and rules of `owner`: its fields and its states.
pub(super) fn names_of(owner: &Owner<'_>) -> Vec<String> {
    let fields = owner.fields.iter().map(|f| f.name.clone());
    fields
        .chain(owner.dims.iter().map(|d| d.name.clone()))
        .collect()
}

/// The value a model gives a constant (`|name|` or a plain name); `None`
/// for a term that is not a constant.
fn value_of(model: &str, term: &str) -> Option<String> {
    let name = term.trim_matches('|');
    model.lines().find_map(|line| {
        let line = line.trim();
        let rest = line
            .strip_prefix(&format!("|{name}|"))
            .or_else(|| line.strip_prefix(name))?;
        Some(rest.strip_prefix(" -> ")?.trim().to_string())
    })
}

// ---- helper invariants ----------------------------------------------------

/// An invariant of a simple form, tried as a helper: `test`, or `states
/// implies test`.
#[derive(Clone, Debug)]
struct Candidate {
    states: Option<(usize, usize)>,
    test: Test,
}

#[derive(Clone, Debug)]
enum Test {
    /// `field op number`.
    Number(usize, &'static str, i64),
    /// `field op other`.
    Fields(usize, &'static str, usize),
    /// `field` or `not field`.
    Flag(usize, bool),
    /// `field is none` (true) or `field is not none` (false).
    Unset(usize, bool),
    /// `term op number`, where `term` is an `Int` the invariants of the
    /// aggregate write (a sum, a count), by its index among the terms.
    Term(usize, &'static str, i64),
    /// `field op term`.
    FieldTerm(usize, &'static str, usize),
    /// A `Bool` term the invariants write (`lines |> all(...)`), or `not`
    /// it.
    Holds(usize, bool),
    /// Which states go together.
    States(States),
    /// A part of what the solver found to rule the example out (SPEC.md
    /// §7.47.4).
    Lemma(Lemma),
}

/// Every entity down the lists `path` (the aggregate itself where there are
/// none) is in one of `states` of dimension `dim`; where `when` is, only
/// while what is that many lists down is in one of the states there.
#[derive(Clone, Debug, PartialEq)]
struct States {
    path: Vec<usize>,
    when: Option<(usize, usize, Vec<usize>)>,
    dim: usize,
    states: Vec<usize>,
}

/// `of` is in one of `states`.
fn in_states(owner: &Owner<'_>, dim: usize, states: &[usize]) -> Expr {
    let state = |s: &usize| Expr::Equal {
        ty: Ty::Int,
        left: Box::new(Expr::EntityState {
            of: Box::new(Expr::Param(0)),
            entity: owner.name.to_string(),
            dim,
        }),
        right: Box::new(Expr::Int(*s as i64)),
    };
    let mut each = states.iter().map(state);
    let first = each.next().expect("a state");
    each.fold(first, |a, b| Expr::Or(Box::new(a), Box::new(b)))
}

impl States {
    /// What it says of `owner`, `depth` lists down, as parameter 0.
    fn expr(&self, program: &Proving<'_>, owner: usize, depth: usize) -> Expr {
        let here = Owner::of(program, owner);
        let holds = match self.path.get(depth) {
            None => in_states(&here, self.dim, &self.states),
            Some(field) => {
                let entity = here.list(program, *field);
                let inner = self.expr(program, entity, depth + 1);
                steps::every_item(program, owner, *field, inner)
            }
        };
        match &self.when {
            Some((at, dim, states)) if *at == depth => {
                Expr::Implies(Box::new(in_states(&here, *dim, states)), Box::new(holds))
            }
            _ => holds,
        }
    }

    /// As Entia writes it: `owner` is `ways`, one entity down each list,
    /// called by their names, the aggregate itself where there are none. `None`
    /// where it says that there is no such owner: no state is left for it.
    fn text(&self, program: &Proving<'_>, owner: usize, ways: &[String]) -> Option<String> {
        let depth = ways.len();
        let name = ways.last().map(|n| format!("{n}.")).unwrap_or_default();
        let here = Owner::of(program, owner);
        // `opposite`: that it is in none of them.
        let one_of = |dim: usize, states: &[usize], opposite: bool| {
            let dim = &here.dims[dim];
            let names = |of: &[usize]| {
                let names: Vec<&str> = of.iter().map(|s| dim.states[*s].name.as_str()).collect();
                names.join(" or ")
            };
            let others: Vec<usize> = (0..dim.states.len())
                .filter(|s| !states.contains(s))
                .collect();
            let (not, states) = match others.len() == 1 && states.len() > 1 {
                true => (!opposite, &others[..]),
                false => (opposite, states),
            };
            let is = if not { "is not" } else { "is" };
            format!("{name}{} {is} {}", dim.name, names(states))
        };
        let holds = match self.path.get(depth) {
            None => (!self.states.is_empty()).then(|| one_of(self.dim, &self.states, false)),
            Some(field) => {
                let list = &here.fields[*field].name;
                let entity = here.list(program, *field);
                let entity_name = Owner::of(program, entity).name;
                let item = free_name(
                    program,
                    &lower_first(entity_name),
                    &[ways, &names_of(&here)].concat(),
                );
                let inner = self.text(
                    program,
                    entity,
                    &[ways, std::slice::from_ref(&item)].concat(),
                );
                Some(match inner {
                    Some(inner) => format!("{name}{list} |> all(lambda {item} => {inner})"),
                    None => format!("count({name}{list}) = 0"),
                })
            }
        };
        match &self.when {
            Some((at, dim, states)) if *at == depth => {
                let when = |opposite| one_of(*dim, states, opposite);
                Some(match holds {
                    Some(holds) => format!("{} implies {holds}", when(false)),
                    None => when(true),
                })
            }
            _ => holds,
        }
    }

    /// Every way of the form in which one state is ruled out: each step may
    /// keep some of them and not others.
    fn all(program: &Proving<'_>, owner: usize) -> Vec<States> {
        let mut out = Vec::new();
        // Down each path of lists, what is on the way to its end.
        let mut ways: Vec<(Vec<usize>, Vec<usize>)> = vec![(Vec::new(), vec![owner])];
        while let Some((path, way)) = ways.pop() {
            let end = Owner::of(program, way[way.len() - 1]);
            for (field, entity) in end.lists(program) {
                ways.push((
                    path.iter().copied().chain([field]).collect(),
                    way.iter().copied().chain([entity]).collect(),
                ));
            }
            let mut whens = vec![None];
            for (at, owner) in way.iter().enumerate() {
                for (dim, d) in Owner::of(program, *owner).dims.iter().enumerate() {
                    whens.extend((0..d.states.len()).map(|s| Some((at, dim, vec![s]))));
                }
            }
            for (dim, d) in end.dims.iter().enumerate() {
                for when in &whens {
                    if matches!(when, Some((at, own, _)) if (*at, *own) == (path.len(), dim)) {
                        continue;
                    }
                    for out_of in 0..d.states.len() {
                        out.push(States {
                            path: path.clone(),
                            when: when.clone(),
                            dim,
                            states: (0..d.states.len()).filter(|s| *s != out_of).collect(),
                        });
                    }
                }
            }
        }
        out.retain(|s| !s.states.is_empty());
        out.truncate(CANDIDATES);
        out
    }

    /// What all of `these` say, in as few as say it: those that differ in
    /// the states they rule out are one. The last says most.
    fn joined(these: Vec<States>) -> Vec<States> {
        let mut out: Vec<States> = Vec::new();
        for one in these {
            let same =
                |s: &&mut States| (&s.path, &s.when, s.dim) == (&one.path, &one.when, one.dim);
            match out.iter_mut().find(same) {
                Some(s) => s.states.retain(|k| one.states.contains(k)),
                None => out.push(one),
            }
        }
        out.sort_by_key(|s| (s.when.is_some(), s.states.len()));
        out.reverse();
        out
    }

    /// `these`, where those that say the same in several states are one.
    fn shortest(these: Vec<States>) -> Vec<States> {
        let mut out: Vec<States> = Vec::new();
        for mut one in these {
            let same = |s: &&mut States| {
                (&s.path, s.dim, &s.states) == (&one.path, one.dim, &one.states)
                    && match (&s.when, &one.when) {
                        (Some((at, dim, _)), Some((at2, dim2, _))) => (at, dim) == (at2, dim2),
                        (a, b) => a == b,
                    }
            };
            match out.iter_mut().find(same) {
                Some(s) => {
                    if let (Some((_, _, all)), Some((_, _, more))) = (&mut s.when, &mut one.when) {
                        all.append(more);
                        all.sort_unstable();
                        all.dedup();
                    }
                }
                None => out.push(one),
            }
        }
        out
    }
}

/// A term the invariants of an aggregate write, over its fields only: an
/// expression, and how Entia writes it.
#[derive(Clone, Debug)]
struct Term {
    expr: Expr,
    text: String,
}

/// What the helpers are made of.
struct Forms {
    terms: Vec<Term>,
}

/// An aggregate between two steps with the terms of `Forms` worked out
/// on it once each.
struct At<'s> {
    state: &'s Sym,
    fields: &'s [Sym],
    tags: &'s [String],
    values: Vec<Option<Sym>>,
}

impl<'s> At<'s> {
    fn new(state: &'s Sym) -> At<'s> {
        let Sym::Entity { fields, tags, .. } = state else {
            unreachable!("an aggregate, not {state:?}")
        };
        At {
            state,
            fields,
            tags,
            values: Vec::new(),
        }
    }
}

impl Candidate {
    fn term(&self, unit: &mut Unit<'_>, forms: &Forms, at: &mut At<'_>) -> Option<String> {
        let (state, fields, tags) = (at.state, at.fields, at.tags);
        let int = |f: usize| match &fields[f] {
            Sym::Int(t) => t.clone(),
            other => unreachable!("an Int field is {other:?}"),
        };
        let number = |n: i64| match n < 0 {
            true => format!("(- {})", n.unsigned_abs()),
            false => n.to_string(),
        };
        let mut value = |unit: &mut Unit<'_>, k: usize| {
            if at.values.len() <= k {
                at.values.resize(k + 1, None);
            }
            if at.values[k].is_none() {
                let env = Env {
                    params: vec![state.clone()],
                    lets: Vec::new(),
                    function: None,
                    runs: false,
                };
                at.values[k] = Some(unit.eval(&env, &forms.terms[k].expr, None));
            }
            at.values[k].clone().expect("worked out")
        };
        let test = match &self.test {
            Test::Number(f, op, n) => format!("({op} {} {})", int(*f), number(*n)),
            Test::Fields(f, op, g) => format!("({op} {} {})", int(*f), int(*g)),
            Test::Flag(f, value) => match &fields[*f] {
                Sym::Bool(t) if *value => t.clone(),
                Sym::Bool(t) => format!("(not {t})"),
                other => unreachable!("a Bool field is {other:?}"),
            },
            Test::Unset(f, none) => match &fields[*f] {
                Sym::Option { some, .. } if *none => format!("(not {some})"),
                Sym::Option { some, .. } => some.clone(),
                other => unreachable!("an option field is {other:?}"),
            },
            Test::Term(k, op, n) => match value(unit, *k) {
                Sym::Int(t) => format!("({op} {t} {})", number(*n)),
                _ => return None,
            },
            Test::FieldTerm(f, op, k) => match value(unit, *k) {
                Sym::Int(t) => format!("({op} {} {t})", int(*f)),
                _ => return None,
            },
            Test::Holds(k, truth) => match value(unit, *k) {
                Sym::Bool(t) if *truth => t,
                Sym::Bool(t) => format!("(not {t})"),
                _ => return None,
            },
            Test::States(states) => {
                let Sym::Entity { entity, .. } = state else {
                    unreachable!("an aggregate, not {state:?}")
                };
                let env = Env {
                    params: vec![state.clone()],
                    lets: Vec::new(),
                    function: None,
                    runs: false,
                };
                let expr = states.expr(unit.program, *entity, 0);
                unit.boolean(&env, &expr, None)
            }
            Test::Lemma(lemma) => {
                let (parts, _) = any::flat_state(unit, state)?;
                any::instantiate(&lemma.smt, &parts)?
            }
        };
        Some(match self.states {
            Some((d, s)) => format!("(=> (= {} {s}) {test})", tags[d]),
            None => test,
        })
    }

    /// Whether `other` is this comparison with `=` in place of `>=` or
    /// `<=`.
    fn equal_twin(&self, other: &Candidate) -> bool {
        if self.states != other.states {
            return false;
        }
        let ordered = |op: &str| op == ">=" || op == "<=";
        match (&self.test, &other.test) {
            (Test::Number(f, o, n), Test::Number(g, "=", m)) => ordered(o) && f == g && n == m,
            (Test::Fields(f, o, a), Test::Fields(g, "=", b)) => ordered(o) && f == g && a == b,
            (Test::Term(t, o, n), Test::Term(u, "=", m)) => ordered(o) && t == u && n == m,
            (Test::FieldTerm(f, o, t), Test::FieldTerm(g, "=", u)) => {
                ordered(o) && f == g && t == u
            }
            _ => false,
        }
    }

    /// As Entia writes it.
    fn text(&self, program: &Proving<'_>, owner: usize, forms: &Forms) -> String {
        let aggregate = &Owner::of(program, owner);
        let field = |f: usize| aggregate.fields[f].name.clone();
        let op = |op: &str| match op {
            ">=" => ">=",
            "<=" => "<=",
            _ => "=",
        };
        let test = match &self.test {
            Test::Number(f, o, n) => format!("{} {} {n}", field(*f), op(o)),
            Test::Fields(f, o, g) => format!("{} {} {}", field(*f), op(o), field(*g)),
            Test::Flag(f, true) => field(*f),
            Test::Flag(f, false) => format!("not {}", field(*f)),
            Test::Unset(f, true) => format!("{} is none", field(*f)),
            Test::Unset(f, false) => format!("{} is not none", field(*f)),
            Test::Term(k, o, n) => format!("{} {} {n}", forms.terms[*k].text, op(o)),
            Test::FieldTerm(f, o, k) => format!("{} {} {}", field(*f), op(o), forms.terms[*k].text),
            Test::Holds(k, true) => forms.terms[*k].text.clone(),
            Test::Holds(k, false) => format!("not ({})", forms.terms[*k].text),
            Test::States(states) => (states.text(program, owner, &[])).unwrap_or("false".into()),
            Test::Lemma(lemma) => lemma.text.clone(),
        };
        match self.states {
            Some((d, s)) => {
                let dim = &aggregate.dims[d];
                format!("{} is {} implies {test}", dim.name, dim.states[s].name)
            }
            None => test,
        }
    }
}

/// Every object of the run form's JSON (SPEC.md §11.3) inside `value`.
pub(super) fn objects<'v>(
    value: &'v serde_json::Value,
    out: &mut Vec<&'v serde_json::Map<String, serde_json::Value>>,
) {
    match value {
        serde_json::Value::Object(map) => {
            out.push(map);
            for v in map.values() {
                objects(v, out);
            }
        }
        serde_json::Value::Array(items) => {
            for v in items {
                objects(v, out);
            }
        }
        _ => {}
    }
}

/// The run form of `value` as JSON.
fn json(value: &impl serde::Serialize) -> serde_json::Value {
    serde_json::to_value(value).unwrap_or(serde_json::Value::Null)
}

/// The numbers the aggregate's invariants and steps are written with, and
/// 0 and 1; not those that are the index of a state.
fn numbers(aggregate: &Owner<'_>) -> Vec<i64> {
    fn walk(value: &serde_json::Value, out: &mut Vec<i64>) {
        match value {
            serde_json::Value::Object(map) => {
                let state = |v: &serde_json::Value| v.get("entityState").is_some();
                if map.values().any(|v| v.get("left").is_some_and(state)) {
                    return;
                }
                out.extend(map.get("int").and_then(|n| n.as_i64()));
                map.values().for_each(|v| walk(v, out));
            }
            serde_json::Value::Array(items) => items.iter().for_each(|v| walk(v, out)),
            _ => {}
        }
    }
    let mut all = Vec::new();
    if let Some(bodies) = aggregate.bodies {
        walk(&json(bodies), &mut all);
    }
    let mut out = vec![0, 1];
    for n in all {
        if !out.contains(&n) && n.unsigned_abs() <= 1_000_000 && out.len() < 8 {
            out.push(n);
        }
    }
    out
}

/// The fields the helpers are about: those the invariant reads.
fn read_fields(goal: &Kept<'_>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut all = Vec::new();
    let rule = json(&goal.rule.expr);
    objects(&rule, &mut all);
    for read in all.iter().filter_map(|o| o.get("aggregateField")) {
        if read.get("of").and_then(|of| of.get("param")?.as_u64()) == Some(0) {
            out.extend(
                read.get("field")
                    .and_then(|f| f.as_u64())
                    .map(|f| f as usize),
            );
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Whether `e` reads only the aggregate, parameter 0, and no `let`.
fn over_fields(e: &Expr) -> bool {
    let mut all = Vec::new();
    let json = json(e);
    objects(&json, &mut all);
    all.iter().all(|o| {
        o.get("param")
            .and_then(|p| p.as_u64())
            .is_none_or(|p| p == 0)
            && !o.contains_key("let")
    })
}

/// The parts of an expression, as far as the terms of helpers go.
fn parts(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::At { of, .. }
        | Expr::Some(of)
        | Expr::Not(of)
        | Expr::Neg { of, .. }
        | Expr::ListCount(of)
        | Expr::IsNone(of)
        | Expr::IsCase { of, .. }
        | Expr::Held(of)
        | Expr::Length(of) => vec![of],
        Expr::Arith { left, right, .. }
        | Expr::Order { left, right, .. }
        | Expr::TextBefore { left, right, .. }
        | Expr::Equal { left, right, .. } => vec![left, right],
        Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => vec![a, b],
        Expr::Else { of, otherwise, .. } => vec![of, otherwise],
        Expr::Call { args, .. } => args.iter().collect(),
        _ => Vec::new(),
    }
}

/// Without the marks of places.
fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::At { of, .. } => bare(of),
        other => other,
    }
}

/// The type a term is, `Int` or `Bool`; `None` for others.
fn term_type(program: &Proving<'_>, e: &Expr) -> Option<bool> {
    match bare(e) {
        Expr::ListCount(_) => Some(false),
        Expr::Arith { dec: false, .. } => Some(false),
        Expr::Call { function, .. } => match &program.functions[*function].result {
            Ty::Int => Some(false),
            Ty::Bool => Some(true),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a term is worth a helper: it reads a list or calls a function.
fn rich(e: &Expr) -> bool {
    match bare(e) {
        Expr::ListCount(_) | Expr::Call { .. } => true,
        other => parts(other).into_iter().any(rich),
    }
}

/// What `e` asks of, where it is one test with `is` (true) or `is not`: the
/// cases it names. `None` for another expression.
fn tested<'e>(program: &'e Proving<'_>, e: &'e Expr) -> Option<(&'e Expr, Vec<&'e str>, bool)> {
    match bare(e) {
        Expr::IsNone(of) => Some((bare(of), vec!["none"], true)),
        Expr::IsCase { of, choice, case } => {
            let name = &program.choices[*choice].names[*case];
            Some((bare(of), vec![name], true))
        }
        Expr::Call { function, args, .. } => {
            match (&program.functions[*function].role, &args[..]) {
                (Role::Tests(refinement), [of]) => {
                    Some((bare(of), vec![entia_diagnostics::written(refinement)], true))
                }
                _ => None,
            }
        }
        Expr::Not(of) => tested(program, of).map(|(of, names, is)| (of, names, !is)),
        Expr::Or(a, b) => match (tested(program, a)?, tested(program, b)?) {
            ((of, mut names, true), (other, more, true)) if of == other => {
                names.extend(more);
                Some((of, names, true))
            }
            _ => None,
        },
        _ => None,
    }
}

/// What the parameters and the let slots of an expression are called.
#[derive(Default)]
pub(super) struct Called<'a> {
    pub(super) params: &'a [String],
    /// Empty for one without a name.
    pub(super) lets: &'a [String],
    /// What else is a name there.
    pub(super) others: &'a [String],
}

impl Called<'_> {
    fn all(&self) -> Vec<String> {
        [self.params, self.lets, self.others].concat()
    }
}

/// How Entia writes `e`, whose parameters and slots are called `names`; `None` for what
/// this does not write.
pub(super) fn expr_text(program: &Proving<'_>, names: &Called<'_>, e: &Expr) -> Option<String> {
    let inner = |e: &Expr| -> Option<String> {
        let text = expr_text(program, names, e)?;
        Some(match bare(e) {
            Expr::Arith { .. }
            | Expr::Order { .. }
            | Expr::TextBefore { .. }
            | Expr::Equal { .. }
            | Expr::And(..)
            | Expr::Or(..)
            | Expr::Implies(..)
            | Expr::Not(_)
            | Expr::IsNone(_)
            | Expr::IsCase { .. }
            | Expr::Else { .. }
            | Expr::With { .. } => format!("({text})"),
            Expr::Call { function, .. }
                if program.functions[*function].path.contains(".operator.") =>
            {
                format!("({text})")
            }
            _ => text,
        })
    };
    // Where what is read of it is written after it.
    let whole = |e: &Expr| -> Option<String> {
        let text = inner(e)?;
        Some(match text.contains("|>") && !text.starts_with('(') {
            true => format!("({text})"),
            false => text,
        })
    };
    let texts = |all: &mut dyn Iterator<Item = &Expr>| -> Option<Vec<String>> {
        all.map(|e| expr_text(program, names, e)).collect()
    };
    let set = |of: &[entia_check::core::Field],
               fields: &mut dyn Iterator<Item = (usize, &Expr)>| {
        let fields = fields.map(|(k, e)| {
            let value = expr_text(program, names, e)?;
            Some(format!("{} := {value}", of.get(k)?.name))
        });
        fields.collect::<Option<Vec<_>>>().map(|f| f.join(", "))
    };
    // One test with `is` or `is not` (SPEC.md §7.61.1).
    if let Some((of, names, is)) = tested(program, e) {
        let is = if is { "is" } else { "is not" };
        return Some(format!("{} {is} {}", inner(of)?, names.join(" or ")));
    }
    if let Expr::Equal { left, right, .. } = bare(e)
        && let (Expr::EntityState { of, entity, dim }, Expr::Int(state)) = (bare(left), bare(right))
    {
        let owner = Owner::of(program, Owner::index(program, entity));
        let dim = owner.dims.get(*dim)?;
        let state = &dim.states.get(usize::try_from(*state).ok()?)?.name;
        return Some(match whole(of)?.as_str() {
            "" => format!("{} is {state}", dim.name),
            of => format!("{of}.{} is {state}", dim.name),
        });
    }
    Some(match bare(e) {
        Expr::Bool(b) => b.to_string(),
        Expr::Int(n) => n.to_string(),
        Expr::Dec(d) => d.clone(),
        Expr::Text(text) => entia_check::texts::literal(text),
        Expr::None { .. } => "none".to_string(),
        // An option is read as what it holds, where a test told that it holds something,
        // and is written as that; so is a choice, and what fits a shape.
        Expr::Some(of) | Expr::Held(of) | Expr::Case { of, .. } | Expr::CaseOf { of, .. } => {
            expr_text(program, names, of)?
        }
        Expr::Shape { of, .. } => expr_text(program, names, of)?,
        Expr::Length(of) => format!("length({})", expr_text(program, names, of)?),
        Expr::Trim(of) => format!("trim({})", expr_text(program, names, of)?),
        Expr::IsInt(of) => format!("isInt({})", expr_text(program, names, of)?),
        Expr::ToInt(of, _) => format!("toInt({})", expr_text(program, names, of)?),
        Expr::Remainder(a, b, _) => {
            format!(
                "remainder({})",
                texts(&mut [&**a, &**b].into_iter())?.join(", ")
            )
        }
        Expr::Else { of, otherwise, .. } => format!("{} else {}", inner(of)?, inner(otherwise)?),
        Expr::List { items, .. } => format!("[{}]", texts(&mut items.iter())?.join(", ")),
        Expr::ListAppend { of, item, .. } => {
            let item = expr_text(program, names, item)?;
            format!("{} |> append({item})", inner(of)?)
        }
        // What `all` says, read as that of each item.
        Expr::ListAll { of, item, .. } => {
            let mut around = names.all();
            let name = free_name(program, "item", &around);
            around.push(name.clone());
            let within: Vec<String> = std::iter::once(&name)
                .chain(names.params)
                .cloned()
                .collect();
            let named = Called {
                params: &within,
                lets: names.lets,
                others: &around,
            };
            let item = expr_text(program, &named, item)?;
            format!("{} |> all(lambda {name} => {item})", inner(of)?)
        }
        Expr::Record { value, fields, .. } => {
            let value = program.values.get(*value)?;
            // One that is made for a use of a type with others inside is not written so.
            if value.name.contains(['<', '.']) {
                return None;
            }
            let fields = set(&value.fields, &mut fields.iter().enumerate())?;
            format!("{} {{ {fields} }}", value.name)
        }
        Expr::With {
            base,
            value,
            fields,
            ..
        } => {
            let of = &program.values.get(*value)?.fields;
            let fields = set(of, &mut fields.iter().map(|(k, e)| (*k, e)))?;
            format!("{} with {{ {fields} }}", whole(base)?)
        }
        Expr::Field { of, value, field } => {
            let name = &program.values.get(*value)?.fields.get(*field)?.name;
            format!("{}.{name}", whole(of)?)
        }
        Expr::Param(k) => names.params.get(*k)?.clone(),
        Expr::Let(k) => names.lets.get(*k).filter(|name| !name.is_empty())?.clone(),
        Expr::ListAt { of, position, .. } => {
            let position = expr_text(program, names, position)?;
            format!("{} |> at({position})", inner(of)?)
        }
        Expr::Neg { of, .. } => format!("-{}", whole(of)?),
        Expr::Arith {
            op, left, right, ..
        } => {
            let op = match op {
                ArithOp::Add => "+",
                ArithOp::Sub => "-",
                ArithOp::Mul => "*",
            };
            format!("{} {op} {}", inner(left)?, inner(right)?)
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
            format!("{} {op} {}", inner(left)?, inner(right)?)
        }
        Expr::TextBefore { left, right, .. } => {
            format!("{} < {}", inner(left)?, inner(right)?)
        }
        Expr::Equal { left, right, .. } => format!("{} = {}", inner(left)?, inner(right)?),
        Expr::Not(of) => format!("not {}", inner(of)?),
        Expr::And(a, b) => format!("{} and {}", inner(a)?, inner(b)?),
        Expr::Or(a, b) => format!("{} or {}", inner(a)?, inner(b)?),
        Expr::Implies(a, b) => format!("{} implies {}", inner(a)?, inner(b)?),
        Expr::ListCount(of) => format!("count({})", expr_text(program, names, of)?),
        Expr::EntityField {
            of,
            entity: owner,
            field,
        }
        | Expr::AggregateField {
            of,
            aggregate: owner,
            field,
        } => {
            let owner = Owner::of(program, Owner::index(program, owner));
            let name = &owner.fields.get(*field)?.name;
            // The fields of the aggregate itself are read by their names.
            match whole(of)?.as_str() {
                "" => name.clone(),
                of => format!("{of}.{name}"),
            }
        }
        Expr::Call { function, args, .. } => call_text(program, names, *function, args)?,
        _ => return None,
    })
}

/// How Entia writes the call of `function` with `args`: `describe(price)`,
/// `list |> sum(lambda line => ...)`, `price + price`, `Money.zero`.
fn call_text(
    program: &Proving<'_>,
    names: &Called<'_>,
    function: usize,
    args: &[Expr],
) -> Option<String> {
    let callee = &program.functions[function];
    let name = &callee.name;
    // The name of its file: `describe.function.Money.entia`.
    let file = callee.path.rsplit('/').next()?.strip_suffix(".entia")?;
    // A constant, also a case of an enumeration.
    if args.is_empty() && !file.contains(".function") {
        return Some(name.clone());
    }
    if let Some((word, _)) = file.split_once(".operator.") {
        let (symbol, _) = entia_check::names::operator_of_word(word)?;
        let of = |e: &Expr| {
            let text = expr_text(program, names, e)?;
            Some(match text.contains(' ') {
                true => format!("({text})"),
                false => text,
            })
        };
        return Some(match args {
            [one] if symbol == "-" => format!("-{}", of(one)?),
            [one] => format!("{symbol} {}", of(one)?),
            [left, right] => format!("{} {symbol} {}", of(left)?, of(right)?),
            _ => return None,
        });
    }
    let (base, kinds) = file.split_once(".function")?;
    if !base.starts_with(char::is_lowercase) || base.contains('.') {
        return None;
    }
    // `sum<CartLine, Int>(Cart.aggregate.lambda1)`: what is given for its parameters that
    // take a function; what those read of what is around them is given last.
    let mut given = match name.rfind(">(").map(|k| k + 1).or(name.find('(')) {
        Some(open) => name.get(open + 1..name.len() - 1)?.split(", ").collect(),
        None => Vec::new(),
    }
    .into_iter();
    // Those are called `test.price`, for the parameter `test`.
    let held: Vec<(&str, &str)> = (callee.params.iter())
        .filter_map(|p| p.name.split_once('.'))
        .collect();
    let (own, around) = args.split_at(args.len().checked_sub(held.len())?);
    let mut held: Vec<_> = held.into_iter().zip(around).collect();
    let mut own = own.iter();
    let mut out = Vec::new();
    for kind in kinds.split('.').skip(1) {
        out.push(match kind {
            "function" => function_text(program, names, given.next()?, &mut held)?,
            _ => expr_text(program, names, own.next()?)?,
        });
    }
    if own.next().is_some() || given.next().is_some() || !held.is_empty() {
        return None;
    }
    let lambda = kinds.split('.').position(|kind| kind == "function");
    Some(match lambda {
        Some(2..) => format!("{} |> {base}({})", out[0], out[1..].join(", ")),
        _ => format!("{base}({})", out.join(", ")),
    })
}

/// How Entia writes the function `given`, a lambda or one with a name. What it reads of
/// what is around it is taken from the start of `held`.
fn function_text(
    program: &Proving<'_>,
    names: &Called<'_>,
    given: &str,
    held: &mut Vec<((&str, &str), &Expr)>,
) -> Option<String> {
    if !given.contains(".lambda") {
        return (!given.contains(['.', '<', '('])).then(|| given.to_string());
    }
    let lambda = program.functions.iter().find(|f| f.name == given)?;
    let [FnStmt::Return(body)] = lambda.body.as_slice() else {
        return None;
    };
    // After its own names it has those.
    let of = held.first().map(|((of, _), _)| *of);
    let many = (held.iter())
        .take_while(|((other, _), _)| Some(*other) == of)
        .count();
    let own = lambda.params.len().checked_sub(many).filter(|own| {
        let last = lambda.params[*own..].iter().map(|p| p.name.as_str());
        last.eq(held[..many].iter().map(|((_, name), _)| *name))
    });
    let (own, many) = match own {
        Some(own) => (own, many),
        None => (lambda.params.len(), 0),
    };
    let mut around = names.all();
    let mut within = Vec::new();
    for param in &lambda.params[..own] {
        let name = free_name(program, &param.name, &around);
        around.push(name.clone());
        within.push(name);
    }
    let own: String = within
        .iter()
        .map(|name| format!(" {name}"))
        .collect::<Vec<_>>()
        .join(",");
    for (_, e) in held.drain(..many) {
        let text = expr_text(program, names, e)?;
        within.push(match text.contains(' ') {
            true => format!("({text})"),
            false => text,
        });
    }
    let named = Called {
        params: &within,
        lets: &[],
        others: &around,
    };
    let body = expr_text(program, &named, body)?;
    Some(format!("lambda{own} => {body}"))
}

/// The `Int` and `Bool` terms over the aggregate's fields that its
/// invariants write and that read a list or call a function (`count(lines)`,
/// `lines |> sum(lambda line => line.price)`, `lines |> all(...)`), and the
/// count of each of its lists.
fn written_terms(program: &Proving<'_>, aggregate: &Owner<'_>) -> Vec<Term> {
    let named = Called {
        params: &[String::new()],
        lets: &[],
        others: &names_of(aggregate),
    };
    let mut out: Vec<Term> = Vec::new();
    let mut push = |expr: &Expr| {
        let Some(text) = expr_text(program, &named, expr) else {
            return;
        };
        if !out.iter().any(|t| t.text == text) {
            out.push(Term {
                expr: expr.clone(),
                text,
            });
        }
    };
    for (field, f) in aggregate.fields.iter().enumerate() {
        if matches!(f.ty, Ty::List(_)) {
            push(&Expr::ListCount(Box::new(Expr::AggregateField {
                of: Box::new(Expr::Param(0)),
                aggregate: aggregate.name.to_string(),
                field,
            })));
        }
    }
    fn walk<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
        out.push(e);
        for part in parts(e) {
            walk(part, out);
        }
    }
    for rule in aggregate.rules() {
        let mut all = Vec::new();
        walk(&rule.expr, &mut all);
        for e in all {
            if term_type(program, e).is_some() && rich(e) && over_fields(e) {
                push(bare(e));
            }
        }
    }
    out
}

fn candidates(
    program: &Proving<'_>,
    aggregate: &Owner<'_>,
    goal: &Kept<'_>,
    forms: &Forms,
    lemmas: &[Lemma],
) -> Vec<Candidate> {
    let read = read_fields(goal);
    let types: Vec<Ty> = (0..aggregate.fields.len())
        .map(|k| aggregate.field_type(k))
        .collect();
    let base = |ty: &Ty| -> Ty {
        let mut ty = ty.clone();
        while let Ty::Refined { base, .. } | Ty::Identity { base, .. } = ty {
            ty = *base;
        }
        ty
    };
    // The fields the invariant reads first, then the others.
    let mut order: Vec<usize> = read.clone();
    order.extend((0..aggregate.fields.len()).filter(|f| !read.contains(f)));
    order.retain(|&f| f != aggregate.key);
    let ints: Vec<usize> = order
        .iter()
        .copied()
        .filter(|&f| base(&types[f]) == Ty::Int)
        .collect();
    let flags: Vec<usize> = order
        .iter()
        .copied()
        .filter(|&f| base(&types[f]) == Ty::Bool)
        .collect();
    let options: Vec<usize> = order
        .iter()
        .copied()
        .filter(|&f| matches!(base(&types[f]), Ty::Option(_)))
        .collect();
    let numbers = numbers(aggregate);
    let mut tests = Vec::new();
    // What the solver found first: each is a whole helper.
    for lemma in lemmas {
        tests.push(Test::Lemma(lemma.clone()));
    }
    for &f in &ints {
        for &n in &numbers {
            for op in [">=", "<=", "="] {
                tests.push(Test::Number(f, op, n));
            }
        }
        for &g in ints.iter().filter(|&&g| g > f) {
            for op in [">=", "<=", "="] {
                tests.push(Test::Fields(f, op, g));
            }
        }
    }
    for &f in &flags {
        tests.push(Test::Flag(f, true));
        tests.push(Test::Flag(f, false));
    }
    for &f in &options {
        tests.push(Test::Unset(f, true));
        tests.push(Test::Unset(f, false));
    }
    for (k, term) in forms.terms.iter().enumerate() {
        match term_type(program, &term.expr) {
            Some(true) => {
                tests.push(Test::Holds(k, true));
                tests.push(Test::Holds(k, false));
            }
            Some(false) => {
                for &n in &numbers {
                    for op in [">=", "<=", "="] {
                        tests.push(Test::Term(k, op, n));
                    }
                }
                for &f in &ints {
                    for op in [">=", "<=", "="] {
                        tests.push(Test::FieldTerm(f, op, k));
                    }
                }
            }
            None => {}
        }
    }
    let mut out: Vec<Candidate> = tests
        .iter()
        .map(|test| Candidate {
            states: None,
            test: test.clone(),
        })
        .collect();
    for (d, dim) in aggregate.dims.iter().enumerate() {
        for s in 0..dim.states.len() {
            for test in tests.iter().filter(|t| !matches!(t, Test::Lemma(_))) {
                out.push(Candidate {
                    states: Some((d, s)),
                    test: test.clone(),
                });
            }
        }
    }
    out.truncate(CANDIDATES);
    // A helper that another one does without is left out from the first on:
    // those on states only stay where the others do not do.
    let states = States::all(program, Owner::index(program, aggregate.name));
    (states.into_iter())
        .map(|states| Candidate {
            states: None,
            test: Test::States(states),
        })
        .chain(out)
        .collect()
}

/// Reads `step` from an aggregate that keeps the invariants and, each
/// behind its literal, the `active` helpers, into a unit and the facts
/// assumed.
fn helper_unit<'p>(
    program: &'p Proving<'p>,
    step: &Step<'p>,
    forms: &Forms,
    cands: &[Candidate],
    active: &[bool],
) -> (Unit<'p>, Vec<String>, steps::Read) {
    let mut unit = Unit::new(program, &[]);
    let mut assumed = Vec::new();
    let before = match step.create {
        true => None,
        false => {
            let state = any::fresh_state(&mut unit, step.owner, "", &mut assumed);
            let mut at = At::new(&state);
            for (k, cand) in cands.iter().enumerate() {
                if !active[k] {
                    continue;
                }
                let Some(term) = cand.term(&mut unit, forms, &mut at) else {
                    continue;
                };
                let literal = unit.constant(&format!("use{k}"), "Bool", None);
                assumed.push(format!("(=> {literal} {term})"));
            }
            Some(state)
        }
    };
    let params = unit.step_params(step, before, &|n| n.to_string(), false, &mut assumed);
    let read = unit.read_step(step, params, &mut assumed);
    (unit, assumed, read)
}

/// A step asked about helpers: the solver has read it once, with every
/// helper before it behind the literal `use{k}`, and `break{k}` for that
/// one does not hold after it.
struct Asked {
    solver: z3::Solver,
    /// What it has read, where that says something of all positions: one that was stopped
    /// while it looked at such rules may crash when it is used again (Z3 5.4.1), so the
    /// next question gets a new one.
    script: Option<String>,
    /// Per helper, those before the step with which it was found kept.
    with: Vec<Option<Vec<usize>>>,
    /// Nothing was found for all helpers at once: a `FEW` are asked about at
    /// a time, and each alone where nothing is found for those either.
    hard: bool,
}

/// What a step asked under some helpers says.
enum Said {
    /// It cannot be; the helpers the proof used.
    Never(Vec<usize>),
    /// It can, and then these of the ones asked about do not hold.
    Can(Vec<usize>),
    Unknown,
}

/// The steps of the solver left for the searches for helpers of one
/// constructor or action, for all its goals together: the same on every
/// machine, whatever the aggregate holds (SPEC.md §7.47.2).
pub(super) struct Left(u32);

/// What a question takes besides the solver's own steps, counted in them:
/// about as long as so many steps.
const QUESTION: u32 = 5_000;

/// How many helpers are asked about at once where nothing was found for
/// all of them.
const FEW: usize = 16;

impl Left {
    pub(super) fn new() -> Left {
        Left(2 * crate::BUDGET)
    }
}

impl Asked {
    /// `step`, and with a `goal`, that it does not hold after the step. A
    /// helper that cannot be said of the step is no longer `active`.
    fn new(
        program: &Proving<'_>,
        step: &Step<'_>,
        forms: &Forms,
        cands: &[Candidate],
        active: &mut [bool],
        goal: Option<&Kept<'_>>,
    ) -> Option<Asked> {
        let (mut unit, mut assumed, read) = helper_unit(program, step, forms, cands, active);
        let term = match goal {
            Some(goal) => unit.kept_holds(goal, &read.after),
            None => {
                let mut after = At::new(&read.after);
                for (k, cand) in cands.iter().enumerate() {
                    if !active[k] {
                        continue;
                    }
                    match cand.term(&mut unit, forms, &mut after) {
                        Some(term) => {
                            let literal = unit.constant(&format!("break{k}"), "Bool", None);
                            assumed.push(format!("(=> {literal} (not {term}))"));
                        }
                        None => active[k] = false,
                    }
                }
                "false".to_string()
            }
        };
        let obligation = Obligation {
            site: 0,
            goal: Goal::Invariant {
                value: String::new(),
                name: String::new(),
            },
            path: Vec::new(),
            term,
            approximate: false,
            aside: false,
            called_with: None,
        };
        let solver = z3::Solver::new();
        let script = unit.script(usize::MAX, &assumed, &obligation);
        let again = script.contains("(forall ").then(|| script.clone());
        crate::load(&solver, script).then_some(())?;
        Some(Asked {
            solver,
            script: again,
            with: vec![None; cands.len()],
            hard: false,
        })
    }

    /// Whether the step can be, when `before` hold before it and, unless
    /// `broken` is empty, one of those does not hold after it; `None` when
    /// nothing is `left`. `examples`: also tried on examples the solver
    /// makes up, which finds more both ways and, where it finds nothing,
    /// takes all it may.
    fn ask(
        &mut self,
        before: &[usize],
        broken: &[usize],
        examples: bool,
        left: &mut Left,
    ) -> Option<Said> {
        if left.0 == 0 {
            return None;
        }
        let share = if examples { 500 } else { 250 };
        let mut params = crate::limits_of((crate::BUDGET / share).min(left.0));
        params.set_bool("mbqi", examples);
        self.solver.set_params(&params).ok()?;
        let literal = |name: &str, k: &usize| z3::ast::Bool::new_const(format!("{name}{k}"));
        let used: Vec<_> = before.iter().map(|k| literal("use", k)).collect();
        let breaks: Vec<_> = broken.iter().map(|k| literal("break", k)).collect();
        self.solver.push();
        if !breaks.is_empty() {
            self.solver.assert(z3::ast::Bool::or(&breaks));
        }
        let start = crate::steps(&self.solver);
        let said = match self.solver.check_assumptions(&used) {
            z3::SatResult::Unsat => {
                let used = |b: &z3::ast::Bool| {
                    let name = b.to_string();
                    name.trim_matches('|').strip_prefix("use")?.parse().ok()
                };
                let mut core: Vec<usize> =
                    (self.solver.get_unsat_core().iter().filter_map(used)).collect();
                core.sort_unstable();
                Said::Never(core)
            }
            z3::SatResult::Sat => match self.solver.get_model() {
                Some(model) => Said::Can(
                    (broken.iter().zip(&breaks))
                        .filter(|(_, b)| {
                            model.eval(*b, true).and_then(|v| v.as_bool()) == Some(true)
                        })
                        .map(|(k, _)| *k)
                        .collect(),
                ),
                None => Said::Unknown,
            },
            z3::SatResult::Unknown => Said::Unknown,
        };

        let took = crate::steps(&self.solver).saturating_sub(start);
        left.0 = left.0.saturating_sub(took + QUESTION);
        match (&said, &self.script) {
            (Said::Unknown, Some(script)) => {
                self.solver = z3::Solver::new();
                crate::load(&self.solver, script.clone()).then_some(())?;
            }
            _ => self.solver.pop(1).ok()?,
        }
        Some(said)
    }

    /// Drops from `active` the helpers among `some` that the step is not
    /// proved to keep when the `active` hold before it; whether there were
    /// any.
    fn drop_broken(
        &mut self,
        some: &[usize],
        active: &mut [bool],
        left: &mut Left,
    ) -> Option<bool> {
        let mut dropped = false;
        loop {
            let before = on(active);
            let known = |k: usize| match &self.with[k] {
                Some(with) => with.iter().all(|j| active[*j]),
                None => false,
            };
            let asked: Vec<usize> = (some.iter().copied())
                .filter(|k| active[*k] && !known(*k))
                .collect();
            if asked.is_empty() {
                return Some(dropped);
            }
            if self.hard && asked.len() > FEW {
                for few in asked.chunks(FEW) {
                    dropped |= self.drop_broken(few, active, left)?;
                }
                return Some(dropped);
            }
            let alone = asked.len() == 1;
            let mut said = match self.hard && !alone {
                true => Said::Unknown,
                false => self.ask(&before, &asked, true, left)?,
            };
            if let Said::Unknown = said {
                said = self.ask(&before, &asked, false, left)?;
            }
            match said {
                Said::Never(with) => {
                    for k in asked {
                        self.with[k] = Some(with.clone());
                    }
                    return Some(dropped);
                }
                Said::Can(broken) if !broken.is_empty() => {
                    for k in broken {
                        active[k] = false;
                    }
                    dropped = true;
                }
                _ if !self.hard && !alone => self.hard = true,
                _ if !alone => {
                    for k in asked {
                        dropped |= self.drop_broken(&[k], active, left)?;
                    }
                    return Some(dropped);
                }
                _ => {
                    active[asked[0]] = false;
                    return Some(true);
                }
            }
        }
    }
}

/// The helpers that are `active`.
fn on(active: &[bool]) -> Vec<usize> {
    (0..active.len()).filter(|k| active[*k]).collect()
}

/// The step a goal is not proved after, and all steps of its owner.
struct Helpers<'l> {
    goal: Asked,
    steps: Vec<Asked>,
    left: &'l mut Left,
}

impl Helpers<'_> {
    /// Drops from `active` what a step can break until nothing is dropped:
    /// what is left is the greatest set of them every step keeps. Whether
    /// the goal is proved with it; `None` when the search is at its end.
    fn proves(&mut self, active: &mut [bool]) -> Option<bool> {
        let mut changed = true;
        while changed {
            changed = false;
            for step in &mut self.steps {
                let some = on(active);
                changed |= step.drop_broken(&some, active, self.left)?;
            }
        }
        let with = on(active);
        self.proved(&with)
    }

    /// Whether the goal is proved with the helpers `with`.
    fn proved(&mut self, with: &[usize]) -> Option<bool> {
        for examples in [false, true] {
            if let Said::Never(_) = self.goal.ask(with, &[], examples, self.left)? {
                return Some(true);
            }
        }
        Some(false)
    }

    /// As few helpers of `active` as do it. `groups`: those that are one
    /// invariant, the ones tried on their own first, first.
    fn fewest(&mut self, active: Vec<bool>, groups: &[Vec<usize>]) -> Vec<bool> {
        for group in groups {
            let mut alone = vec![false; active.len()];
            for k in group {
                alone[*k] = active[*k];
            }
            let with = on(&alone);
            if with.is_empty() {
                continue;
            }
            match self.proved(&with) {
                Some(true) => {}
                Some(false) => continue,
                None => return active,
            }
            match self.proves(&mut alone) {
                Some(true) => return alone,
                Some(false) => {}
                None => return active,
            }
        }
        // Each left out in turn, with what does not hold without it.
        let mut least = active;
        for group in groups.iter().rev() {
            let mut without = least.clone();
            for k in group {
                without[*k] = false;
            }
            if without == least {
                continue;
            }
            match self.proves(&mut without) {
                Some(true) => least = without,
                Some(false) => {}
                None => break,
            }
        }
        least
    }
}

/// Helper invariants with which `goal` is proved after `target` (SPEC.md
/// §7.47.2), as Entia writes them; `None` when there are none of the
/// forms tried, or none is found with the steps `left`. `lemmas`: what the
/// solver found to rule the example out (§7.47.4).
pub(super) fn helper(
    program: &Proving<'_>,
    target: &Step<'_>,
    goal: &Kept<'_>,
    lemmas: &[Lemma],
    left: &mut Left,
) -> Option<Vec<String>> {
    // A context of its own, as every proof has: what was solved before
    // changes neither the answer nor the steps it takes.
    z3::with_z3_config(&z3::Config::new(), || {
        helper_alone(program, target, goal, lemmas, left)
    })
}

fn helper_alone(
    program: &Proving<'_>,
    target: &Step<'_>,
    goal: &Kept<'_>,
    lemmas: &[Lemma],
    left: &mut Left,
) -> Option<Vec<String>> {
    let aggregate = &Owner::of(program, target.owner);
    let forms = Forms {
        terms: written_terms(program, aggregate),
    };
    let cands = candidates(program, aggregate, goal, &forms, lemmas);
    if cands.is_empty() {
        return None;
    }
    let mut active = vec![true; cands.len()];
    let mut steps = Vec::new();
    let starts = starts_of(program, target.owner);
    for step in steps_of(program, target.owner).iter().chain(&starts) {
        steps.push(Asked::new(
            program,
            step,
            &forms,
            &cands,
            &mut active,
            None,
        )?);
    }
    let mut search = Helpers {
        goal: Asked::new(program, target, &forms, &cands, &mut active, Some(goal))?,
        steps,
        left,
    };
    // Where the goal does not hold though all of them do, no search helps.
    if let Said::Can(_) = search.goal.ask(&on(&active), &[], true, search.left)? {
        return None;
    }
    if !search.proves(&mut active)? {
        return None;
    }
    // `a = b` reads better than `a >= b`: where both are kept, the one
    // with `=` says all the other does, so only it is offered.
    for k in 0..cands.len() {
        if active[k] && (0..cands.len()).any(|j| active[j] && cands[k].equal_twin(&cands[j])) {
            active[k] = false;
        }
    }
    let found = on(&search.fewest(active, &groups(&cands)));
    let states = found.iter().filter_map(|k| match &cands[*k].test {
        Test::States(states) => Some(states.clone()),
        _ => None,
    });
    let on_states = States::shortest(States::joined(states.collect()))
        .into_iter()
        .map(|states| Candidate {
            states: None,
            test: Test::States(states),
        });
    let on_data = found.iter().map(|k| cands[*k].clone());
    let on_data = on_data.filter(|c| !matches!(c.test, Test::States(_)));
    let mut texts: Vec<String> = Vec::new();
    for cand in on_states.chain(on_data) {
        let text = cand.text(program, target.owner, &forms);
        if !texts.contains(&text) {
            texts.push(text);
        }
    }
    Some(texts)
}

/// The helpers that are one invariant, those that read best first: what
/// always holds before what holds in some states, and what the solver
/// found last.
fn groups(cands: &[Candidate]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for (k, cand) in cands.iter().enumerate() {
        let one = |of: &usize| match (&cand.test, &cands[*of].test) {
            (Test::States(a), Test::States(b)) => {
                (&a.path, &a.when, a.dim) == (&b.path, &b.when, b.dim)
            }
            _ => false,
        };
        match out.iter_mut().find(|g| one(&g[0])) {
            Some(group) => group.push(k),
            None => out.push(vec![k]),
        }
    }
    out.sort_by_key(|group| match &cands[group[0]] {
        Candidate { states: None, test } => match test {
            Test::States(states) if states.when.is_some() => 2,
            Test::States(_) => 1,
            Test::Lemma(_) => 4,
            _ => 0,
        },
        _ => 3,
    });
    out
}
