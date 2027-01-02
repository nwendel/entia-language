//! Settling each `if` before the next (SPEC.md §7.19.8). Where the sides of
//! an `if` come together again, what is to hold at the end of the body is
//! proved to hold there already, and what follows is read from there with
//! that alone: of what the `if` changed, nothing else is said. So a row of
//! `if`s is as many small proofs, not one that goes through every way
//! through the row.
//!
//! What a proof finds this way holds of every run. What it does not find is
//! asked with everything known (`prove_subject`), so nothing is refused for
//! it.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use super::*;

/// Whether nothing in `s` hangs on what is outside the program, and no
/// command is called.
fn is_straight(s: &FnStmt) -> bool {
    match s {
        FnStmt::Let { .. }
        | FnStmt::Return(_)
        | FnStmt::Check { .. }
        | FnStmt::Write(_)
        | FnStmt::Defer(_)
        | FnStmt::Make { .. }
        | FnStmt::Act { .. } => true,
        FnStmt::If { .. } | FnStmt::Match { .. } | FnStmt::For { .. } => {
            (s.blocks().into_iter().flatten()).all(is_straight)
        }
        _ => false,
    }
}

/// Whether there is a value of type `ty` whatever the program says: one with
/// rules may have none.
fn always_one(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Bool
            | Ty::Int
            | Ty::Decimal
            | Ty::String
            | Ty::Date
            | Ty::Instant
            | Ty::List(_)
            | Ty::Option(_)
    )
}

/// What a proof made this way is about, for a report.
pub(super) const EACH: &str = "what holds after each `if`";

/// What is looked for where an `if` ends: what it is about (`goal_key`), the
/// number of the obligation it is, or that comes after it, and what it says.
type Wanted = (String, usize, String);

/// What the key of what is asked as if nothing changed any more begins with.
const STILL: &str = "still ";

/// How a body is read that settles each `if`.
#[derive(Default, Clone, Copy)]
pub(super) struct Way {
    /// Whether what is needed inside the `if`s and loops that follow an `if`
    /// is looked for where it ends too.
    inside: bool,
    /// Whether an `if` that breaks what held before it is settled together
    /// with those after it, where that holds again.
    waits: bool,
}

/// One way of reading a body.
#[derive(Clone, Copy)]
pub(super) enum Reading {
    /// Whole, where what a function that is called calls in its turn is not read when
    /// it has a loop: the same call gives the same, and no more is known of what it
    /// gives (SPEC.md §7.43.5). `f(x) < f(y)` is an order whatever `f` does.
    Kept,
    /// Whole, with what is made of nothing as a value like any other (SPEC.md
    /// §7.43.5): what a proof does not need of it costs nothing then, however much
    /// it holds.
    ByValue,
    /// Whole, as any other body, for what is proved so in a few steps
    /// ([`at_once`]) from a script that is not long ([`MAX_TERM`]). Then what each
    /// `if` leaves is nothing to prove, or for Lean to re-check, on its own.
    Whole,
    /// Settling each `if`.
    Settling(Way),
}

/// The ways of reading a body before all is read of it, each for what those
/// before it leave. All but the first two are for a body with more than one `if`.
const READINGS: [Reading; 6] = [
    Reading::Kept,
    Reading::ByValue,
    Reading::Whole,
    Reading::Settling(Way {
        inside: false,
        waits: false,
    }),
    Reading::Settling(Way {
        inside: true,
        waits: false,
    }),
    Reading::Settling(Way {
        inside: true,
        waits: true,
    }),
];

impl Reading {
    /// Those `body` is read in.
    pub(super) fn all(body: &[FnStmt]) -> impl Iterator<Item = Reading> {
        let rows = has_rows(body);
        (READINGS.into_iter())
            .filter(move |r| rows || matches!(r, Reading::Kept | Reading::ByValue))
    }

    /// What `read` gives of a body this way, given how it is to read constants:
    /// by value they are found by reading it. `None` where that tells no more than
    /// the other readings do.
    pub(super) fn read<'p, T>(
        self,
        read: impl Fn(Constants) -> (Unit<'p>, T),
    ) -> Option<(Unit<'p>, T)> {
        if let Reading::Kept = self {
            return Some(read(Constants::Read)).filter(|(unit, _)| unit.kept_for_every);
        }
        if !matches!(self, Reading::ByValue) {
            return Some(read(Constants::Read));
        }
        let mut known = Vec::new();
        loop {
            let (mut unit, out) = read(Constants::Values(known.clone()));
            match unit.unknown_constants.is_empty() {
                true if known.is_empty() => return None,
                true => return Some((unit, out)),
                // What is promised of those known may read these.
                false => {
                    known.splice(..0, unit.unknown_constants.drain(..));
                }
            }
        }
    }

    /// Readies `unit` for it, which reads `body`, given what is `assumed`.
    pub(super) fn begin<'p>(
        self,
        unit: &mut Unit<'p>,
        body: Option<&'p Function>,
        assumed: &[String],
    ) {
        if let (Reading::Settling(way), Some(body)) = (self, body) {
            unit.joins = Some(Joins::new(body, assumed.to_vec(), way));
        }
        unit.sums.quick = matches!(self, Reading::Whole);
        unit.keeps_calls = body.filter(|_| matches!(self, Reading::Kept));
    }
}

/// Whether `script`, of `body` read whole before its `if`s are settled, is
/// proved. The ways through more than [`FEW`] `if`s take the solver little too,
/// but Lean minutes: there only what hardly reads them is proved so.
fn at_once(body: &[FnStmt], script: &str) -> bool {
    match rows(body) <= FEW {
        true => proved_within(script, BUDGET / 50),
        false => proved_within(script, BUDGET / 250) && certify::tests_few(script, FEW),
    }
}

/// How many `if`s are few.
const FEW: usize = 4;

/// What a reading that settles each `if` knows (`Unit::joins`).
#[derive(Default, Clone)]
pub(super) struct Joins<'p> {
    /// The body it reads: what a function that is called gives is read as it
    /// is.
    body: Option<&'p Function>,
    /// What holds of what the body is given.
    assumed: Vec<String>,
    way: Way,
    /// What was in the slots where everything held that an `if` since broke.
    pub(super) waiting: Option<Vec<Option<Sym>>>,
    /// What is known to hold where an `if` ended, with the conditions it was
    /// reached under.
    /// Each with the proofs of it in `proved`.
    holds: HashMap<(Vec<String>, String), Vec<usize>>,
    /// The types of what the lines of the body itself made so far, which every
    /// run that comes further has done.
    made: Vec<Ty>,
    /// What was asked where an `if` ended and is not proved there, by
    /// `goal_key` or, where that is empty, its place among what is asked.
    open: HashSet<String>,
    /// What was proved where `if`s end.
    proved: Vec<Proof>,
    /// Tells the proofs of this reading from those of others.
    reading: u64,
    /// The names of what an `if` changed since, or that say how it did: no
    /// proof after it reads them.
    gone: HashSet<String>,
    /// The names in what the body gave where it returned before.
    given: HashSet<String>,
}

impl<'p> Joins<'p> {
    pub(super) fn new(body: &'p Function, assumed: Vec<String>, way: Way) -> Self {
        Joins {
            body: Some(body),
            assumed,
            way,
            reading: MADE.fetch_add(1, Ordering::Relaxed),
            ..Default::default()
        }
    }

    /// Notes `proof`, of this reading, for Lean to re-check; `gives`: its
    /// place in `proved`, for one that says what holds where an `if` ended.
    fn record_as(&self, path: &str, span: Span, what: &str, proof: Proof, gives: Option<usize>) {
        let settling = certify::Settling {
            reading: self.reading,
            gives,
            rests_on: proof.rests_on,
        };
        certify::record_settling(path, span, what, &proof.script, settling);
    }
}

/// How many readings that settle there were.
static MADE: AtomicU64 = AtomicU64::new(0);

/// A proof of a reading that settles each `if`.
#[derive(Clone)]
pub(super) struct Proof {
    script: String,
    /// The lines of the script that say what was proved where an `if` ended,
    /// each with the proof of it in `Joins::proved`.
    rests_on: Vec<(String, usize)>,
}

impl Proof {
    /// `script`, which proves what `asked` asks, where `settled` are the facts
    /// proved before.
    pub(super) fn new(asked: &str, script: String, settled: &[(String, usize)]) -> Proof {
        let lines: HashSet<&str> = asked.lines().collect();
        let rests_on = (settled.iter())
            .filter(|(line, _)| lines.contains(line.as_str()))
            .cloned()
            .collect();
        Proof { script, rests_on }
    }
}

/// How many steps the solver may take to find that something holds where an
/// `if` ended.
#[derive(Clone, Copy)]
enum Steps {
    Few,
    All,
}

/// What `term` says where what it asks first holds, each part on its own, and
/// whether it asks something first.
fn concluded(term: &str) -> (bool, Vec<&str>) {
    let (path, said) = match parts(term).as_deref() {
        Some(["=>", _, said]) => (true, *said),
        _ => (false, term),
    };
    let each = match parts(said).as_deref() {
        Some(["and", "true", each @ ..]) => each.to_vec(),
        _ => vec![said],
    };
    (path, each)
}

/// What `obligation` is about, the same however its body is read.
pub(super) fn goal_key(obligation: &Obligation) -> String {
    format!("{} {:?}", obligation.site, obligation.goal)
}

/// Whether more than one `if` or `when` is in `body`, at any depth: what one
/// alone leaves is read whole.
pub(super) fn has_rows(body: &[FnStmt]) -> bool {
    rows(body) > 1
}

/// How many `if`s and `when`s are in `body`, at any depth.
fn rows(body: &[FnStmt]) -> usize {
    let of = |s: &FnStmt| {
        usize::from(matches!(s, FnStmt::If { .. } | FnStmt::Match { .. }))
            + s.blocks().into_iter().map(rows).sum::<usize>()
    };
    body.iter().map(of).sum()
}

/// What `slot` is each time `body` puts something in it, at any depth, when
/// that is always the same: the line a loop is at, read again after each change
/// of it. `None` where it is made from what was in it.
fn always_read(body: &[FnStmt], slot: usize) -> Option<&Expr> {
    fn reads(e: &Expr, slot: usize) -> bool {
        *e == Expr::Let(slot) || e.children().into_iter().any(|e| reads(e, slot))
    }
    let mut all = Vec::new();
    changes::given(body, slot, &mut all);
    let first = (*all.first()?)?;
    (all.iter().all(|e| *e == Some(first)) && !reads(first, slot)).then_some(first)
}

/// What is proved of a body by settling each `if` in it before the next.
#[derive(Default)]
pub(super) struct InRows {
    /// By `goal_key`: what is not here is proved of the body read whole.
    pub(super) proved: HashSet<String>,
    /// What is proved so from the `invariants` of a loop that are not: the body
    /// read whole may have an example that breaks it, and is asked for one.
    pub(super) resting: HashSet<String>,
    /// The needs among them that are tried in the body (`Needs::tried`),
    /// where nothing is left to prove of it.
    pub(super) all: Option<Vec<usize>>,
}

/// What is proved of `subject` by settling each `if` in it before the next
/// (SPEC.md §7.19.8).
pub(super) fn proved_in_rows<'p>(
    program: &'p Proving<'p>,
    subject: &Subject<'p>,
    settled: &'p Settled,
    again: &mut Option<Compared<'p>>,
) -> InRows {
    let function = match subject.body {
        Body::Function(k) => Some(&program.functions[k]),
        Body::Command(k) => Some(&program.commands[k]),
        Body::Action(function) => Some(function),
        _ => None,
    };
    let body = function.map_or(&[][..], |f| &f.body);
    let (mut proved, mut resting) = (HashSet::new(), HashSet::new());
    for reading in Reading::all(body) {
        let read = reading.read(|constants| {
            let (mut unit, mut env, assumed) = begun(constants, program, subject, settled);
            let assumed = unit.requires(&env, subject, assumed);
            reading.begin(&mut unit, function, &assumed.all);
            unit.whole(&mut env, subject, assumed.in_requires);
            (unit, assumed)
        });
        let Some((mut unit, assumed)) = read else {
            continue;
        };
        if let (Reading::ByValue, Some(span)) = (reading, subject.sites.first()) {
            unit.settle_merges(&|from| assumed.at(from), subject.path, *span);
        }
        // Each only where it is proved wherever it is asked.
        let mut open = HashSet::new();
        // Whether one that has to be proved is not. Where the invariants do
        // not hold as a call begins, what is in it is asked here.
        let mut missing = (unit.written.as_ref())
            .is_some_and(|written| written.left_out(program, subject).next().is_some());
        // Whether an `invariants` of a loop is not proved: what comes after
        // may rest on it.
        let mut broken = false;
        let mut scripts = Vec::new();
        // The body read with its calls compared, where something is not proved without.
        let mut compared: Option<Compared<'_>> = None;
        // The calls that begin with the invariants kept: what is in them is
        // proved of the called action on its own.
        let mut keep = HashSet::new();
        for (index, obligation) in unit.obligations.iter().enumerate() {
            if obligation.aside {
                continue;
            }
            let key = goal_key(obligation);
            let of_call = function.is_some_and(|f| follows_from_call(&unit, f, obligation, &keep));
            if open.contains(&key) || of_call {
                continue;
            }
            if !proved.contains(&key) {
                let alike = (unit.keeps_calls.is_none() && unit.repeats(&obligation.term))
                    .then(|| Compared::read(again, program, subject, settled))
                    .and_then(|again| again.alike(index, obligation))
                    .map(|(_, script)| Proof::new("", script, &[]));
                let proof =
                    alike.or_else(|| unit.row_proof(body, index, assumed.at(index), obligation));
                let proof = proof.or_else(|| {
                    let by_value = matches!(unit.constants, Constants::Values(_));
                    if !(by_value && unit.calls_again()) {
                        return None;
                    }
                    let compared = compared.get_or_insert_with(|| {
                        Compared::whole(unit.constants.clone(), program, subject, settled)
                    });
                    let proved = compared.again(index, obligation);
                    let (_, script) = proved?;
                    Some(Proof::new("", script, &[]))
                });
                let Some(proof) = proof else {
                    broken |= matches!(obligation.goal, Goal::Loop { .. });
                    missing |= !matches!(obligation.goal, Goal::Begins(_));
                    open.insert(key);
                    continue;
                };
                if broken {
                    resting.insert(key);
                    continue;
                }
                scripts.push((key, obligation.site, proof));
            }
            if let Goal::Begins(call) = &obligation.goal {
                keep.insert(*call);
            }
        }
        // That a function which calls itself ends is asked of it whole.
        let all = (!missing && unit.self_calls.is_empty()).then(|| {
            let tried = |o: &Obligation| match &o.goal {
                Goal::Needs(need) => need.tried,
                _ => None,
            };
            unit.obligations.iter().filter_map(tried).collect()
        });
        scripts.retain(|(key, ..)| !open.contains(key));
        resting.retain(|key| !open.contains(key));
        if !scripts.is_empty() {
            unit.record_settled(subject.file(0), subject.sites[0]);
            for (key, site, proof) in scripts {
                let (file, at) = subject.place(program, site);
                unit.record(file, at, EACH, proof);
                proved.insert(key);
            }
        }
        // Once more, with what is asked further on looked for on the way.
        if !missing && unit.keeps_calls.is_none() {
            return InRows {
                proved,
                resting,
                all,
            };
        }
    }
    InRows {
        proved,
        resting,
        all: None,
    }
}

/// What follows a statement up to the end of the body, or of the round of the
/// loop it is in: the rest of each block around it, the inner first, and that
/// loop.
#[derive(Default)]
struct Rest<'p> {
    blocks: Vec<&'p [FnStmt]>,
    of: Option<&'p FnStmt>,
}

impl<'p> Rest<'p> {
    /// What follows `at`; `None` where it is not in `body`.
    fn after(body: &'p [FnStmt], at: &FnStmt) -> Option<Rest<'p>> {
        body.iter().enumerate().find_map(|(k, s)| {
            if site_of(s) == site_of(at) {
                return Some(Rest {
                    blocks: vec![&body[k + 1..]],
                    of: None,
                });
            }
            let blocks = s.blocks().into_iter();
            let mut rest = { blocks }.find_map(|inner| Rest::after(inner, at))?;
            if rest.of.is_none() {
                match s {
                    FnStmt::If { .. } | FnStmt::Match { .. } => rest.blocks.push(&body[k + 1..]),
                    _ => rest.of = Some(s),
                }
            }
            Some(rest)
        })
    }
}

impl Rest<'_> {
    /// Whether a line of it, on the way to the end, may change what is in
    /// `env`.
    fn changes(&self, env: &Env<'_>) -> bool {
        let lines = self.blocks.iter().copied().flatten();
        let mut slots = Vec::new();
        for line in lines.filter(|s| {
            !matches!(
                s,
                FnStmt::If { .. } | FnStmt::Match { .. } | FnStmt::For { .. }
            )
        }) {
            assigned(std::slice::from_ref(line), &mut slots);
        }
        slots.into_iter().any(|s| env.lets[s].is_some())
    }
}

/// The names in `sym`, those of lists as they are and the others in bars.
struct Names<'l> {
    lists: &'l [ListDef],
    seen: HashSet<usize>,
    found: HashSet<String>,
}

impl Names<'_> {
    fn text(&mut self, text: &str) {
        (names_in(text).into_iter()).for_each(|name| {
            self.found.insert(name.to_string());
        });
    }

    fn sym(&mut self, sym: &Sym) {
        match sym {
            Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => self.text(t),
            Sym::Record(_, parts) => parts.iter().for_each(|p| self.sym(p)),
            Sym::Option { some, value } => {
                self.text(some);
                self.sym(value);
            }
            Sym::List(items) => items.iter().for_each(|i| self.sym(i)),
            Sym::Items(count, of) => {
                self.text(count);
                of.iter().for_each(|of| self.list(*of));
            }
            Sym::Choice { tag, cases } => {
                self.text(tag);
                cases.iter().for_each(|c| self.sym(c));
            }
            Sym::Entity {
                fields, tags, held, ..
            } => {
                fields.iter().chain(held).for_each(|f| self.sym(f));
                tags.iter().for_each(|t| self.text(t));
            }
        }
    }

    fn list(&mut self, list: usize) {
        if !self.seen.insert(list) {
            return;
        }
        let lists = self.lists;
        match &lists[list] {
            ListDef::Named(name, outer) => {
                self.found.insert(name.clone());
                outer.iter().for_each(|t| self.text(t));
            }
            ListDef::Known(items) => items.iter().for_each(|i| self.sym(i)),
            ListDef::Append { of, count, item } => {
                of.iter().for_each(|of| self.list(*of));
                self.text(count);
                self.sym(item);
            }
            ListDef::Set { of, position, item } => {
                self.list(*of);
                self.text(position);
                self.sym(item);
            }
            ListDef::RemoveAt {
                of,
                position,
                count,
            } => {
                self.list(*of);
                self.text(position);
                self.text(count);
            }
            ListDef::Map { of, .. } | ListDef::Rounded(of) | ListDef::First(of) => self.list(*of),
            ListDef::Walked { round, item, .. } => {
                self.text(round);
                self.sym(item);
            }
            ListDef::Choose {
                cond,
                then,
                otherwise,
            } => {
                self.text(cond);
                self.list(*then);
                self.list(*otherwise);
            }
            ListDef::Picked {
                of,
                count,
                item,
                rank,
                spot,
                added,
                ..
            } => {
                of.iter().for_each(|of| self.list(*of));
                self.text(count);
                self.sym(item);
                self.text(rank);
                self.text(added);
                spot.iter().for_each(|spot| self.text(&spot.of));
            }
        }
    }

    /// Whether `name`, as a script declares it, is one of them, or a part of
    /// an item of a list among them.
    fn has(&self, name: &str) -> bool {
        let list = name.trim_matches('|').split_once("[]").map(|(l, _)| l);
        self.found.contains(name) || list.is_some_and(|l| self.found.contains(l))
    }
}

impl<'p> Unit<'p> {
    /// What an `if` that starts here is to be settled against: what `env` has
    /// in the slots, or had where everything held.
    pub(super) fn unsettled(&self, env: &Env<'p>) -> Vec<Option<Sym>> {
        let waiting = self.joins.as_ref().and_then(|joins| joins.waiting.clone());
        waiting.unwrap_or_else(|| env.lets.clone())
    }

    /// Whether some of `wanted` that does not hold where the `if` `at` ended
    /// held of `before`: then the `if` broke it, and one after it may be what
    /// makes it hold again.
    fn broke(
        &self,
        env: &Env<'p>,
        before: &[Option<Sym>],
        changed: &[usize],
        at: &FnStmt,
        wanted: &[(String, bool)],
    ) -> bool {
        let mut there = self.clone();
        let mut held = env.copy();
        for &s in changed {
            held.lets[s].clone_from(&before[s]);
        }
        let was = there.wanted(&held, changed, at);
        (was.iter().map(|(key, ..)| key)).eq(wanted.iter().map(|(key, _)| key))
            && (was.into_iter().zip(wanted)).any(|((key, index, term), (_, holds))| {
                !holds
                    && !key.starts_with(STILL)
                    && there.holds_here(index, term, Steps::All).is_some()
            })
    }

    /// Whether what an `if` left is settled here ([`Self::settle_if`]).
    pub(super) fn settles_here(&self, env: &Env<'p>) -> bool {
        let open = self.bound > 0 || !self.position.is_empty() || !self.rounds.is_empty();
        let called = self.stack.len() > 1 || self.calling.is_some();
        let own = |joins: &Joins<'p>| match (joins.body, env.function) {
            (Some(body), Some(function)) => std::ptr::eq(body, function),
            _ => false,
        };
        !open && !env.runs && !called && self.joins.as_ref().is_some_and(own)
    }

    /// The `if` or `when` `at` ended, which began with `before` in the slots:
    /// what holds there is proved, and what it changed is some value of which
    /// that is known.
    pub(super) fn settle_if(&mut self, env: &mut Env<'p>, before: &[Option<Sym>], at: &FnStmt) {
        let (Some(joins), Some(function)) = (&self.joins, env.function) else {
            return;
        };
        let waits = joins.way.waits;
        let changed: Vec<usize> = (0..env.lets.len())
            .filter(|&s| before[s].is_some() && env.lets[s].is_some() && env.lets[s] != before[s])
            .collect();
        if changed.is_empty() {
            return;
        }
        // What is looked for is read here as the `if` left it, and again of
        // what goes on: what is proved of the one is known of the other.
        let first = self.obligations.len();
        let mut here = self.clone();
        let wanted = here.wanted(env, &changed, at);
        let mut open = usize::MAX;
        let mut holds = Vec::new();
        let keys: Vec<String> = wanted.iter().map(|(key, ..)| key.clone()).collect();
        // What is asked twice (an invariant, and the same one of a loop) is
        // proved once.
        let mut said: HashMap<(String, usize), Option<Vec<usize>>> = HashMap::new();
        // What holds there or does not, whatever comes after: where a call
        // begins further on, the same is asked again of each.
        let mut alone: HashMap<String, Option<Vec<usize>>> = HashMap::new();
        for (k, (key, index, term)) in wanted.into_iter().enumerate() {
            let asked = (term, index.min(open));
            // What an `if` before it broke holds again only where it is made
            // so: that takes few steps.
            let key = match key.is_empty() {
                true => k.to_string(),
                false => key,
            };
            let (path, each) = concluded(&asked.0);
            let known: Vec<_> = each.iter().filter_map(|e| alone.get(*e)).collect();
            let left = self.joins.as_ref().is_some_and(|j| j.open.contains(&key));
            let steps = match left || known.iter().any(|proved| proved.is_none()) {
                true => Steps::Few,
                false => Steps::All,
            };
            let both = (known.len() == each.len())
                .then(|| {
                    known
                        .iter()
                        .map(|k| (*k).clone())
                        .collect::<Option<Vec<_>>>()
                })
                .flatten()
                .map(|proofs| proofs.concat());
            let proved = match (said.get(&asked), both) {
                (Some(proved), _) => proved.clone(),
                (None, Some(proofs)) => Some(proofs),
                (None, None) => here.holds_here(asked.1, asked.0.clone(), steps),
            };
            if !path {
                alone.insert(asked.0.clone(), proved.clone());
            }
            said.insert(asked, proved.clone());
            let left = &mut self.joins.as_mut().expect("a reading that settles").open;
            match proved {
                Some(_) => left.remove(&key),
                None => left.insert(key),
            };
            if proved.is_none() && index < here.obligations.len() {
                open = open.min(index);
            }
            holds.push(proved);
        }
        if waits {
            let held: Vec<_> = keys
                .iter()
                .cloned()
                .zip(holds.iter().map(Option::is_some))
                .collect();
            if held.iter().any(|(_, holds)| !holds) && self.broke(env, before, &changed, at, &held)
            {
                let joins = self.joins.as_mut().expect("a reading that settles");
                joins.waiting = Some(before.to_vec());
                return;
            }
        }
        let joins = self.joins.as_mut().expect("a reading that settles");
        joins.waiting = None;
        joins.proved = here.joins.expect("a reading that settles").proved;

        let mut after = env.copy();
        // An `if` may leave an entity without its rules.
        let outer = std::mem::replace(&mut self.unknown_entities, true);
        let (mut facts, mut settled) = (Vec::new(), Vec::new());
        for &s in &changed {
            let (was, now) = (before[s].clone(), env.lets[s].clone());
            let (was, now) = (was.expect("a value"), now.expect("a value"));
            let ty = &function.refined.lets[s];
            let new = self.some(ty, &was, &now, false);
            self.valid(ty, &new, &mut facts);
            if self.known.contains(&now) {
                self.known.push(new.clone());
            }
            after.lets[s] = Some(new);
        }
        self.unknown_entities = outer;
        let (stated, round_stated) = (self.extra.len(), self.round_facts.len());
        let known = self.wanted(&after, &changed, at);
        // What is known of the one is asked of the other only where both ask
        // for the same: else nothing is known of what goes on.
        let same = known.iter().map(|(key, ..)| key).eq(&keys);
        // What is said there of what calls give may rest on what was not
        // proved before them.
        for facts in [
            &mut self.extra.split_off(stated),
            &mut self.round_facts.split_off(round_stated),
        ] {
            facts.retain(|fact| (same && fact.from <= open) || !fact.learned);
            facts.iter_mut().for_each(|fact| fact.from = first);
            self.extra.append(facts);
        }
        self.obligations.truncate(first);
        if !same {
            holds.clear();
        }
        for ((_, _, known), proved) in known.into_iter().zip(holds) {
            if let Some(proofs) = proved {
                let joins = self.joins.as_mut().expect("a reading that settles");
                let holds = (self.guards.clone(), known.clone());
                if joins.holds.insert(holds, proofs.clone()).is_none() {
                    settled.push((known, proofs));
                }
            }
        }
        env.lets = after.lets;
        self.forget(env);
        facts.into_iter().for_each(|fact| self.known(fact));
        for (fact, proofs) in settled {
            self.known(fact);
            let stated = self.extra.last_mut().expect("just stated");
            stated.settled.extend(proofs);
        }
    }

    /// What is looked for where the `if` `at` ends, of what is in `env` there:
    /// in the same order whatever is in the slots.
    fn wanted(&mut self, env: &Env<'p>, changed: &[usize], at: &FnStmt) -> Vec<Wanted> {
        let joins = self.joins.take().expect("a reading that settles");
        let mut out = Vec::new();
        let first = self.obligations.len();
        // Where what is asked as if nothing changed any more begins.
        let mut still = usize::MAX;
        let (passed, known, ended) = (self.passed.len(), self.known.len(), self.ended.len());
        let called = (self.called_command, self.self_calls.len());
        for &s in changed {
            let whole = env.lets[s].clone().expect("a value");
            if let Sym::Entity { entity, .. } = whole {
                for kept in steps::kept_by(self.program, entity) {
                    out.push((String::new(), first, self.kept_holds(&kept, &whole)));
                }
            }
        }
        let function = env.function.expect("a body");
        if let Some(rest) = Rest::after(&function.body, at) {
            let changes = std::mem::replace(&mut self.changes_owner, function.makes().is_none());
            self.foresees = true;
            self.alone(|unit| unit.ahead(env.copy(), &rest, &joins, false));
            still = self.obligations.len();
            if rest.changes(env) {
                self.passed.truncate(passed);
                self.alone(|unit| unit.ahead(env.copy(), &rest, &joins, true));
            }
            self.foresees = false;
            self.changes_owner = changes;
        }
        self.passed.truncate(passed);
        self.known.truncate(known);
        self.ended.truncate(ended);
        self.called_command = called.0;
        self.self_calls.truncate(called.1);
        for (index, obligation) in self.obligations.iter().enumerate().skip(first) {
            let key = goal_key(obligation);
            out.push((
                match index < still {
                    true => key,
                    false => format!("{STILL}{key}"),
                },
                index,
                known_where(&obligation.path, &obligation.term),
            ));
        }
        self.joins = Some(joins);
        // What is read again of what the `if` changed is still that, whatever
        // of the rest holds.
        for &s in changed {
            if let Some(read) = always_read(&function.body, s) {
                let ty = &function.refined.lets[s];
                let now = env.lets[s].clone().expect("a value");
                let mut terms = Vec::new();
                if let Expr::ListAt { of, position, .. } = read {
                    let (of, position) = self
                        .quietly(|unit| (unit.eval(env, of, None), unit.eval(env, position, None)));
                    if let Sym::Int(at) = position {
                        let count = Self::count(&of);
                        terms.push(format!("(and (>= {at} 0) (< {at} {count}))"));
                    }
                }
                let read = self.quietly(|unit| unit.eval(env, read, None));
                terms.push(self.same(ty, &now, &read));
                out.extend(
                    terms
                        .into_iter()
                        .map(|t| (format!("read {s}"), usize::MAX, t)),
                );
            }
        }
        out
    }

    /// Reads what follows an `if` as if every `if` and loop on the way left
    /// everything as it is: what it needs, and what the body promises at its
    /// end, are obligations then. What they need themselves only with
    /// `Joins::inside`. With `still`, as if the lines between them did too:
    /// they make what is not there yet, and leave the rest. What the body
    /// promises of a value may hold of what is there now, and not follow
    /// from what is known of it after all that is done to it later.
    ///
    /// No run need do what is read here. So it is read only as far as there
    /// is such a value for each that it speaks of: what is said of one that
    /// there is not would prove anything. A function gives one for all it is
    /// allowed to be given, which is an obligation before anything is said
    /// of what it gives.
    fn ahead(&mut self, mut env: Env<'p>, rest: &Rest<'p>, joins: &Joins<'p>, still: bool) {
        let function = env.function.expect("a body");
        let there = env.lets.clone();
        let made = [&function.refined.params[..], &joins.made].concat();
        let passed = self.passed.len();
        for block in &rest.blocks {
            for next in *block {
                let path = self.passed[passed..].to_vec();
                match next {
                    FnStmt::Fail { .. } | FnStmt::Stop | FnStmt::Repeat { .. } => return,
                    FnStmt::If { .. } | FnStmt::Match { .. } | FnStmt::For { .. } => {
                        if joins.way.inside && is_straight(next) {
                            let one = std::slice::from_ref(next);
                            let returned = self.block(&mut env.copy(), one, Some(&path));
                            self.passed.truncate(passed + path.len());
                            // What the body gives in it, and then what
                            // follows is reached where it gave nothing.
                            if let Some(returned) = returned {
                                let cond = returned.cond.clone();
                                self.promises(&env, returned, &path, true);
                                if cond == "true" {
                                    return;
                                }
                                self.passed.push(format!("(not {cond})"));
                            }
                        }
                    }
                    next if is_straight(next) => {
                        let one = std::slice::from_ref(next);
                        if let Some(returned) = self.block(&mut env, one, Some(&path)) {
                            self.promises(&env, returned, &path, true);
                            return;
                        }
                    }
                    // What it gives is some value.
                    other => {
                        let mut slots = Vec::new();
                        assigned(std::slice::from_ref(other), &mut slots);
                        for s in slots {
                            let ty = &function.refined.lets[s];
                            if !made.contains(ty) && !always_one(ty) {
                                return;
                            }
                            env.lets[s] = Some(self.opaque(ty, "later"));
                        }
                    }
                }
                if still {
                    for (now, was) in env.lets.iter_mut().zip(&there) {
                        if was.is_some() {
                            now.clone_from(was);
                        }
                    }
                }
            }
        }
        // The end of a round.
        if let Some(FnStmt::For { invariants, .. }) = rest.of {
            for invariant in invariants {
                let term = self.boolean(&env, &invariant.expr, None);
                let path = self.passed[passed..].to_vec();
                self.asks(invariant.site, &term, Some(&path));
            }
        }
    }

    /// `term` is needed at `site`, where `path` holds.
    pub(super) fn asks(&mut self, site: usize, term: &str, path: Option<&[String]>) {
        self.obligations.push(Obligation {
            site,
            goal: Goal::Begins(site),
            path: path.unwrap_or(&self.guards).to_vec(),
            term: term.to_string(),
            approximate: true,
            aside: false,
            called_with: None,
        });
    }

    /// What the body promises of what it gives: the `ensures` of a function
    /// (SPEC.md §7.43.3) and of a command that gives a value (§7.52.2), and
    /// with `made`, the invariants of what a constructor makes.
    /// `path` holds there.
    pub(super) fn promises(&mut self, env: &Env<'p>, returned: Ret, path: &[String], made: bool) {
        let function = env.function.expect("a body");
        if let (Some(_), true, Sym::Entity { entity, .. }) =
            (function.makes(), made, &returned.value)
        {
            for kept in steps::kept_by(self.program, *entity) {
                let term = self.kept_holds(&kept, &returned.value);
                self.obligations.push(Obligation {
                    site: 0,
                    goal: Goal::Invariant {
                        value: self.owner(kept.owner).name.to_string(),
                        name: kept.rule.name.clone(),
                    },
                    path: path.to_vec(),
                    term,
                    approximate: self.approximate,
                    aside: false,
                    called_with: None,
                });
            }
        }
        if function.refined.ensures.is_empty() {
            return;
        }
        let mut params = env.params.clone();
        // A run that failed gave nothing.
        let (value, ended) = match returned.value {
            Sym::Choice { tag, mut cases } if Unit::tells_failing(Some(function)) => {
                let value = cases.pop().expect("the value it gives");
                (value, (tag != "0").then(|| format!("(= {tag} 0)")))
            }
            value => (value, None),
        };
        params.push(value);
        let inner = Env {
            params,
            lets: Vec::new(),
            function: None,
            runs: false,
        };
        // A `return` inside a `repeat` is reached where its round's condition
        // held (SPEC.md §7.51.3).
        let before = path;
        let mut path = before.to_vec();
        if returned.cond != "true" {
            path.push(returned.cond);
        }
        path.extend(ended);
        for rule in &function.refined.ensures {
            let term = self.in_rule(|unit| unit.boolean(&inner, &rule.expr, Some(before)));
            self.obligations.push(Obligation {
                site: rule.site,
                goal: Goal::Ensures {
                    function: function.name.clone(),
                    name: rule.name.clone(),
                },
                path: path.clone(),
                term,
                approximate: self.approximate || self.calls_command,
                aside: false,
                called_with: None,
            });
        }
    }

    /// The proofs in `Joins::proved` that `term`, asked where obligation `index`
    /// is, holds in every run that comes here, when there are.
    fn holds_here(&mut self, index: usize, term: String, steps: Steps) -> Option<Vec<usize>> {
        // What it changed may be nothing that this reads.
        let joins = self.joins.as_ref().expect("a reading that settles");
        if let Some(proofs) = joins.holds.get(&(self.guards.clone(), term.clone())) {
            return Some(proofs.clone());
        }
        let mut path = self.guards.clone();
        path.extend(self.passed.iter().cloned());
        let obligation = Obligation {
            site: 0,
            goal: Goal::Begins(0),
            path,
            term,
            approximate: true,
            aside: false,
            called_with: None,
        };
        let joins = self.joins.as_ref().expect("a reading that settles");
        let proof = self.settled_proof(index, &joins.assumed, &obligation, steps)?;
        let joins = self.joins.as_mut().expect("a reading that settles");
        joins.proved.push(proof);
        Some(vec![joins.proved.len() - 1])
    }

    /// The lines in which a script for the obligation `index` says what was
    /// proved where an `if` ended, each with the proof of it.
    pub(super) fn settled_facts(&self, index: usize) -> Vec<(String, usize)> {
        let mut out = Vec::new();
        for fact in self.extra.iter().chain(&self.round_facts) {
            if fact.from <= index && !fact.settled.is_empty() {
                let line = self.ended_before(index, format!("(assert {})", fact.said));
                out.extend(fact.settled.iter().map(|&proof| (line.clone(), proof)));
            }
        }
        out
    }

    /// Notes `proof`, of what this read, for Lean to re-check.
    pub(super) fn record(&self, path: &str, span: Span, what: &str, proof: Proof) {
        match &self.joins {
            Some(joins) => joins.record_as(path, span, what, proof, None),
            None => certify::record(path, span, what, None, &proof.script),
        }
    }

    /// Notes what was proved where `if`s end.
    pub(super) fn record_settled(&mut self, path: &str, span: Span) {
        let Some(joins) = &mut self.joins else { return };
        for (k, proof) in std::mem::take(&mut joins.proved).into_iter().enumerate() {
            joins.record_as(path, span, EACH, proof, Some(k));
        }
    }

    /// The proof of `obligation`, of the body of `function`, in the way it was
    /// read ([`Reading`]).
    pub(super) fn row_proof(
        &self,
        body: &[FnStmt],
        index: usize,
        assumed: &[String],
        obligation: &Obligation,
    ) -> Option<Proof> {
        if self.joins.is_some() {
            return self.settled_proof(index, assumed, obligation, Steps::All);
        }
        // Of what reads none of the calls that were kept the next readings know more. A
        // loop's is asked all the same: what comes after may rest on it.
        let kept = |o: &Obligation| o.term.contains("kept ");
        if self.keeps_calls.is_some()
            && !(kept(obligation)
                || matches!(obligation.goal, Goal::Loop { .. })
                    && self.obligations.iter().any(kept))
        {
            return None;
        }
        let script = self.script(index, assumed, obligation);
        if self.keeps_calls.is_some() {
            return proved_within(&script, BUDGET / 50).then(|| Proof::new("", script, &[]));
        }
        if let Constants::Values(_) = self.constants {
            if self.is_open(obligation, &script) {
                return None;
            }
            let first = self.proved_first(index, &script, &[assumed, &obligation.path]);
            let proved = first.map(|(_, script)| script).or_else(|| {
                match solve_lemma(&script, &self.sums) {
                    Answer::Proved(_, proved) => Some(proved.unwrap_or(script)),
                    _ => None,
                }
            });
            return proved.map(|script| Proof::new("", script, &[]));
        }
        let proved = script.len() < MAX_TERM && at_once(body, &script);
        proved.then(|| Proof::new("", script, &[]))
    }

    /// The proof of `obligation`, first without what is said of what was
    /// changed since.
    fn settled_proof(
        &self,
        index: usize,
        assumed: &[String],
        obligation: &Obligation,
        steps: Steps,
    ) -> Option<Proof> {
        // What a place held before the round being read is not known yet, so nothing is
        // proved of it.
        let mut read = obligation.path.iter().chain([&obligation.term]);
        if read.any(|text| super::changes::of_a_round(text)) {
            return None;
        }
        let script = &self.script(index, assumed, obligation);
        let lately = self.lately(script);
        let short = lately.as_deref().unwrap_or(script);
        if let Steps::Few = steps {
            let proof = || Proof::new(short, short.to_string(), &self.settled_facts(index));
            return proved_within(short, BUDGET / 50).then(proof);
        }
        // More of the sums only when it is not proved without that.
        let more = self.sums.with_more(short, super::sums::More::All);
        let whole = lately.as_ref().map(|_| script.as_str());
        for script in ([short].into_iter()).chain(more.as_deref()).chain(whole) {
            if let Answer::Proved(used, proved) = solve_lemma(script, &self.sums)
                && !fragile(used)
            {
                let proved = proved.unwrap_or_else(|| script.to_string());
                return Some(Proof::new(script, proved, &self.settled_facts(index)));
            }
        }
        None
    }

    /// `script` with the facts that its goal reads, or that say something of
    /// what those read, without those that name what is gone; `None` where
    /// that is all of them.
    fn lately(&self, script: &str) -> Option<String> {
        let gone = &self.joins.as_ref()?.gone;
        let last = script.trim_end().rfind('\n').map_or(0, |at| at + 1);
        let (facts, goal) = script.split_at(last);
        let mut read: HashSet<&str> = names_in(goal).into_iter().collect();
        // Those not taken yet, each with what it names.
        let mut left: Vec<(usize, Vec<&str>)> = (facts.lines().enumerate())
            .filter(|(_, line)| line.starts_with("(assert "))
            .map(|(at, line)| (at, names_in(line)))
            .filter(|(_, names)| !names.iter().any(|name| gone.contains(*name)))
            .collect();
        let mut taken: HashSet<usize> = HashSet::new();
        loop {
            let before = taken.len();
            left.retain(|(at, names)| {
                let reads = names.is_empty() || names.iter().any(|name| read.contains(name));
                if reads {
                    taken.insert(*at);
                    read.extend(names);
                }
                !reads
            });
            if taken.len() == before {
                break;
            }
        }
        let mut out = String::with_capacity(script.len());
        for (at, line) in facts.lines().enumerate() {
            if !line.starts_with("(assert ") || taken.contains(&at) {
                out.push_str(line);
                out.push('\n');
            }
        }
        out.push_str(goal);
        (out.len() < script.len()).then_some(out)
    }

    /// The names that nothing in `env` reads are gone: those made since the
    /// last `if`, and those of what it left.
    fn forget(&mut self, env: &Env<'p>) {
        let mut read = Names {
            lists: &self.lists,
            seen: HashSet::new(),
            found: HashSet::new(),
        };
        (env.params.iter())
            .chain(env.lets.iter().flatten())
            .for_each(|sym| read.sym(sym));
        self.guards.iter().for_each(|guard| read.text(guard));
        let names = (self.consts.list.iter().map(|(n, ..)| n))
            .chain(self.funs.list.iter().map(|(n, ..)| n))
            .filter(|name| !read.has(name))
            .cloned()
            .collect();
        let joins = self.joins.as_mut().expect("a reading that settles");
        joins.gone = names;
        joins.gone.retain(|name| !joins.given.contains(name));
    }

    /// The line `s` of `block` was read.
    pub(super) fn made(&mut self, env: &Env<'p>, block: &[FnStmt], s: &FnStmt) {
        let (Some(joins), Some(function)) = (&mut self.joins, env.function) else {
            return;
        };
        let own = joins.body.is_some_and(|b| std::ptr::eq(b, function));
        let branches = matches!(
            s,
            FnStmt::If { .. }
                | FnStmt::Match { .. }
                | FnStmt::For { .. }
                | FnStmt::Repeat { .. }
                | FnStmt::Try { .. }
        );
        if own && !branches && std::ptr::eq(block, &function.body[..]) && self.stack.len() <= 1 {
            let mut slots = Vec::new();
            assigned(std::slice::from_ref(s), &mut slots);
            let made = slots.into_iter().filter(|s| env.lets[*s].is_some());
            joins
                .made
                .extend(made.map(|s| function.refined.lets[s].clone()));
        }
    }

    /// The body gave `value` on some of its runs.
    pub(super) fn gives(&mut self, value: &Sym) {
        if self.joins.is_none() {
            return;
        }
        let mut read = Names {
            lists: &self.lists,
            seen: HashSet::new(),
            found: HashSet::new(),
        };
        read.sym(value);
        let found: Vec<String> = (self.consts.list.iter().map(|(n, ..)| n))
            .chain(self.funs.list.iter().map(|(n, ..)| n))
            .filter(|name| read.has(name))
            .cloned()
            .collect();
        let joins = self.joins.as_mut().expect("a reading that settles");
        joins.given.extend(found);
    }

    /// The `if` ended, which began with `before` in the slots, where there is
    /// too much to read to find what always fails: each list it changed is
    /// some list.
    pub(super) fn some_lists(&mut self, env: &mut Env<'p>, before: &[Option<Sym>]) {
        let inside = self.bound > 0 || !self.position.is_empty();
        let Some(function) = env.function.filter(|_| !inside) else {
            return;
        };
        let outer = std::mem::replace(&mut self.unknown_entities, true);
        let mut facts = Vec::new();
        for (s, was) in before.iter().enumerate() {
            let (Some(was), Some(now)) = (was, env.lets[s].clone()) else {
                continue;
            };
            let ty = &function.refined.lets[s];
            let new = self.some(ty, was, &now, true);
            if new != now {
                self.valid(ty, &new, &mut facts);
                env.lets[s] = Some(new);
            }
        }
        self.unknown_entities = outer;
        facts.into_iter().for_each(|fact| self.known(fact));
    }

    /// Some value of type `ty` that is `now` where that is what it `was`, or
    /// with `lists` where that holds no list.
    fn some(&mut self, ty: &Ty, was: &Sym, now: &Sym, lists: bool) -> Sym {
        fn holds_list(sym: &Sym) -> bool {
            match sym {
                Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) => false,
                Sym::Items(..) | Sym::List(_) => true,
                Sym::Option { value, .. } => holds_list(value),
                Sym::Record(_, parts) | Sym::Choice { cases: parts, .. } => {
                    parts.iter().any(holds_list)
                }
                Sym::Entity { fields, held, .. } => fields.iter().chain(held).any(holds_list),
            }
        }
        if was == now || (lists && !holds_list(now)) {
            return now.clone();
        }
        self.fresh += 1;
        let name = format!("after {}", self.fresh);
        match (was, now) {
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
            ) => {
                let owner = self.owner(*entity);
                let fields = (a.iter().zip(b).enumerate())
                    .map(|(k, (a, b))| self.some(&owner.field_type(k), a, b, lists))
                    .collect();
                let whole = self.any_owner(*entity, &|part| format!("{part} {name}"), false);
                let Sym::Entity {
                    mut tags, mut held, ..
                } = whole
                else {
                    unreachable!("an entity");
                };
                for d in 0..owner.dims.len() {
                    let range = self.held_range(*entity, d);
                    let (was, now) = (&h[range.clone()], &i[range.clone()]);
                    if (x[d] == y[d] && was == now) || (lists && !now.iter().any(holds_list)) {
                        tags[d].clone_from(&y[d]);
                        held.splice(range.clone(), i[range].iter().cloned());
                    }
                }
                Sym::Entity {
                    entity: *entity,
                    fields,
                    tags,
                    held,
                }
            }
            _ => self.any(ty, &name, false),
        }
    }
}
