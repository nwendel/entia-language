//! Which name holds an aggregate (SPEC.md §7.28.2).
//!
//! An aggregate is a value: a `let`, a `var`, a list, an `Option`, a loop's
//! name, a parameter of a command and what a command gives back may all hold
//! the same one. When it is changed, stored or deleted by one of those names,
//! what the others hold is not the one to go on with. So a command changes
//! nothing twice, stores nothing twice and reads nothing that is out of date,
//! wherever an aggregate came from.
//!
//! This follows every command through its body, with the names that may hold
//! the same aggregate, and says where one that is not the one any more is
//! used. It also says whether a store holds what is deleted (SPEC.md §7.16.3),
//! and which `let`s the result of a run does not show any more
//! ([`FnStmt::Drop`]).

use crate::belongs::each;
use crate::core::Ty;
use crate::run::{Expr, FnStmt, Function, Program};
use crate::standard::StoreOp;
use crate::states::Making;
use entia_diagnostics::{Code, Diagnostic};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Where an aggregate came from. Two values that share one may hold the same
/// aggregate; two that share none do not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum From {
    /// Made, or given by a store, at this place of the program: the last one
    /// there, or (`true`) one of those before.
    Place(usize, bool),
    /// A parameter.
    Param(usize),
    /// An item of the list a loop walks: of this round, or (`true`) of one
    /// before.
    Item(usize, bool),
}

/// Whether a store holds an aggregate, on one of the ways it came here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Store {
    No,
    Yes,
    /// As the one the caller gives for this parameter.
    Param(usize),
}

/// On all of them.
type Stores = BTreeSet<Store>;

/// What was done with an aggregate by another name, in the order of how much
/// is left to do with this one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Done {
    /// A store took it: it is still what it was.
    Stored,
    Changed,
    /// An `Unidentified<...>` that a store's `insert` took.
    Inserted,
    /// One that `withIdentity` took.
    Identified,
    Deleted,
    /// What a deletion gave, once a store's `delete` took it.
    Given,
}

impl Done {
    fn readable(self) -> bool {
        self == Done::Stored
    }
}

/// What is known of the aggregates in a value.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Held {
    from: BTreeSet<From>,
    /// It may hold one of them more than once.
    twice: bool,
    store: Stores,
    /// What was done with one of them by another name, and at which place.
    done: Option<(Done, usize)>,
}

impl Held {
    fn new(from: From, store: Store) -> Held {
        Held {
            from: BTreeSet::from([from]),
            store: Stores::from([store]),
            ..Held::default()
        }
    }

    fn mark(&mut self, done: Done, at: usize) {
        let more = self
            .done
            .is_none_or(|(before, place)| done > before || done == before && at < place);
        if more {
            self.done = Some((done, at));
        }
    }

    /// One of the two.
    fn or(&mut self, other: Held) {
        self.from.extend(other.from);
        self.twice |= other.twice;
        self.store.extend(other.store);
        if let Some((done, at)) = other.done {
            self.mark(done, at);
        }
    }

    /// Without what is not known where it came from.
    fn renamed(&mut self, rename: &dyn Fn(From) -> Vec<From>) {
        self.from = self.from.iter().flat_map(|f| rename(*f)).collect();
    }
}

/// What is known at a place of a body.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Known {
    slots: Vec<Held>,
    /// The lists of the loops around, the outer first, as their rounds read
    /// them.
    loops: Vec<(usize, Held)>,
    /// What deletions gave that no store's `delete` took yet, by the places
    /// of the deletions.
    owed: BTreeMap<usize, Held>,
    /// What was read already of the expression being read.
    hand: Vec<Held>,
}

impl Known {
    fn all(&mut self) -> impl Iterator<Item = &mut Held> {
        (self.slots.iter_mut())
            .chain(self.hand.iter_mut())
            .chain(self.loops.iter_mut().map(|(_, list)| list))
            .chain(self.owed.values_mut())
    }

    fn or(&mut self, other: Known) {
        for (mine, other) in self.slots.iter_mut().zip(other.slots) {
            mine.or(other);
        }
        for ((_, mine), (_, other)) in self.loops.iter_mut().zip(other.loops) {
            mine.or(other);
        }
        for (at, other) in other.owed {
            self.owed.entry(at).or_default().or(other);
        }
    }

    /// One more is made or given at `place`: those before are others.
    fn another(&mut self, place: usize, store: Store) -> Held {
        let older = |f: From| match f {
            From::Place(p, false) if p == place => vec![From::Place(p, true)],
            f => vec![f],
        };
        self.all().for_each(|held| held.renamed(&older));
        Held::new(From::Place(place, false), store)
    }

    fn depth(&self, of: usize) -> usize {
        let at = self.loops.iter().position(|(l, _)| *l == of);
        at.expect("a loop around")
    }

    /// Whether `a` and `b` may be the same one; not counting what comes
    /// through an item of the loop `but`.
    fn same(&self, a: From, b: From, but: Option<usize>) -> bool {
        let list = |l: usize| &self.loops[self.depth(l)].1.from;
        match (a, b) {
            (From::Item(l, _), _) | (_, From::Item(l, _)) if Some(l) == but => false,
            (From::Item(l, x), From::Item(m, y)) if l == m => x == y,
            (From::Item(l, _), From::Item(m, _)) if self.depth(l) < self.depth(m) => {
                list(m).iter().any(|f| self.same(a, *f, but))
            }
            (From::Item(l, _), _) => list(l).iter().any(|f| self.same(*f, b, but)),
            (_, From::Item(m, _)) => list(m).iter().any(|f| self.same(a, *f, but)),
            (a, b) => a == b,
        }
    }

    fn overlap(&self, a: &Held, b: &Held, but: Option<usize>) -> bool {
        (a.from.iter()).any(|a| b.from.iter().any(|b| self.same(*a, *b, but)))
    }

    /// The store does not keep what the slot `gone` was deleted from.
    fn settled(&mut self, gone: usize) {
        let mut owed = std::mem::take(&mut self.owed);
        owed.retain(|_, one| !self.overlap(one, &self.slots[gone], None));
        self.owed = owed;
    }

    /// The parameters that may have given one of these.
    fn params(&self, of: &Held, out: &mut BTreeSet<usize>) {
        for from in &of.from {
            match from {
                From::Param(p) => {
                    out.insert(*p);
                }
                From::Item(l, _) => self.params(&self.loops[self.depth(*l)].1, out),
                From::Place(..) => {}
            }
        }
    }
}

/// What is known on each way a body came here, by how the calls after `try`
/// that no `when` asked yet ended: the slot of the tag, and whether it
/// failed. No way at all where no run comes.
type Ways = BTreeMap<Vec<(usize, bool)>, Known>;

/// How many such calls are told apart.
const ASKED_LATER: usize = 3;

fn join(into: &mut Ways, from: Ways) {
    for (key, known) in from {
        match into.entry(key) {
            std::collections::btree_map::Entry::Occupied(mut at) => at.get_mut().or(known),
            std::collections::btree_map::Entry::Vacant(at) => {
                at.insert(known);
            }
        }
    }
}

/// The ways with the call of `tag` told apart no longer.
fn asked(ways: Ways, tag: usize) -> Ways {
    let mut out = Ways::new();
    for (mut key, known) in ways {
        key.retain(|(t, _)| *t != tag);
        join(&mut out, Ways::from([(key, known)]));
    }
    out
}

/// What a caller knows of a command or a function.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Does {
    /// What it does with the aggregates of each parameter.
    takes: Vec<Option<Done>>,
    /// Whether a store must hold those (`true`) or may not.
    needs: Vec<Option<bool>>,
    gives: Held,
}

struct Follow<'p> {
    program: &'p Program,
    making: Making<'p>,
    /// By the place of a function among the program's.
    functions: Vec<Option<Does>>,
    commands: HashMap<&'p str, Does>,
    out: Vec<Diagnostic>,
    /// After which statements which slots are not shown any more.
    drops: HashMap<*const FnStmt, BTreeSet<usize>>,
    /// The `let`s that take an aggregate over instead of making one.
    taken: HashSet<*const FnStmt>,
}

/// One body.
struct Body<'f, 'p> {
    all: &'f mut Follow<'p>,
    of: &'p Function,
    does: Does,
    /// Whether this reading reports: the last one of a loop's rounds.
    report: bool,
    /// The slots a run's result may show.
    shown: HashSet<usize>,
    /// The statement being read, the `try` around it if there is one.
    now: *const FnStmt,
    /// What was known at the start of a round of each loop when it was last
    /// read, and whether its items were told apart. A loop around only adds to
    /// that, so reading goes on from it, and a loop in a loop in a loop is not
    /// read from the beginning every time.
    heads: HashMap<usize, (bool, Ways)>,
}

/// Whether a store holds what is in `slot`.
fn stores(ways: &Ways, slot: usize) -> Stores {
    (ways
        .values()
        .flat_map(|known| &known.slots[slot].store)
        .copied())
    .collect()
}

fn place<T>(of: &T) -> usize {
    std::ptr::from_ref(of) as usize
}

/// Whether the aggregates of the place `p` are made in `e`.
fn made_in(e: &Expr, p: usize) -> bool {
    place(e) == p || e.children().into_iter().any(|e| made_in(e, p))
}

fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::At { of, .. } => bare(of),
        e => e,
    }
}

impl<'p> Follow<'p> {
    /// Whether an aggregate may be read out of a value of type `ty`: of a
    /// function only out of what it gives, whatever it read where it was
    /// written (SPEC.md §7.50.2).
    fn holds(&self, ty: &Ty) -> bool {
        fn holds<'t>(program: &'t Program, ty: &'t Ty, seen: &mut HashSet<&'t str>) -> bool {
            match ty {
                Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Deleted(_) => true,
                Ty::List(of) | Ty::Option(of) | Ty::Refined { base: of, .. } => {
                    holds(program, of, seen)
                }
                Ty::ValueRef(name) if seen.insert(name) => {
                    let value = program.values.iter().find(|v| v.name == *name);
                    value.is_some_and(|v| v.fields.iter().any(|f| holds(program, &f.ty, seen)))
                }
                Ty::Choice(name) if seen.insert(name) => {
                    if name.starts_with("function(") {
                        let calls = program.functions.iter().find(|f| f.name == *name);
                        return calls.is_some_and(|f| holds(program, &f.result, seen));
                    }
                    let choice = program.choices.iter().find(|c| c.name == *name);
                    choice.is_some_and(|c| c.cases.iter().any(|c| holds(program, c, seen)))
                }
                _ => false,
            }
        }
        holds(self.program, ty, &mut HashSet::new())
    }

    fn body(&mut self, of: &'p Function, report: bool) -> Does {
        let mut shown = HashSet::new();
        each(&of.body, &mut |s| {
            if let FnStmt::Make { slot, .. }
            | FnStmt::Act { slot, .. }
            | FnStmt::Identify { slot, .. } = s
            {
                shown.insert(*slot);
            }
        });
        let params = of.params.len();
        let mut body = Body {
            all: self,
            of,
            does: Does {
                takes: vec![None; params],
                needs: vec![None; params],
                gives: Held::default(),
            },
            report,
            shown,
            now: std::ptr::null(),
            heads: HashMap::new(),
        };
        let start = Known {
            slots: vec![Held::default(); of.let_types.len()],
            ..Known::default()
        };
        let end = body.block(&of.body, Ways::from([(Vec::new(), start)]));
        body.ends(&end);
        body.does
    }

    /// Works out what the functions that give aggregates give.
    fn functions(&mut self) {
        let which: Vec<usize> = (0..self.program.functions.len())
            .filter(|k| {
                let f = &self.program.functions[*k];
                f.makes().is_none() && self.holds(&f.result)
            })
            .collect();
        for k in &which {
            self.functions[*k] = Some(Does::default());
        }
        loop {
            let mut more = false;
            for k in &which {
                let does = Some(self.body(&self.program.functions[*k], false));
                more |= does != self.functions[*k];
                self.functions[*k] = does;
            }
            if !more {
                return;
            }
        }
    }

    /// A command, after those it calls.
    fn command(&mut self, of: &'p Function) {
        if self.commands.contains_key(of.name.as_str()) {
            return;
        }
        let mut called = Vec::new();
        each(&of.body, &mut |s| {
            if let FnStmt::Command { command, .. } = s {
                called.extend(self.program.commands.iter().find(|c| c.name == *command));
            }
        });
        called.into_iter().for_each(|c| self.command(c));
        let does = self.body(of, true);
        self.commands.insert(&of.name, does);
    }
}

impl<'p> Body<'_, 'p> {
    fn ty(&self, slot: usize) -> &'p Ty {
        self.of
            .refined
            .lets
            .get(slot)
            .unwrap_or(&self.of.let_types[slot])
    }

    fn say(
        &mut self,
        code: Code,
        at: usize,
        message: String,
        found: String,
        related: Option<(usize, &str)>,
    ) {
        if !self.report {
            return;
        }
        let mut d =
            Diagnostic::new(code, self.of.file(at), self.of.sites[at], message).with_found(found);
        if let Some((before, what)) = related.filter(|(before, _)| *before != at) {
            d = d.with_related(self.of.file(before), self.of.sites[before], what);
        }
        // One is enough where the same is used twice, as the list of a loop
        // is before its first round and in each.
        let same = |o: &Diagnostic| o.code == d.code && o.file == d.file && o.span == d.span;
        if !self.all.out.iter().any(same) {
            self.all.out.push(d);
        }
    }

    /// What is used at `at` is not the one any more: `done` with it at
    /// `before`, by another name or in an earlier round.
    fn not_the_one(&mut self, at: usize, (done, before): (Done, usize)) {
        let name = (self.of.read_names.get(&at)).map_or("what is given here", String::as_str);
        let again = at == before;
        let (code, message, what) = match done {
            Done::Stored => (
                Code::OutOfDate,
                format!(
                    "a store was given {name} by another name: go on with that one, or with the \
                     one the store gives"
                ),
                "stored here",
            ),
            Done::Changed if again => (
                Code::OutOfDate,
                format!(
                    "{name} was changed here already on an earlier turn of the loop, and still \
                     is what it was before that"
                ),
                "changed here",
            ),
            Done::Changed => (
                Code::OutOfDate,
                format!(
                    "{name} is out of date: what it holds was changed by another name before \
                     this; go on with that one, or read what you need here before the change"
                ),
                "changed here",
            ),
            Done::Inserted | Done::Identified if again => (
                Code::InsertedAlready,
                format!(
                    "{name} is made outside this loop and would {} on every turn; make it inside \
                     the loop",
                    match done {
                        Done::Inserted => "be inserted",
                        _ => "get an identity",
                    }
                ),
                "",
            ),
            Done::Inserted => (
                Code::InsertedAlready,
                format!(
                    "{name} was given to `insert` before; the aggregate it became is the one to \
                     use"
                ),
                "given to `insert` here",
            ),
            Done::Identified => (
                Code::InsertedAlready,
                format!(
                    "{name} got its identity before; the aggregate it became is the one to use"
                ),
                "given its identity here",
            ),
            Done::Deleted if again => (
                Code::UsedAfterDelete,
                format!("{name} would be deleted on every turn of this loop"),
                "",
            ),
            Done::Deleted => (
                Code::UsedAfterDelete,
                format!("{name} was deleted before this"),
                "deleted here",
            ),
            Done::Given if again => (
                Code::UsedAfterDelete,
                format!("{name} would be given to `delete` on every turn of this loop"),
                "",
            ),
            Done::Given => (
                Code::UsedAfterDelete,
                format!("{name} was given to `delete` before this"),
                "given here",
            ),
        };
        let found = name.trim_matches('`').to_string();
        self.say(code, at, message, found, Some((before, what)));
    }

    /// The value of `e`, whose reading is all this does. `params` are the
    /// parameters, and `at` is the place around it.
    fn value(
        &mut self,
        known: &mut Known,
        params: &[Held],
        e: &'p Expr,
        at: Option<usize>,
    ) -> Held {
        match e {
            Expr::At { site, of } => self.value(known, params, of, Some(*site)),
            Expr::Param(p) => params.get(*p).cloned().unwrap_or_default(),
            Expr::Let(k) => {
                let mut held = known.slots[*k].clone();
                // Said once, where the name is; a place that is no name of the
                // program hands it on to where it is used.
                if let Some(at) = at
                    && let Some(done) = held.done.take_if(|(done, _)| !done.readable())
                {
                    self.not_the_one(at, done);
                }
                held
            }
            Expr::List { .. } | Expr::ListAppend { .. } => {
                let mut all = Held::default();
                for part in self.values(known, params, e.children(), at) {
                    all.twice |= known.overlap(&all, &part, None);
                    all.or(part);
                }
                all
            }
            Expr::ListMap { of, item }
            | Expr::ListAll { of, item, .. }
            | Expr::ListUpdate { of, item, .. } => {
                let mut list = self.value(known, params, of, at);
                if let Expr::ListUpdate { position, .. } = e {
                    self.value(known, params, position, at);
                }
                let twice = std::mem::take(&mut list.twice);
                let mut inner = vec![list.clone()];
                inner.extend_from_slice(params);
                known.hand.push(list);
                let mut made = self.value(known, &inner, item, at);
                let list = known.hand.pop().expect("the list");
                // Each round gives one of its own, or one from elsewhere.
                let own = |f: &From| {
                    list.from.contains(f) || matches!(f, From::Place(p, _) if made_in(item, *p))
                };
                made.twice |= twice || !made.from.iter().all(own);
                if let Expr::ListUpdate { .. } = e {
                    made.or(list);
                }
                made
            }
            Expr::Call { function, args } => {
                let args = self.values(known, params, args, at);
                let of = &self.all.program.functions[*function];
                if !self.all.holds(&of.result) {
                    return Held::default();
                }
                match self.all.functions[*function].clone() {
                    Some(does) => self.given(known, place(e), &does.gives, args),
                    // A constructor.
                    None => known.another(place(e), Store::No),
                }
            }
            Expr::Case { choice, .. }
                if !(self.all)
                    .holds(&Ty::Choice(self.all.program.choices[*choice].name.clone())) =>
            {
                self.values(known, params, e.children(), at);
                Held::default()
            }
            Expr::Entity { .. } => {
                self.values(known, params, e.children(), at);
                known.another(place(e), Store::No)
            }
            e => {
                let mut all = Held::default();
                for part in self.values(known, params, e.children(), at) {
                    all.or(part);
                }
                all
            }
        }
    }

    /// The values of `parts`, read one after the other: what a later one
    /// makes is another than what an earlier one gave.
    fn values(
        &mut self,
        known: &mut Known,
        params: &[Held],
        parts: impl IntoIterator<Item = &'p Expr>,
        at: Option<usize>,
    ) -> Vec<Held> {
        let before = known.hand.len();
        for part in parts {
            let part = self.value(known, params, part, at);
            known.hand.push(part);
        }
        known.hand.split_off(before)
    }

    /// What a call at `at` that gives `gives` gives, of these arguments.
    fn given(&mut self, known: &mut Known, at: usize, gives: &Held, args: Vec<Held>) -> Held {
        let mut out = Held::default();
        let before = known.hand.len();
        known.hand.extend(args);
        if (gives.from.iter()).any(|f| matches!(f, From::Place(..))) {
            out = known.another(at, Store::No);
        }
        let args = known.hand.split_off(before);
        out.twice = gives.twice;
        out.store = (gives.store.iter())
            .flat_map(|store| match store {
                Store::Param(p) => args.get(*p).map(|a| a.store.clone()).unwrap_or_default(),
                store => Stores::from([*store]),
            })
            .collect();
        let mut before = Held::default();
        for from in &gives.from {
            if let From::Param(p) = from
                && let Some(arg) = args.get(*p)
            {
                let arg = arg.clone();
                out.twice |= arg.twice || known.overlap(&before, &arg, None);
                before.or(arg.clone());
                out.from.extend(&arg.from);
                if let Some((done, at)) = arg.done {
                    out.mark(done, at);
                }
            }
        }
        out
    }

    /// `done` with what `by` holds, at `at`, by the name of the slot `but`:
    /// no other name holds the one to go on with.
    fn take(&mut self, known: &mut Known, by: &Held, done: Done, at: usize, but: Option<usize>) {
        for k in 0..known.slots.len() {
            let gone = matches!(self.ty(k), Ty::Deleted(_));
            if Some(k) == but
                || gone != (done == Done::Given)
                || !known.overlap(&known.slots[k], by, None)
            {
                continue;
            }
            known.slots[k].mark(done, at);
            if self.report && self.shown.contains(&k) {
                self.all.drops.entry(self.now).or_default().insert(k);
            }
        }
        for l in 0..known.loops.len() {
            if done != Done::Given && known.overlap(&known.loops[l].1, by, Some(known.loops[l].0)) {
                known.loops[l].1.mark(done, at);
            }
        }
        if done != Done::Given {
            let mut params = BTreeSet::new();
            known.params(by, &mut params);
            for p in params {
                self.does.takes[p] = self.does.takes[p].max(Some(done));
            }
        }
    }

    /// The slot named at `at`, to change it or give it away.
    fn named(&mut self, known: &Known, slot: usize, at: usize) -> Held {
        let mut held = known.slots[slot].clone();
        if let Some(done) = held.done.take() {
            self.not_the_one(at, done);
        }
        held
    }

    fn deletion(&self, aggregate: &str, action: &str) -> bool {
        (self.all.program.bodies.iter())
            .find(|b| b.owner == aggregate)
            .is_some_and(|b| b.deletions.iter().any(|d| d.name == action))
    }

    /// A store holds the aggregate given for a parameter (`true`) or none
    /// does, or the deletion at `at` does not fit it.
    fn need(&mut self, param: usize, stored: bool, at: usize) {
        match self.does.needs[param] {
            Some(before) if before != stored => self.on_some_paths(at),
            _ => self.does.needs[param] = Some(stored),
        }
    }

    /// What a deletion at `at` is of is held by a store (`stored`), or by
    /// none: whether it can be. That it is on some paths only is said.
    fn fits(&mut self, stores: &Stores, stored: bool, at: usize) -> bool {
        if stores.contains(&Store::No) && stores.contains(&Store::Yes) {
            self.on_some_paths(at);
            return true;
        }
        for store in stores {
            match store {
                Store::Param(p) => self.need(*p, stored, at),
                have if (*have == Store::Yes) != stored => return false,
                _ => {}
            }
        }
        true
    }

    fn on_some_paths(&mut self, at: usize) {
        self.say(
            Code::StoreDeletion,
            at,
            "a store holds what is deleted here on some paths to here and no store on others: \
             delete it on each path"
                .to_string(),
            "a deletion".to_string(),
            None,
        );
    }

    fn left_over(&mut self, owed: &BTreeMap<usize, Held>) {
        for (at, held) in owed {
            if held.store.contains(&Store::Yes) || !self.fits(&held.store, false, *at) {
                self.say(
                    Code::StoreDeletion,
                    *at,
                    "a run can go on from this deletion without giving what it gives to the \
                     store's `delete`, so the store would keep what was deleted: every run needs \
                     a `FileDb.delete(...)` of it before it ends and before the name that holds \
                     it gets another"
                        .to_string(),
                    "a deletion the store does not see".to_string(),
                    None,
                );
            }
        }
    }

    /// The slot `slot` holds another from here on: what a deletion gave has
    /// one holder, so what `slot` held can go to no store's `delete` any more.
    fn lost(&mut self, known: &mut Known, slot: usize) {
        if !matches!(self.ty(slot), Ty::Deleted(_)) {
            return;
        }
        let owed = std::mem::take(&mut known.owed);
        let (lost, owed) =
            (owed.into_iter()).partition(|(_, one)| known.overlap(&known.slots[slot], one, None));
        known.owed = owed;
        self.left_over(&lost);
    }

    /// A run ends well here.
    fn ends(&mut self, ways: &Ways) {
        for known in ways.values() {
            self.left_over(&known.owed);
        }
    }

    fn block(&mut self, block: &'p [FnStmt], mut ways: Ways) -> Ways {
        let mut before: Option<&FnStmt> = None;
        for statement in block {
            if ways.is_empty() {
                break;
            }
            // What a deletion gives is kept right before it.
            let kept = match before {
                Some(FnStmt::Let { slot, value }) if matches!(self.ty(*slot), Ty::Deleted(_)) => {
                    match value {
                        Expr::Let(of) if !matches!(self.ty(*of), Ty::Deleted(_)) => Some(*of),
                        _ => None,
                    }
                }
                _ => None,
            };
            ways = self.statement(statement, ways, kept);
            before = Some(statement);
        }
        ways
    }

    fn statement(&mut self, statement: &'p FnStmt, mut ways: Ways, kept: Option<usize>) -> Ways {
        let around = self.now;
        if !matches!(statement, FnStmt::Try { .. }) && around.is_null() {
            self.now = statement;
        }
        let params: Vec<Held> = (self.of.params.iter().enumerate())
            .map(|(p, param)| match self.all.holds(&param.ty) {
                true => Held::new(From::Param(p), Store::Param(p)),
                false => Held::default(),
            })
            .collect();
        let read = |this: &mut Self, ways: &mut Ways, e: &'p Expr| {
            for known in ways.values_mut() {
                this.value(known, &params, e, None);
            }
        };
        match statement {
            FnStmt::If {
                cond,
                then,
                otherwise,
            } => {
                self.now = around;
                read(self, &mut ways, cond);
                let tag = match cond {
                    Expr::Equal { left, right, .. } => match (&**left, &**right) {
                        (Expr::Let(tag), Expr::Int(k))
                            if ways.keys().any(|key| key.iter().any(|(t, _)| t == tag)) =>
                        {
                            Some((*tag, *k > 0))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let (mut yes, mut no) = (ways.clone(), ways);
                if let Some((tag, failed)) = tag {
                    yes.retain(|key, _| !key.contains(&(tag, !failed)));
                    if !failed {
                        no.retain(|key, _| !key.contains(&(tag, false)));
                    }
                }
                let mut end = self.block(then, yes);
                let otherwise = self.block(otherwise, no);
                join(&mut end, otherwise);
                ways = match tag {
                    Some((tag, _)) => asked(end, tag),
                    None => end,
                };
            }
            FnStmt::Match { of, arms } => {
                self.now = around;
                read(self, &mut ways, of);
                let mut end = Ways::new();
                for arm in arms {
                    let arm = self.block(arm, ways.clone());
                    join(&mut end, arm);
                }
                ways = end;
            }
            FnStmt::Try { body, tag, .. } => {
                self.now = statement;
                let mut failed = ways.clone();
                // A store that has no such one keeps none either.
                each(body, &mut |s| {
                    if let FnStmt::Store {
                        op: StoreOp::Delete,
                        slot,
                        ..
                    } = s
                    {
                        failed.values_mut().for_each(|known| known.settled(*slot));
                    }
                });
                let ended = self.block(body, ways);
                self.now = around;
                let with = |ways: Ways, failed: bool| -> Ways {
                    let add = |mut key: Vec<(usize, bool)>| {
                        key.retain(|(t, _)| t != tag);
                        key.push((*tag, failed));
                        key
                    };
                    ways.into_iter().map(|(k, known)| (add(k), known)).collect()
                };
                ways = with(ended, false);
                join(&mut ways, with(failed, true));
                while let Some(first) = (ways.keys())
                    .find(|key| key.len() > ASKED_LATER)
                    .map(|key| key[0].0)
                {
                    ways = asked(ways, first);
                }
            }
            FnStmt::For {
                slot,
                from,
                to,
                body,
                ..
            } => {
                self.now = around;
                read(self, &mut ways, from);
                read(self, &mut ways, to);
                ways = self.rounds(place(statement), ways, body, Some(*slot), &params);
            }
            FnStmt::Repeat { body } => {
                self.now = around;
                self.rounds(place(statement), ways, body, None, &params);
                ways = Ways::new();
            }
            FnStmt::Defer(call) => {
                ways = self.block(std::slice::from_ref(&**call), ways);
            }
            FnStmt::Return(e) => {
                for known in ways.values_mut() {
                    let mut gives = self.value(known, &params, e, None);
                    if !self.all.holds(&self.of.result) {
                        gives = Held::default();
                    }
                    // What is made here is one place to a caller.
                    gives.renamed(&|f| match f {
                        From::Place(..) => vec![From::Place(0, false)],
                        f => vec![f],
                    });
                    let mut params = BTreeSet::new();
                    known.params(&gives, &mut params);
                    gives.from.retain(|f| matches!(f, From::Place(..)));
                    gives.from.extend(params.into_iter().map(From::Param));
                    self.does.gives.or(gives);
                }
                self.ends(&ways);
                ways.clear();
            }
            FnStmt::Stop => {
                self.ends(&ways);
                ways.clear();
            }
            // Nothing is kept of a run that fails.
            FnStmt::Fail { value, .. } => {
                read(self, &mut ways, value);
                ways.clear();
            }
            FnStmt::Act {
                slot,
                args,
                aggregate,
                action,
                site,
                at,
            } => {
                let store = stores(&ways, *slot);
                let deletes = self.deletion(aggregate, action);
                let kept = kept == Some(*slot);
                for known in ways.values_mut() {
                    for arg in args {
                        self.value(known, &params, arg, None);
                    }
                    let held = self.named(known, *slot, *at);
                    if !deletes {
                        self.take(known, &held, Done::Changed, *site, Some(*slot));
                        known.slots[*slot].done = None;
                        // An item of a list, shown as the items around it
                        // are: not.
                        if self.report && held.from.iter().any(|f| matches!(f, From::Item(..))) {
                            self.all.drops.entry(self.now).or_default().insert(*slot);
                        }
                        continue;
                    }
                    if kept {
                        // One of a round before may still be owed.
                        known.owed.entry(*site).or_default().or(held.clone());
                    }
                    self.take(known, &held, Done::Deleted, *at, None);
                }
                if deletes && !kept {
                    let name = (self.of.read_names.get(at))
                        .map_or("this", String::as_str)
                        .trim_matches('`');
                    if !self.fits(&store, false, *site) {
                        self.say(
                            Code::StoreDeletion,
                            *site,
                            format!(
                                "a store holds `{name}`: give what the deletion gives to that \
                                 store's `delete`, as in `FileDb.delete({name}.{action}())`"
                            ),
                            format!("{name}.{action}()"),
                            None,
                        );
                    }
                }
            }
            FnStmt::Store {
                op,
                slot,
                id,
                at,
                store,
                ..
            } => {
                let held_by = stores(&ways, *slot);
                for known in ways.values_mut() {
                    match op {
                        // A second `insert` of one fails when it is run.
                        StoreOp::Insert => {
                            let mut held = known.slots[*slot].clone();
                            if let Some(done) = held.done.take_if(|(done, _)| !done.readable()) {
                                self.not_the_one(*at, done);
                            }
                            self.take(known, &held, Done::Stored, *at, Some(*slot));
                            known.slots[*slot].store = Stores::from([Store::Yes]);
                            known.slots[*slot].done = None;
                        }
                        StoreOp::Assign => {
                            let Some(Expr::Let(source)) = id else {
                                unreachable!("the slot of an `Unidentified<...>`");
                            };
                            let held = self.named(known, *source, *at);
                            self.take(known, &held, Done::Inserted, *at, None);
                            known.slots[*slot] = known.another(place(statement), Store::Yes);
                        }
                        StoreOp::Get | StoreOp::All | StoreOp::Exists => {
                            if let Some(id) = id {
                                self.value(known, &params, id, None);
                            }
                            known.slots[*slot] = match op {
                                StoreOp::Exists => Held::default(),
                                _ => known.another(place(statement), Store::Yes),
                            };
                        }
                        StoreOp::Delete => {
                            let held = self.named(known, *slot, *at);
                            known.settled(*slot);
                            self.take(known, &held, Done::Given, *at, None);
                        }
                    }
                }
                if *op == StoreOp::Delete && !self.fits(&held_by, true, *at) {
                    let Ty::Deleted(of) = self.ty(*slot) else {
                        unreachable!("what a deletion gave");
                    };
                    self.say(
                        Code::StoreDeletion,
                        *at,
                        format!("no store holds the `{of}`: its deletion alone deletes it"),
                        format!("{store}.delete(...)"),
                        None,
                    );
                }
            }
            FnStmt::Identify {
                slot,
                source,
                identity,
                at,
                ..
            } => {
                for known in ways.values_mut() {
                    self.value(known, &params, identity, None);
                    let held = self.named(known, *source, *at);
                    self.take(known, &held, Done::Identified, *at, None);
                    known.slots[*slot] = known.another(place(statement), Store::No);
                }
            }
            FnStmt::Command {
                slot,
                command,
                args,
            } => {
                let does = self.all.commands.get(command.as_str()).cloned();
                let does = does.unwrap_or_default();
                for known in ways.values_mut() {
                    self.call(known, &params, statement, slot.as_ref(), args, &does);
                }
            }
            FnStmt::Let { slot, value } | FnStmt::Make { slot, value, .. } => {
                let holds = self.all.holds(self.ty(*slot));
                // What a deletion gives is kept before it is called, which says
                // what is wrong with what it is called on.
                let gone = matches!(self.ty(*slot), Ty::Deleted(_))
                    && matches!(value, Expr::Let(of) if !matches!(self.ty(*of), Ty::Deleted(_)));
                for known in ways.values_mut() {
                    let mut held = self.value(known, &params, value, None);
                    held.done.take_if(|_| gone);
                    self.lost(known, *slot);
                    // What a deletion gave moves on: one holds it at a time.
                    if let Expr::Let(of) = value
                        && matches!(self.ty(*of), Ty::Deleted(_))
                    {
                        known.slots[*of] = Held::default();
                    }
                    known.slots[*slot] = match holds {
                        true => held,
                        false => Held::default(),
                    };
                }
                let taken = matches!(statement, FnStmt::Let { .. })
                    || self.all.taken.contains(&std::ptr::from_ref(statement));
                if self.report && taken && self.shown.contains(slot) {
                    self.all.drops.entry(self.now).or_default().insert(*slot);
                }
            }
            FnStmt::Check { cond: e, .. } | FnStmt::Write(e) => read(self, &mut ways, e),
            FnStmt::Ask { question, .. } => read(self, &mut ways, question),
            FnStmt::Drop { .. } => {}
        }
        self.now = around;
        ways
    }

    /// A call of a command that does `does`.
    fn call(
        &mut self,
        known: &mut Known,
        params: &[Held],
        statement: &'p FnStmt,
        slot: Option<&usize>,
        args: &'p [Expr],
        does: &Does,
    ) {
        let at = |k: usize| match &args[k] {
            Expr::At { site, .. } => *site,
            _ => unreachable!("an argument with an aggregate has a place"),
        };
        let mut given = self.values(known, params, args, None);
        for k in 0..given.len() {
            if let Some(stored) = does.needs.get(k).copied().flatten()
                && !self.fits(&given[k].store.clone(), stored, at(k))
            {
                let (is, does) = match stored {
                    true => ("no store holds", "deletes it from its store"),
                    false => ("a store holds", "deletes it without its store"),
                };
                let message = format!("{is} what is given here, and the command {does}");
                self.say(
                    Code::StoreDeletion,
                    at(k),
                    message,
                    "an aggregate".into(),
                    None,
                );
            }
            let Some(done) = does.takes.get(k).copied().flatten() else {
                continue;
            };
            if let Some(before) = given[k].done.take() {
                self.not_the_one(at(k), before);
            }
            let twice = given[k].twice.then_some(k).or_else(|| {
                (0..given.len()).find(|j| *j != k && known.overlap(&given[*j], &given[k], None))
            });
            if let Some(other) = twice {
                let message = "the command changes or stores what it is given here, and is given \
                               it more than once"
                    .to_string();
                self.say(
                    Code::OutOfDate,
                    at(other.max(k)),
                    message,
                    "given twice".into(),
                    None,
                );
            }
            let held = given[k].clone();
            self.take(known, &held, done, at(k), None);
        }
        if let Some(slot) = slot {
            let held = match self.all.holds(self.ty(*slot)) {
                true => self.given(known, place(statement), &does.gives, given),
                false => Held::default(),
            };
            known.slots[*slot] = held;
        }
    }

    /// The rounds of a loop, none or more, and what is known after them.
    fn rounds(
        &mut self,
        this: usize,
        mut start: Ways,
        body: &'p [FnStmt],
        counter: Option<usize>,
        params: &[Held],
    ) -> Ways {
        // `for each x in list`: the round's own item.
        let item = match (body.first(), counter) {
            (Some(FnStmt::Let { slot, value }), Some(counter)) => match bare(value) {
                Expr::ListAt { of, position, .. } if *bare(position) == Expr::Let(counter) => {
                    let at = match value {
                        Expr::At { site, .. } => Some(*site),
                        _ => None,
                    };
                    let mut changed = false;
                    if let Expr::Let(list) = bare(of) {
                        each(body, &mut |s| {
                            changed |= matches!(s, FnStmt::Let { slot, .. } if slot == list);
                        });
                    }
                    (!changed && self.all.holds(self.ty(*slot))).then_some((*slot, &**of, at))
                }
                _ => None,
            },
            _ => None,
        };
        // One that may hold an aggregate twice gives any of them in any
        // round.
        let mut lists = Vec::new();
        if let Some((_, of, _)) = item {
            for known in start.values_mut() {
                lists.push(self.value(known, params, of, None));
            }
        }
        let item = item.filter(|_| lists.iter().all(|list| !list.twice));
        if item.is_some() {
            for (known, list) in start.values_mut().zip(lists) {
                known.loops.push((this, list));
            }
        }
        let report = std::mem::replace(&mut self.report, false);
        let mut head = start;
        if let Some((told_apart, before)) = self.heads.remove(&this)
            && told_apart == item.is_some()
        {
            join(&mut head, before);
        }
        loop {
            let end = self.round(this, head.clone(), body, item);
            let mut next = head.clone();
            join(&mut next, end);
            if next == head {
                break;
            }
            head = next;
        }
        self.heads.insert(this, (item.is_some(), head.clone()));
        self.report = report;
        if report {
            self.round(this, head.clone(), body, item);
        }
        if item.is_some() {
            for known in head.values_mut() {
                let (_, list) = known.loops.pop().expect("the loop");
                known.all().for_each(|held| {
                    held.renamed(&|f| match f {
                        From::Item(l, _) if l == this => list.from.iter().copied().collect(),
                        f => vec![f],
                    })
                });
            }
        }
        head
    }

    fn round(
        &mut self,
        this: usize,
        mut ways: Ways,
        body: &'p [FnStmt],
        item: Option<(usize, &'p Expr, Option<usize>)>,
    ) -> Ways {
        let Some((slot, _, at)) = item else {
            return self.block(body, ways);
        };
        for known in ways.values_mut() {
            let older = |f: From| match f {
                From::Item(l, false) if l == this => vec![From::Item(l, true)],
                f => vec![f],
            };
            known.all().for_each(|held| held.renamed(&older));
            let list = &known.loops[known.depth(this)].1;
            let (store, done) = (list.store.clone(), list.done);
            let done = match done {
                Some((done, before)) if !done.readable() => {
                    if let Some(at) = at {
                        self.not_the_one(at, (done, before));
                    }
                    None
                }
                done => done,
            };
            known.slots[slot] = Held {
                from: BTreeSet::from([From::Item(this, false)]),
                twice: false,
                store,
                done,
            };
        }
        self.block(&body[1..], ways)
    }
}

/// The expressions a statement itself has.
pub(crate) fn exprs_mut(statement: &mut FnStmt) -> Vec<&mut Expr> {
    match statement {
        FnStmt::Let { value: e, .. }
        | FnStmt::Make { value: e, .. }
        | FnStmt::If { cond: e, .. }
        | FnStmt::Match { of: e, .. }
        | FnStmt::Return(e)
        | FnStmt::Check { cond: e, .. }
        | FnStmt::Write(e)
        | FnStmt::Ask { question: e, .. }
        | FnStmt::Fail { value: e, .. }
        | FnStmt::Identify { identity: e, .. } => vec![e],
        FnStmt::For {
            from,
            to,
            invariants,
            ..
        } => (invariants.iter_mut().map(|i| &mut i.expr))
            .chain([from, to])
            .collect(),
        FnStmt::Command { args, .. } | FnStmt::Act { args, .. } => args.iter_mut().collect(),
        FnStmt::Store { id, .. } => id.iter_mut().collect(),
        FnStmt::Defer(call) => exprs_mut(call),
        FnStmt::Stop | FnStmt::Drop { .. } | FnStmt::Repeat { .. } | FnStmt::Try { .. } => {
            Vec::new()
        }
    }
}

/// What the readings said, written into a body.
struct Rewrite<'r> {
    drops: &'r HashMap<*const FnStmt, BTreeSet<usize>>,
    /// The `let`s that take an aggregate over instead of making one.
    taken: &'r HashSet<*const FnStmt>,
    names: &'r HashMap<usize, String>,
}

impl Rewrite<'_> {
    fn block(&self, block: &mut Vec<FnStmt>) {
        let of: Vec<(Vec<usize>, bool)> = (block.iter())
            .map(|s| {
                let s = std::ptr::from_ref(s);
                let drops = self.drops.get(&s).into_iter().flatten().copied();
                (drops.collect(), self.taken.contains(&s))
            })
            .collect();
        for (mut statement, (drops, taken)) in std::mem::take(block).into_iter().zip(of) {
            exprs_mut(&mut statement)
                .into_iter()
                .for_each(|e| self.unmarked(e));
            match &mut statement {
                FnStmt::If {
                    then, otherwise, ..
                } => {
                    self.block(then);
                    self.block(otherwise);
                }
                FnStmt::For { body, .. } | FnStmt::Repeat { body } | FnStmt::Try { body, .. } => {
                    self.block(body)
                }
                FnStmt::Match { arms, .. } => arms.iter_mut().for_each(|arm| self.block(arm)),
                _ => {}
            }
            let drops = drops
                .into_iter()
                .map(|slot| FnStmt::Drop { slot })
                .collect();
            let tag = match &statement {
                FnStmt::Try { tag, .. } => Some(*tag),
                _ => None,
            };
            block.push(match statement {
                FnStmt::Make { slot, value, .. } if taken => FnStmt::Let { slot, value },
                statement => statement,
            });
            match tag {
                // Nothing was done by a call that failed.
                Some(tag) if !Vec::is_empty(&drops) => block.push(FnStmt::If {
                    cond: Expr::Equal {
                        ty: Ty::Int,
                        left: Box::new(Expr::Let(tag)),
                        right: Box::new(Expr::Int(0)),
                    },
                    then: drops,
                    otherwise: Vec::new(),
                }),
                _ => block.extend(drops),
            }
        }
    }

    /// `e` without the places of the names in it, which only this needs.
    fn unmarked(&self, e: &mut Expr) {
        if let Expr::At { site, of } = e
            && matches!(**of, Expr::Let(_))
            && self.names.contains_key(site)
        {
            *e = (**of).clone();
            return;
        }
        (e.children_mut().into_iter()).for_each(|e| self.unmarked(e));
    }
}

/// Follows the aggregates through every command: what is wrong, with the
/// commands as they are run.
pub fn settle(program: &mut Program) -> Vec<Diagnostic> {
    let (out, drops, taken) = {
        let program = &*program;
        let mut follow = Follow {
            program,
            making: Making::of(program),
            functions: vec![None; program.functions.len()],
            commands: HashMap::new(),
            out: Vec::new(),
            drops: HashMap::new(),
            taken: HashSet::new(),
        };
        follow.functions();
        let mut taken = HashSet::new();
        for command in &program.commands {
            let new = |k: usize| !follow.holds(&command.let_types[k]);
            each(&command.body, &mut |s| {
                if let FnStmt::Make { value, .. } = s
                    && !follow.making.outside(value, &|_| true, &new)
                {
                    taken.insert(std::ptr::from_ref(s));
                }
            });
        }
        follow.taken = taken;
        program.commands.iter().for_each(|c| follow.command(c));
        (follow.out, follow.drops, follow.taken)
    };
    for command in &mut program.commands {
        let rewrite = Rewrite {
            drops: &drops,
            taken: &taken,
            names: &std::mem::take(&mut command.read_names),
        };
        rewrite.block(&mut command.body);
    }
    out
}
