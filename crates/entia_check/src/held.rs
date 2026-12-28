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
//! used. Two names whose aggregates came from one store at two places may hold
//! the same one too, unless their identities are not the same: that is for the
//! proofs to show, and this says of which names, and where (`Near`). It also
//! says whether a store holds what is deleted (SPEC.md §7.16.3).

use crate::belongs::each;
use crate::core::Ty;
use crate::run::{Apart, Beside, Changed, Expr, FnStmt, Function, Near, Origin, Program};
use crate::standard::{STORES, StoreOp};
use crate::states::Making;
use entia_diagnostics::{Code, Diagnostic};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Where an aggregate came from. Two values that share one may hold the same
/// aggregate; two that share none do only where one store has both.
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

/// The stores, a bit for each.
type Mask = u8;

/// All of them.
const ALL: Mask = (1 << STORES.len()) - 1;

/// The bit of a store.
pub fn store_bit(name: &str) -> Mask {
    let at = STORES.iter().position(|s| *s == name);
    1 << at.expect("a store")
}

/// Which store an aggregate is of, on one of the ways it came here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Store {
    No,
    /// One of these.
    Of(Mask),
    /// That of the one the caller gives for this parameter, or, where that is of
    /// none, one of these; with 0, none.
    Param(usize, Mask),
}

impl Store {
    /// Those it may be of.
    fn may(self) -> Mask {
        match self {
            Store::No => 0,
            Store::Of(may) => may,
            Store::Param(..) => ALL,
        }
    }

    /// Whether it is of one.
    fn is_one(self) -> bool {
        match self {
            Store::No => false,
            Store::Of(_) => true,
            Store::Param(_, or) => or != 0,
        }
    }

    /// Once `store` was given it: the first store has it.
    fn given_to(self, store: Mask) -> Store {
        match self {
            Store::No => Store::Of(store),
            Store::Param(p, 0) => Store::Param(p, store),
            one => one,
        }
    }
}

/// On all of them.
type Stores = BTreeSet<Store>;

/// The aggregates that a value of some type may hold, by name.
type Kinds = BTreeSet<String>;

/// What was done with an aggregate by another name, in the order of how much
/// is left to do with this one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Done {
    /// A store's `save` took it: as `Stored`, where no store held it.
    Saved,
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
        matches!(self, Done::Saved | Done::Stored)
    }
}

/// The value that a [`Perhaps`] is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Whose {
    Slot(usize),
    /// The list of this loop.
    List(usize),
}

/// What was done with one of the aggregates in a value by another name, unless
/// the two are shown to be different where it was done.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Perhaps {
    done: Done,
    at: usize,
    /// The statement that did it.
    by: usize,
    of: Changed,
    whose: Whose,
    /// The store that has the value, 0 where it is not known.
    sure: Mask,
    /// It was in an earlier round of a loop.
    before: bool,
}

/// What is known of the aggregates in a value.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Held {
    from: BTreeSet<From>,
    /// It holds one of them more than once.
    twice: bool,
    /// It holds one of them more than once, unless they are shown to be
    /// different.
    mixed: bool,
    /// It has been in a list with others: which of them it is, is for the
    /// proofs to say.
    listed: bool,
    store: Stores,
    /// What was done with one of them by another name, and at which place.
    done: Option<(Done, usize)>,
    maybe: BTreeSet<Perhaps>,
}

/// Whether two values have one aggregate in common.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shared {
    No,
    /// Unless they are shown to be different.
    Perhaps,
    Yes,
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
        self.mixed |= other.mixed;
        self.listed |= other.listed;
        self.store.extend(other.store);
        self.maybe.extend(other.maybe);
        if let Some((done, at)) = other.done {
            self.mark(done, at);
        }
    }

    /// Whether it is of a store on every way it came here.
    fn stored(&self) -> bool {
        self.store.iter().all(|store| store.is_one())
    }

    /// The stores it may be of.
    fn may(&self) -> Mask {
        (self.store.iter()).fold(0, |all, store| all | store.may())
    }

    /// The one it is of on every way, or 0.
    fn sure(&self) -> Mask {
        match self.stored() && self.may().count_ones() == 1 {
            true => self.may(),
            false => 0,
        }
    }

    /// Whether it is of this one on every way.
    fn is_of(&self, store: Mask) -> bool {
        self.stored() && self.may() == store
    }

    /// Whether it is as the run has it: nothing was done with it by another
    /// name.
    fn is_current(&self) -> bool {
        self.done.is_none_or(|(done, _)| done.readable())
            && self.maybe.iter().all(|perhaps| perhaps.done.readable())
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

    /// Whether `a` and `b` are known to be two, whatever store has them.
    /// `given`: what is given for two parameters is, as the caller of a command
    /// shows.
    fn two(&self, a: From, b: From, given: bool, but: Option<usize>) -> bool {
        let list = |l: usize| &self.loops[self.depth(l)].1;
        match (a, b) {
            (From::Item(l, _), _) | (_, From::Item(l, _)) if Some(l) == but => true,
            (From::Item(l, x), From::Item(m, y)) if l == m => x != y && !list(l).mixed,
            (From::Item(l, _), From::Item(m, _)) if self.depth(l) < self.depth(m) => {
                (list(m).from.iter()).all(|f| self.two(a, *f, given, but))
            }
            (From::Item(l, _), _) => (list(l).from.iter()).all(|f| self.two(*f, b, given, but)),
            (_, From::Item(m, _)) => (list(m).from.iter()).all(|f| self.two(a, *f, given, but)),
            (From::Param(p), From::Param(q)) => given && p != q,
            _ => false,
        }
    }

    /// Whether `a` and `b` are items of one list that may have one twice.
    fn of_mixed(&self, a: &Held, b: &Held, but: Option<usize>) -> bool {
        (a.from.iter()).any(|a| {
            b.from.iter().any(|b| match (a, b) {
                (From::Item(l, x), From::Item(m, y)) => {
                    l == m && x != y && Some(*l) != but && self.loops[self.depth(*l)].1.mixed
                }
                _ => false,
            })
        })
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

    /// Whether one of these came from elsewhere than a parameter.
    fn placed(&self, of: &Held) -> bool {
        of.from.iter().any(|from| match from {
            From::Param(_) => false,
            From::Item(l, _) => self.placed(&self.loops[self.depth(*l)].1),
            From::Place(..) => true,
        })
    }

    /// Where `of`, which these stores may have, comes from.
    fn origin(&self, of: &Held, stores: Mask) -> Origin {
        let mut params = BTreeSet::new();
        self.params(of, &mut params);
        Origin {
            params: params.into_iter().collect(),
            stores: if self.placed(of) { stores } else { 0 },
        }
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

/// What a statement does with the aggregates it is about.
struct Taken {
    done: Done,
    at: usize,
    /// The statement.
    by: usize,
    of: Changed,
    kinds: Rc<Kinds>,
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

/// What a command changes of a thing it is given: as it is of which stores, and
/// the most that is done.
type Change = Option<(Mask, Done)>;

/// What a caller knows of a command or a function.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Does {
    /// What it does with the aggregates of each parameter.
    takes: Vec<Option<Done>>,
    /// Whether a store must hold those (`true`) or may not.
    needs: Vec<Option<bool>>,
    /// The stores that those of each parameter may have been given to.
    puts: Vec<Mask>,
    /// Those that may have replaced another by one of them.
    saves: Vec<Mask>,
    /// What it does with those it got itself, by the aggregate: which stores may
    /// have them, and the most that was done.
    loaded: BTreeMap<String, (Mask, Done)>,
    gives: Held,
}

impl Does {
    fn new(params: usize) -> Does {
        Does {
            takes: vec![None; params],
            needs: vec![None; params],
            puts: vec![0; params],
            saves: vec![0; params],
            ..Does::default()
        }
    }

    /// `done` with `by`, of these aggregates, which these stores may have.
    fn load(&mut self, known: &Known, by: &Held, kinds: &Kinds, stores: Mask, done: Done) {
        if stores != 0 && known.placed(by) {
            for kind in kinds {
                self.loads(kind, stores, done);
            }
        }
    }

    fn loads(&mut self, kind: &str, stores: Mask, done: Done) {
        let one = self.loaded.entry(kind.to_string()).or_insert((0, done));
        *one = (one.0 | stores, one.1.max(done));
    }
}

struct Follow<'p> {
    program: &'p Program,
    making: Making<'p>,
    /// By the place of a function among the program's.
    functions: Vec<Option<Does>>,
    commands: HashMap<&'p str, Does>,
    out: Vec<Diagnostic>,
    /// What the proofs read of the statements, by their places.
    near: HashMap<usize, Near>,
    /// What a [`Beside`] rests on that was done in an earlier round of a loop.
    before: HashSet<(usize, usize)>,
}

/// Who changed something, as a report says it.
enum By {
    Name(String),
    Command(String),
}

/// One body.
struct Body<'f, 'p> {
    all: &'f mut Follow<'p>,
    of: &'p Function,
    does: Does,
    /// Whether this reading reports: the last one of a loop's rounds.
    report: bool,
    /// What was known at the start of a round of each loop when it was last
    /// read, and whether its items were told apart. A loop around only adds to
    /// that, so reading goes on from it, and a loop in a loop in a loop is not
    /// read from the beginning every time.
    heads: HashMap<usize, (bool, Ways)>,
    /// Whether it is that of a command.
    command: bool,
    /// The aggregates each slot may hold.
    kinds: Vec<Rc<Kinds>>,
    /// The lists of the loops.
    lists: HashMap<usize, (&'p Expr, Rc<Kinds>)>,
    /// Who made the change at a place.
    by: HashMap<usize, By>,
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

/// `one` or `other`.
fn joined(one: &mut Origin, other: Origin) {
    for p in other.params {
        if !one.params.contains(&p) {
            one.params.push(p);
        }
    }
    one.stores |= other.stores;
}

/// Whether the aggregates of the place `p` are made in `e`.
fn made_in(e: &Expr, p: usize) -> bool {
    place(e) == p || e.children().into_iter().any(|e| made_in(e, p))
}

/// Whether a value of type `ty` holds one aggregate at most, as itself.
fn single(ty: &Ty) -> bool {
    match ty {
        Ty::Aggregate(_) | Ty::Deleted(_) => true,
        Ty::Option(of) | Ty::Refined { base: of, .. } => single(of),
        _ => false,
    }
}

fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::At { of, .. } => bare(of),
        e => e,
    }
}

impl<'p> Follow<'p> {
    /// Whether `is` says so of a type that may be read out of a value of type
    /// `ty`: of a function only out of what it gives, whatever it read where it
    /// was written (SPEC.md §7.50.2).
    fn reads(&self, ty: &Ty, is: &mut dyn FnMut(&Ty) -> bool) -> bool {
        fn reads<'t>(
            program: &'t Program,
            ty: &'t Ty,
            is: &mut dyn FnMut(&Ty) -> bool,
            seen: &mut HashSet<&'t str>,
        ) -> bool {
            match ty {
                Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Deleted(_) => is(ty),
                Ty::List(of) | Ty::Option(of) | Ty::Refined { base: of, .. } => {
                    reads(program, of, is, seen)
                }
                Ty::ValueRef(name) if seen.insert(name) => {
                    let value = program.values.iter().find(|v| v.name == *name);
                    value
                        .is_some_and(|v| (v.fields.iter()).any(|f| reads(program, &f.ty, is, seen)))
                }
                Ty::Choice(name) if seen.insert(name) => {
                    if name.starts_with("function(") {
                        let calls = program.functions.iter().find(|f| f.name == *name);
                        return calls.is_some_and(|f| reads(program, &f.result, is, seen));
                    }
                    let choice = program.choices.iter().find(|c| c.name == *name);
                    choice.is_some_and(|c| c.cases.iter().any(|c| reads(program, c, is, seen)))
                }
                _ => false,
            }
        }
        reads(self.program, ty, is, &mut HashSet::new())
    }

    /// Whether an aggregate may be read out of a value of type `ty`.
    fn holds(&self, ty: &Ty) -> bool {
        self.reads(ty, &mut |_| true)
    }

    /// The aggregates that a value of type `ty` may hold, those with an identity
    /// that are not deleted.
    fn kinds(&self, ty: &Ty) -> Kinds {
        let mut out = Kinds::new();
        self.reads(ty, &mut |ty| {
            if let Ty::Aggregate(name) = ty {
                out.insert(name.clone());
            }
            false
        });
        out
    }

    fn body(&mut self, of: &'p Function, report: bool) -> Does {
        let slots = 0..of.let_types.len();
        let ty = |k: usize| of.refined.lets.get(k).unwrap_or(&of.let_types[k]);
        let kinds = match report {
            true => slots.map(|k| Rc::new(self.kinds(ty(k)))).collect(),
            false => slots.map(|_| Rc::default()).collect(),
        };
        let mut body = Body {
            all: self,
            of,
            does: Does::new(of.params.len()),
            report,
            heads: HashMap::new(),
            command: report,
            kinds,
            lists: HashMap::new(),
            by: HashMap::new(),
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

    /// What each [`Beside`] rests on, once every body is read. Two that a report
    /// asks about are others in every program that is accepted, in each round of
    /// a loop. The rest is for the proofs to find, which know it of the round
    /// they read only.
    fn rested(&mut self) {
        let asked: HashSet<(usize, usize)> = (self.near.iter())
            .flat_map(|(id, near)| {
                let asked = (near.apart.iter().enumerate()).filter(|(_, a)| !a.said.is_empty());
                asked.map(|(k, _)| (*id, k))
            })
            .collect();
        for near in self.near.values_mut() {
            for all in [&mut near.current, &mut near.stored] {
                all.iter_mut()
                    .for_each(|beside| beside.apart.retain(|one| !asked.contains(one)));
                all.retain(|beside| beside.apart.iter().all(|one| !self.before.contains(one)));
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
            Done::Saved | Done::Stored => (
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
                match self.by.get(&before) {
                    Some(By::Name(by)) => format!(
                        "{name} is out of date: what it holds was changed as {by}, so use {by}"
                    ),
                    Some(By::Command(by)) => format!(
                        "{name} is out of date: `{by}` changed what it holds, so get it from its \
                         store again, or let `{by}` give it back"
                    ),
                    None => format!(
                        "{name} is out of date: what it holds was changed by another name before \
                         this, so use that one"
                    ),
                },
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

    /// What `held` holds is used at `at`, or, where it `reads` it only, read: it
    /// has to be the one to go on with.
    fn used(&mut self, held: &mut Held, at: usize, reads: bool) {
        let old = |done: Done| !(reads && done.readable());
        if let Some(done) = held.done.take_if(|(done, _)| old(*done)) {
            held.maybe.retain(|perhaps| !old(perhaps.done));
            self.not_the_one(at, done);
            return;
        }
        let (asked, rest) = (std::mem::take(&mut held.maybe).into_iter())
            .partition::<BTreeSet<_>, _>(|perhaps| old(perhaps.done));
        held.maybe = rest;
        for perhaps in asked {
            self.ask(&perhaps, at);
        }
    }

    /// What is used at `at` is another than what `perhaps` is about: that is to
    /// be shown.
    fn ask(&mut self, perhaps: &Perhaps, at: usize) {
        if !self.report {
            return;
        }
        let name = (self.of.read_names.get(&at)).map_or("what is given here", String::as_str);
        let by = match self.by.get(&perhaps.at) {
            Some(By::Name(by)) => by.clone(),
            Some(By::Command(by)) => format!("`{by}`"),
            None => "another name".to_string(),
        };
        let within = perhaps.of == Changed::Within;
        let one = match perhaps.whose {
            Whose::Slot(slot) => single(self.ty(slot)),
            Whose::List(_) => false,
        };
        let is = if one { "is" } else { "holds" };
        let (code, message, what) = match perhaps.done {
            Done::Deleted | Done::Given => (
                Code::UsedAfterDelete,
                format!(
                    "{name} may {} deleted before this, as {by}: test before that deletion that \
                     their identities are different",
                    if one {
                        "have been"
                    } else {
                        "hold one that was"
                    }
                ),
                "deleted here",
            ),
            Done::Saved | Done::Stored => (
                Code::OutOfDate,
                format!(
                    "a store may have been given {name} by another name: go on with that one, or \
                     with the one the store gives"
                ),
                "stored here",
            ),
            _ if within => (
                Code::OutOfDate,
                format!(
                    "{name} may hold the one changed as {by} twice, and is out of date then: make \
                     sure that no two in the list have the same identity"
                ),
                "changed here",
            ),
            _ => (
                Code::OutOfDate,
                match self.by.get(&perhaps.at) {
                    Some(By::Command(_)) => format!(
                        "{name} is out of date if it {is} one that {by} changed: get it from its \
                         store again, or test before the call that their identities are different"
                    ),
                    _ => format!(
                        "{name} is out of date if it {is} the one changed as {by}: use {by}, or \
                         test before the change that their identities are different"
                    ),
                },
                "changed here",
            ),
        };
        let mut said = Diagnostic::new(code, self.of.file(at), self.of.sites[at], message)
            .with_found(name.trim_matches('`').to_string());
        if perhaps.at != at {
            let (file, place) = (self.of.file(perhaps.at), self.of.sites[perhaps.at]);
            said = said.with_related(file, place, what);
        }
        let other = (self.whose(perhaps.whose), perhaps.sure);
        self.shown(perhaps.by, perhaps.of.clone(), other, Some(said));
    }

    fn whose(&self, whose: Whose) -> Expr {
        match whose {
            Whose::Slot(slot) => Expr::Let(slot),
            Whose::List(l) => self.lists[&l].0.clone(),
        }
    }

    /// `other` is to be shown to be another than `of` before the statement `by`,
    /// or else this is `said`; with `None`, the proofs are only told whether it
    /// is. Gives which of the statement's it is.
    fn shown(
        &mut self,
        by: usize,
        of: Changed,
        (other, sure): (Expr, Mask),
        said: Option<Diagnostic>,
    ) -> usize {
        let near = &mut self.all.near.entry(by).or_default().apart;
        let same = (near.iter()).position(|apart| apart.of == of && apart.other == other);
        let k = same.unwrap_or(near.len());
        if same.is_none() {
            near.push(Apart {
                of,
                other,
                sure,
                said: Vec::new(),
                told: false,
            });
        }
        let apart = &mut near[k];
        apart.sure &= sure;
        apart.told |= said.is_none();
        let new = |said: &Diagnostic| {
            (apart.said.iter()).all(|o| (&o.file, o.span) != (&said.file, said.span))
        };
        let said = said.filter(new);
        apart.said.extend(said);
        k
    }

    /// Whether `a` and `b`, which both may hold these aggregates, have one in
    /// common; not counting what comes through an item of the loop `but`.
    fn shared(
        &self,
        known: &Known,
        (a, b): (&Held, &Held),
        both: bool,
        but: Option<usize>,
    ) -> Shared {
        if known.overlap(a, b, but) {
            return match both && (a.listed || b.listed) {
                true => Shared::Perhaps,
                false => Shared::Yes,
            };
        }
        if !both {
            return Shared::No;
        }
        let two = |a: &From, b: &From| known.two(*a, *b, self.command, but);
        let perhaps = known.of_mixed(a, b, but)
            || a.may() & b.may() != 0 && (a.from.iter()).any(|a| b.from.iter().any(|b| !two(a, b)));
        match perhaps {
            true => Shared::Perhaps,
            false => Shared::No,
        }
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
                if let Some(at) = at {
                    self.used(&mut held, at, true);
                    known.slots[*k].maybe = held.maybe.clone();
                }
                held
            }
            Expr::List { element, .. } | Expr::ListAppend { element, .. } => {
                let mut all = Held::default();
                let kinds = !self.all.kinds(element).is_empty();
                for part in self.values(known, params, e.children(), at) {
                    match self.shared(known, (&all, &part), kinds, None) {
                        Shared::Yes => all.twice = true,
                        Shared::Perhaps => all.mixed = true,
                        Shared::No => {}
                    }
                    all.or(part);
                }
                all.listed = !all.from.is_empty();
                all
            }
            Expr::ListMap { of, item, .. }
            | Expr::ListAll { of, item, .. }
            | Expr::ListUpdate { of, item, .. } => {
                let mut list = self.value(known, params, of, at);
                if let Expr::ListUpdate { position, .. } = e {
                    self.value(known, params, position, at);
                }
                let twice = std::mem::take(&mut list.twice);
                let mixed = std::mem::take(&mut list.mixed);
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
                made.mixed |= mixed;
                made.listed = !made.from.is_empty();
                if let Expr::ListUpdate { .. } = e {
                    made.or(list);
                }
                made
            }
            Expr::Once { of, item, .. } => {
                let of = self.value(known, params, of, at);
                let mut inner = vec![of.clone()];
                inner.extend_from_slice(params);
                known.hand.push(of);
                let made = self.value(known, &inner, item, at);
                known.hand.pop();
                made
            }
            Expr::Call { function, args, .. } => {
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
        out.mixed = gives.mixed;
        out.listed = gives.listed;
        out.store = (gives.store.iter())
            .flat_map(|store| match store {
                Store::Param(p, or) => {
                    let of = args.get(*p).map(|a| a.store.clone()).unwrap_or_default();
                    let given = |store: Store| match or {
                        0 => store,
                        or => store.given_to(*or),
                    };
                    of.into_iter().map(given).collect()
                }
                store => Stores::from([*store]),
            })
            .collect();
        let mut before = Held::default();
        for from in &gives.from {
            if let From::Param(p) = from
                && let Some(arg) = args.get(*p)
            {
                let arg = arg.clone();
                out.twice |= arg.twice;
                match self.shared(known, (&before, &arg), true, None) {
                    Shared::Yes => out.twice = true,
                    Shared::Perhaps => out.mixed = true,
                    Shared::No => {}
                }
                out.mixed |= arg.mixed;
                out.listed |= arg.listed;
                before.or(arg.clone());
                out.from.extend(&arg.from);
                if let Some((done, at)) = arg.done {
                    out.mark(done, at);
                }
                out.maybe.extend(arg.maybe);
            }
        }
        out
    }

    /// `done` with what `by` holds, by the name of the slot `but`: no other name
    /// holds the one to go on with.
    fn take(&mut self, known: &mut Known, by: &Held, taken: &Taken, but: Option<usize>) {
        let done = taken.done;
        // What a store holds stays that store's as it was: the others go on too.
        if matches!(done, Done::Saved | Done::Stored) && by.stored() {
            return;
        }
        self.others(known, by, taken, but, None);
        if done != Done::Given {
            let mut params = BTreeSet::new();
            known.params(by, &mut params);
            for p in params {
                self.does.takes[p] = self.does.takes[p].max(Some(done));
            }
        }
    }

    /// Marks the other names that hold one of `by`, or may: with `stores`, those
    /// only that may hold one of these stores that is not the same.
    fn others(
        &mut self,
        known: &mut Known,
        by: &Held,
        taken: &Taken,
        but: Option<usize>,
        stores: Option<Mask>,
    ) {
        let Taken { done, at, .. } = *taken;
        let perhaps = |of: Changed, whose: Whose, held: &Held| Perhaps {
            sure: held.sure(),
            done,
            at,
            by: taken.by,
            of,
            whose,
            before: false,
        };
        // Whether it is one, where only those of some stores are asked about.
        let shared = |this: &Self, known: &Known, other: &Held, both: bool, but| {
            if stores.is_some_and(|stores| other.may() & stores == 0) {
                return Shared::No;
            }
            match this.shared(known, (other, by), both, but) {
                Shared::Yes if stores.is_some() => Shared::No,
                shared => shared,
            }
        };
        for k in 0..known.slots.len() {
            let gone = matches!(self.ty(k), Ty::Deleted(_));
            if Some(k) == but || gone != (done == Done::Given) {
                continue;
            }
            let both = !self.kinds[k].is_disjoint(&taken.kinds);
            match shared(self, known, &known.slots[k], both, None) {
                Shared::Yes => known.slots[k].mark(done, at),
                Shared::Perhaps => {
                    let perhaps = perhaps(taken.of.clone(), Whose::Slot(k), &known.slots[k]);
                    known.slots[k].maybe.insert(perhaps);
                }
                Shared::No => {}
            }
        }
        if done == Done::Given {
            return;
        }
        for depth in 0..known.loops.len() {
            let l = known.loops[depth].0;
            let list = &known.loops[depth].1;
            let both = !self.lists[&l].1.is_disjoint(&taken.kinds);
            match shared(self, known, list, both, Some(l)) {
                Shared::Yes => {
                    known.loops[depth].1.mark(done, at);
                    continue;
                }
                Shared::Perhaps => {
                    let perhaps = perhaps(taken.of.clone(), Whose::List(l), list);
                    known.loops[depth].1.maybe.insert(perhaps);
                }
                Shared::No => {}
            }
            let own = |from: &From| matches!(from, From::Item(m, _) if *m == l);
            if known.loops[depth].1.mixed && by.from.iter().any(own) {
                let perhaps = perhaps(Changed::Within, Whose::List(l), &known.loops[depth].1);
                known.loops[depth].1.maybe.insert(perhaps);
            }
        }
    }

    /// The slot named at `at`, to change it or give it away.
    fn named(&mut self, known: &mut Known, slot: usize, at: usize) -> Held {
        let mut held = known.slots[slot].clone();
        self.used(&mut held, at, false);
        known.slots[slot].maybe.clear();
        held
    }

    /// What `statement` makes the proofs read, at the last reading of it.
    fn near(&mut self, statement: usize, with: impl FnOnce(&mut Near)) {
        if self.report {
            let near = self.all.near.entry(statement).or_default();
            with(near);
        }
    }

    /// The slots with aggregates of `kind` of the store `of` on every way, with
    /// nothing done with them that is `gone`: where it only may have been, they
    /// are so where it is found that it was done with others (`rested`).
    fn beside(
        &mut self,
        ways: &Ways,
        (kind, of): (&str, Mask),
        gone: fn(Done) -> bool,
    ) -> Vec<Beside> {
        if !self.report {
            return Vec::new();
        }
        let is = |held: &Held| {
            !held.from.is_empty() && held.is_of(of) && held.done.is_none_or(|(done, _)| !gone(done))
        };
        let mut out = Vec::new();
        for slot in 0..self.kinds.len() {
            if !self.kinds[slot].contains(kind) || !ways.values().all(|k| is(&k.slots[slot])) {
                continue;
            }
            let others: BTreeSet<&Perhaps> = (ways.values())
                .flat_map(|known| &known.slots[slot].maybe)
                .filter(|perhaps| gone(perhaps.done))
                .collect();
            let mut apart = Vec::new();
            for one in others {
                let other = (self.whose(one.whose), one.sure);
                let k = self.shown(one.by, one.of.clone(), other, None);
                if one.before {
                    self.all.before.insert((one.by, k));
                }
                apart.push((one.by, k));
            }
            out.push(Beside { slot, apart });
        }
        out
    }

    /// The other slots with aggregates that the store of what is in `slot` has
    /// just as they are there, where it has that so too.
    fn beside_one(&mut self, ways: &Ways, slot: usize) -> Vec<Beside> {
        let mut sure = (ways.values()).map(|known| match known.slots[slot].is_current() {
            true => known.slots[slot].sure(),
            false => 0,
        });
        let one = sure.next().unwrap_or(0);
        if one == 0 || sure.any(|other| other != one) {
            return Vec::new();
        }
        let mut out: Vec<Beside> = Vec::new();
        for kind in self.kinds[slot].clone().iter() {
            for other in self.beside(ways, (kind, one), |done| !done.readable()) {
                if other.slot != slot && out.iter().all(|before| before.slot != other.slot) {
                    out.push(other);
                }
            }
        }
        out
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
        let held = |store: &Store| store.is_one();
        if stores.contains(&Store::No) && stores.iter().any(held) {
            self.on_some_paths(at);
            return true;
        }
        for store in stores {
            match store {
                Store::Param(p, 0) => self.need(*p, stored, at),
                have if held(have) != stored => return false,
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
            let stored = |store: &Store| store.is_one();
            if held.store.iter().any(stored) || !self.fits(&held.store, false, *at) {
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
        let params: Vec<Held> = (self.of.params.iter().enumerate())
            .map(|(p, param)| match self.all.holds(&param.ty) {
                true => Held::new(From::Param(p), Store::Param(p, 0)),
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
                read(self, &mut ways, of);
                let mut end = Ways::new();
                for arm in arms {
                    let arm = self.block(arm, ways.clone());
                    join(&mut end, arm);
                }
                ways = end;
            }
            FnStmt::Try { body, tag, .. } => {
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
                read(self, &mut ways, from);
                read(self, &mut ways, to);
                ways = self.rounds(place(statement), ways, body, Some(*slot), &params);
            }
            FnStmt::Repeat { body } => {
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
                near: _,
                written: _,
            } => {
                let store = stores(&ways, *slot);
                let deletes = self.deletion(aggregate, action);
                let kept = kept == Some(*slot);
                let name = (self.of.read_names.get(at)).filter(|name| name.starts_with('`'));
                (self.by).extend(name.map(|name| (*site, By::Name(name.clone()))));
                (self.by).extend(name.map(|name| (*at, By::Name(name.clone()))));
                let here = Changed::Here {
                    params: Vec::new(),
                    stores: 0,
                };
                let taken = Taken {
                    done: if deletes {
                        Done::Deleted
                    } else {
                        Done::Changed
                    },
                    at: if deletes { *at } else { *site },
                    by: place(statement),
                    of: here,
                    kinds: self.kinds[*slot].clone(),
                };
                let mut origin = Origin::default();
                for known in ways.values_mut() {
                    for arg in args {
                        self.value(known, &params, arg, None);
                    }
                    let held = self.named(known, *slot, *at);
                    (self.does).load(known, &held, &taken.kinds, held.may(), taken.done);
                    joined(&mut origin, known.origin(&held, held.may()));
                    if !deletes {
                        self.take(known, &held, &taken, Some(*slot));
                        known.slots[*slot].done = None;
                        known.slots[*slot].maybe.clear();
                        continue;
                    }
                    if kept {
                        // One of a round before may still be owed.
                        known.owed.entry(*site).or_default().or(held.clone());
                    }
                    self.take(known, &held, &taken, None);
                }
                self.near(place(statement), |near| near.from = vec![origin]);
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
                aggregate,
                ..
            } => {
                let held_by = stores(&ways, *slot);
                let bit = store_bit(store);
                let this = place(statement);
                let name = (self.of.read_names.get(at)).filter(|name| name.starts_with('`'));
                (self.by).extend(name.map(|name| (*at, By::Name(name.clone()))));
                let taken = |done: Done| Taken {
                    done,
                    at: *at,
                    by: this,
                    of: Changed::Here {
                        params: Vec::new(),
                        stores: 0,
                    },
                    kinds: Rc::new(Kinds::from([aggregate.clone()])),
                };
                let has = |held: &Held| held.is_of(bit);
                let kind = (aggregate.as_str(), bit);
                let current = self.beside(&ways, kind, |done| !done.readable());
                let stored = self.beside(&ways, kind, |done| done == Done::Deleted);
                let mut origin = Origin::default();
                for known in ways.values_mut() {
                    match op {
                        // A second `insert` of one fails when it is run.
                        StoreOp::Insert | StoreOp::Save => {
                            let mut held = known.slots[*slot].clone();
                            self.used(&mut held, *at, true);
                            known.slots[*slot].maybe.clear();
                            let save = *op == StoreOp::Save;
                            let done = if save { Done::Saved } else { Done::Stored };
                            self.take(known, &held, &taken(done), Some(*slot));
                            // It takes the place of another.
                            let mut params = BTreeSet::new();
                            known.params(&held, &mut params);
                            if save && !has(&held) {
                                let taken = taken(Done::Changed);
                                let by = Held {
                                    store: Stores::from([Store::Of(bit)]),
                                    ..held.clone()
                                };
                                self.others(known, &by, &taken, Some(*slot), Some(bit));
                                (self.does).load(known, &held, &taken.kinds, bit, Done::Changed);
                                joined(&mut origin, known.origin(&held, bit));
                                params.iter().for_each(|p| self.does.saves[*p] |= bit);
                            }
                            params.iter().for_each(|p| self.does.puts[*p] |= bit);
                            let to = &mut known.slots[*slot];
                            to.store = to.store.iter().map(|s| s.given_to(bit)).collect();
                            to.done = None;
                        }
                        StoreOp::Assign => {
                            let Some(Expr::Let(source)) = id else {
                                unreachable!("the slot of an `Unidentified<...>`");
                            };
                            let held = self.named(known, *source, *at);
                            self.take(known, &held, &taken(Done::Inserted), None);
                            known.slots[*slot] = known.another(this, Store::Of(bit));
                        }
                        StoreOp::Get | StoreOp::All | StoreOp::Exists => {
                            if let Some(id) = id {
                                self.value(known, &params, id, None);
                            }
                            known.slots[*slot] = match op {
                                StoreOp::Exists => Held::default(),
                                _ => known.another(this, Store::Of(bit)),
                            };
                            known.slots[*slot].listed = *op == StoreOp::All;
                        }
                        StoreOp::Delete => {
                            let held = self.named(known, *slot, *at);
                            known.settled(*slot);
                            self.take(known, &held, &taken(Done::Given), None);
                            // One got since the deletion.
                            self.others(known, &held, &taken(Done::Deleted), None, Some(bit));
                            let kinds = taken(Done::Deleted).kinds;
                            (self.does).load(known, &held, &kinds, bit, Done::Deleted);
                            joined(&mut origin, known.origin(&held, bit));
                        }
                    }
                }
                self.near(this, |near| {
                    near.from = vec![origin];
                    near.current = current;
                    near.stored = stored;
                });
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
                    let taken = Taken {
                        done: Done::Identified,
                        at: *at,
                        by: place(statement),
                        of: Changed::Within,
                        kinds: Rc::default(),
                    };
                    self.take(known, &held, &taken, None);
                    known.slots[*slot] = known.another(place(statement), Store::No);
                }
            }
            FnStmt::Command { command, slot, .. } => {
                let does = self.all.commands.get(command.as_str()).cloned();
                let does = does.unwrap_or_default();
                let mut from = Vec::new();
                for known in ways.values_mut() {
                    self.call(known, &params, statement, &does, &mut from);
                }
                let current = slot.map_or_else(Vec::new, |slot| self.beside_one(&ways, slot));
                self.near(place(statement), |near| {
                    near.from = from;
                    near.current = current;
                });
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
            }
            FnStmt::Check { cond: e, .. } | FnStmt::Write(e) => read(self, &mut ways, e),
            FnStmt::Ask { question, .. } => read(self, &mut ways, question),
        }
        ways
    }

    /// A call of a command that does `does`. `origins`: where what it is given
    /// comes from.
    fn call(
        &mut self,
        known: &mut Known,
        params: &[Held],
        statement: &'p FnStmt,
        does: &Does,
        origins: &mut Vec<Origin>,
    ) {
        let FnStmt::Command {
            slot,
            args,
            at: site,
            command,
            ..
        } = statement
        else {
            unreachable!("a call of a command");
        };
        let at = |k: usize| match &args[k] {
            Expr::At { site, .. } => *site,
            _ => unreachable!("an argument with an aggregate has a place"),
        };
        self.by.insert(*site, By::Command(command.clone()));
        let this = place(statement);
        let callee = (self.all.program.commands.iter()).find(|c| c.name == *command);
        let callee = callee.expect("the checker found the command");
        let kinds: Vec<Rc<Kinds>> = (callee.refined.params.iter())
            .map(|ty| Rc::new(self.all.kinds(ty)))
            .collect();
        let mut given = self.values(known, params, args, None);
        for (held, ty) in given.iter_mut().zip(&callee.refined.params) {
            if !self.all.holds(ty) {
                *held = Held::default();
            }
        }
        // What the command changes of each: as it is of these stores, or takes
        // the place of what they have.
        let changes: Vec<Change> = (given.iter().enumerate())
            .map(|(k, held)| {
                let done = does.takes.get(k).copied().flatten()?;
                let saves = match held.stored() && held.may().count_ones() == 1 {
                    true => does.saves[k] & !held.may(),
                    false => does.saves[k],
                };
                match done {
                    Done::Changed | Done::Deleted if held.stored() => {
                        Some((held.may() | saves, done))
                    }
                    Done::Changed | Done::Deleted => {
                        Some((held.may() | does.puts[k] | saves, done))
                    }
                    _ => (saves != 0).then_some((saves, Done::Changed)),
                }
            })
            .collect();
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
            // As the command would ask in this one's body: a store is given one
            // it was given before, by any name.
            let saved = done == Done::Saved;
            self.used(&mut given[k], at(k), saved);
            let shared = |this: &Self, j: usize| {
                let both = !kinds[j].is_disjoint(&kinds[k]);
                let mut one = given[k].clone();
                if let Some((stores, _)) = changes[k] {
                    one.store.insert(Store::Of(stores));
                }
                this.shared(known, (&given[j], &one), both, None)
            };
            let (mut twice, mut perhaps) = (given[k].twice.then_some(k), Vec::new());
            if given[k].mixed {
                perhaps.push(k);
            }
            for j in (0..given.len()).filter(|j| *j != k) {
                match shared(self, j) {
                    Shared::Yes => twice = twice.or(Some(j)),
                    Shared::Perhaps => perhaps.push(j),
                    Shared::No => {}
                }
            }
            if let Some(other) = twice.filter(|_| !saved) {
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
            } else if self.report && (!saved || changes[k].is_some()) {
                for j in perhaps {
                    let last = at(j.max(k));
                    let said = Diagnostic::new(
                        Code::OutOfDate,
                        self.of.file(last),
                        self.of.sites[last],
                        "the command changes or stores what it is given here, and may be given it \
                         more than once: test before the call that the identities are different",
                    )
                    .with_found("given twice".to_string());
                    let of = match j == k {
                        true => Changed::Within,
                        false => Changed::Given(k),
                    };
                    self.shown(this, of, (args[j].clone(), 0), Some(said));
                }
            }
            let held = given[k].clone();
            let taken = Taken {
                done,
                at: at(k),
                by: this,
                of: Changed::Here {
                    params: vec![k],
                    stores: 0,
                },
                kinds: kinds[k].clone(),
            };
            self.by.insert(at(k), By::Command(command.clone()));
            // The name it was given by holds just that one.
            let named = match bare(&args[k]) {
                Expr::Let(slot) => Some(*slot),
                _ => None,
            };
            self.take(known, &held, &taken, named);
            if let Some(slot) = named
                && !(done.readable() && held.stored())
            {
                known.slots[slot].mark(done, at(k));
            }
            let mut of = BTreeSet::new();
            known.params(&held, &mut of);
            for p in of {
                self.does.puts[p] |= does.puts[k];
                self.does.saves[p] |= does.saves[k];
            }
            if let Some((stores, done)) = changes[k] {
                self.does.load(known, &held, &kinds[k], stores, done);
            }
        }
        for (kind, (stores, done)) in &does.loaded {
            self.does.loads(kind, *stores, *done);
        }
        self.reached(known, (this, *site), does, (&given, &kinds, &changes));
        // One given by two names, and saved by one of them.
        for k in 0..given.len() {
            let other = |j: &usize| {
                *j != k
                    && does.takes.get(*j) == Some(&Some(Done::Saved))
                    && !given[*j].stored()
                    && known.overlap(&given[*j], &given[k], None)
            };
            if let Some(j) = (0..given.len()).find(other) {
                given[k].mark(Done::Saved, at(j));
            }
        }
        origins.resize_with(given.len(), Origin::default);
        for (origin, held) in origins.iter_mut().zip(&given) {
            joined(origin, known.origin(held, held.may()));
        }
        if let Some(slot) = slot {
            let held = match self.all.holds(self.ty(*slot)) {
                true => {
                    let mut held = self.given(known, this, &does.gives, given);
                    // A store was given it by another name, before the call or in
                    // it. Where the command gave it by this one on every way, this
                    // is the one to go on with.
                    if held.stored() {
                        held.done.take_if(|(done, _)| done.readable());
                        held.maybe.retain(|perhaps| !perhaps.done.readable());
                    } else if let Some((done, _)) = does.gives.done {
                        held.mark(done, *site);
                    }
                    held
                }
                false => Held::default(),
            };
            known.slots[*slot] = held;
        }
    }

    /// The names that may hold, from another place, what the called command
    /// changes: of what it is given, and of what it gets itself.
    fn reached(
        &mut self,
        known: &mut Known,
        (this, at): (usize, usize),
        does: &Does,
        (given, kinds, changes): (&[Held], &[Rc<Kinds>], &[Change]),
    ) {
        let reached = |body: &Self, known: &Known, of: &Held, all: &Kinds, but| {
            if of.from.is_empty() || all.is_empty() {
                return None;
            }
            let (mut params, mut stores, mut most) = (Vec::new(), 0, None);
            for (k, change) in changes.iter().enumerate() {
                let Some((mask, done)) = change else {
                    continue;
                };
                let one = Held {
                    store: Stores::from([Store::Of(*mask)]),
                    ..given[k].clone()
                };
                let both = !all.is_disjoint(&kinds[k]);
                // By the name it was given the call has said so already.
                if !known.overlap(of, &one, but)
                    && body.shared(known, (of, &one), both, but) == Shared::Perhaps
                {
                    params.push(k);
                    most = most.max(Some(*done));
                }
            }
            for kind in all {
                if let Some((mask, done)) = does.loaded.get(kind)
                    && mask & of.may() != 0
                {
                    stores |= of.may();
                    most = most.max(Some(*done));
                }
            }
            most.map(|done| (done, Changed::Here { params, stores }))
        };
        let perhaps = |(done, of): (Done, Changed), whose, sure| Perhaps {
            sure,
            done,
            at,
            by: this,
            of,
            whose,
            before: false,
        };
        for k in 0..known.slots.len() {
            if let Some(one) = reached(self, known, &known.slots[k], &self.kinds[k], None) {
                let held = &mut known.slots[k];
                let perhaps = perhaps(one, Whose::Slot(k), held.sure());
                held.maybe.insert(perhaps);
            }
        }
        for depth in 0..known.loops.len() {
            let (l, list) = &known.loops[depth];
            let l = *l;
            if let Some(one) = reached(self, known, list, &self.lists[&l].1, Some(l)) {
                let list = &mut known.loops[depth].1;
                let perhaps = perhaps(one, Whose::List(l), list.sure());
                list.maybe.insert(perhaps);
            }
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
                    let at = match (&**of, value) {
                        (Expr::At { site, .. }, _) | (_, Expr::At { site, .. }) => Some(*site),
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
        if let Some((slot, of, _)) = item {
            self.lists.insert(this, (of, self.kinds[slot].clone()));
            for (known, list) in start.values_mut().zip(lists) {
                known.loops.push((this, list));
            }
        }
        let mut inside = HashSet::new();
        each(body, &mut |s| {
            inside.insert(place(s));
        });
        let report = std::mem::replace(&mut self.report, false);
        let mut head = start;
        if let Some((told_apart, before)) = self.heads.remove(&this)
            && told_apart == item.is_some()
        {
            join(&mut head, before);
        }
        loop {
            let mut end = self.round(this, head.clone(), body, item);
            for held in end.values_mut().flat_map(Known::all) {
                held.maybe = (std::mem::take(&mut held.maybe).into_iter())
                    .map(|perhaps| Perhaps {
                        before: perhaps.before || inside.contains(&perhaps.by),
                        ..perhaps
                    })
                    .collect();
            }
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
            let mut list = list.clone();
            match at {
                Some(at) => self.used(&mut list, at, true),
                None => list.done = list.done.filter(|(done, _)| done.readable()),
            }
            let depth = known.depth(this);
            known.loops[depth].1.maybe = list.maybe.clone();
            known.slots[slot] = Held {
                from: BTreeSet::from([From::Item(this, false)]),
                twice: false,
                mixed: false,
                ..list
            };
        }
        self.block(&body[1..], ways)
    }
}

/// What the readings said, written into a body.
struct Rewrite<'r> {
    /// The `let`s that take an aggregate over instead of making one.
    taken: &'r HashSet<*const FnStmt>,
    names: &'r HashMap<usize, String>,
    near: &'r HashMap<usize, Near>,
}

impl Rewrite<'_> {
    fn block(&self, block: &mut [FnStmt]) {
        for statement in block {
            let taken = self.taken.contains(&std::ptr::from_ref(statement));
            let id = place(statement);
            let known = self.near.get(&id).cloned();
            if let (
                Some(mut known),
                FnStmt::Act { near, .. }
                | FnStmt::Store { near, .. }
                | FnStmt::Command { near, .. },
            ) = (known, &mut *statement)
            {
                known
                    .apart
                    .iter_mut()
                    .for_each(|a| self.unmarked(&mut a.other));
                *near = Near { id, ..known };
            }
            statement
                .exprs_mut()
                .into_iter()
                .for_each(|e| self.unmarked(e));
            for inner in statement.blocks_mut() {
                self.block(inner);
            }
            if taken && let FnStmt::Make { slot, value, .. } = statement {
                let value = std::mem::replace(value, Expr::Int(0));
                *statement = FnStmt::Let { slot: *slot, value };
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
    let (out, taken, near) = {
        let program = &*program;
        let mut follow = Follow {
            program,
            making: Making::of(program),
            functions: vec![None; program.functions.len()],
            commands: HashMap::new(),
            out: Vec::new(),
            near: HashMap::new(),
            before: HashSet::new(),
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
        program.commands.iter().for_each(|c| follow.command(c));
        follow.rested();
        (follow.out, taken, follow.near)
    };
    for command in &mut program.commands {
        let rewrite = Rewrite {
            taken: &taken,
            names: &std::mem::take(&mut command.read_names),
            near: &near,
        };
        rewrite.block(&mut command.body);
    }
    out
}
