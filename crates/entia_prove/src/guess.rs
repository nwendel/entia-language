//! What the rounds of a loop keep, found without anyone writing it
//! (SPEC.md §7.46.16): for a loop of any body, what may stay true from one
//! round to the next is guessed from what is asked of the body and from what
//! its rounds change; of the guesses only those are used that are proved to
//! hold before the first round and to be kept by every round, of which all
//! that are left are taken to hold before it.
//!
//! A guess is trusted for nothing: a wrong one costs time.

use super::inside::Lambdas;
use super::turned::{Turned, turned};
use super::*;
use decided::tried::{More, SameItems};
use entia_check::run::ArithOp;
use std::borrow::Cow;
use std::cell::RefCell;

/// How a call is read where every item of a list is said to keep something
/// ([`Unit::every_item`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Items {
    /// By its arguments alone; a proof that is not found soon is left for the others.
    First,
    /// For what it gives, as in a round of a loop.
    InRounds,
    /// By its arguments alone.
    ByCalls,
}

/// A program that is proved, with what the rounds of its loops keep.
pub(super) struct Proving<'a> {
    program: &'a Program,
    pub(super) kept: Rounds,
    /// Whether what is proved was not proved without guesses: most of the
    /// proofs that they give are short.
    pub(super) again: bool,
    pub(super) items: Items,
    /// Whether only what takes few steps is proved, and the rest is open.
    pub(super) briefly: bool,
    /// The lemmas that were not proved without guesses, by what they ask.
    pub(super) lemmas: Lemmas,
    /// The functions written where they are given, and which of them have to be proved
    /// there.
    pub(super) lambdas: std::sync::Arc<Lambdas>,
}

/// Lemmas that were not proved while nothing was guessed. With guesses they are only
/// tried in a few steps: a proof that the guesses give is short.
#[derive(Debug, Clone, Default)]
pub(super) struct Lemmas {
    unproved: std::sync::Arc<std::sync::Mutex<HashSet<String>>>,
    /// The scripts, hashed, that gave no proof: a body is read again for each stage of
    /// the guesses, and most of what its loops may have in common is asked as before.
    asked: std::sync::Arc<std::sync::Mutex<HashSet<u64>>>,
    /// Whether something is guessed now: no more are kept.
    guessing: bool,
}

impl Lemmas {
    /// Whether what `goal` asks was not proved without guesses.
    pub(super) fn failed(&self, goal: &str) -> bool {
        self.guessing && (self.unproved.lock()).is_ok_and(|unproved| unproved.contains(goal))
    }

    /// Whether `script` was asked before and not proved.
    pub(super) fn tried(&self, script: &str) -> bool {
        (self.asked.lock()).is_ok_and(|asked| asked.contains(&hashed(script)))
    }

    /// `script` was asked and is not proved.
    pub(super) fn not_again(&self, script: &str) {
        if let Ok(mut asked) = self.asked.lock() {
            asked.insert(hashed(script));
        }
    }

    pub(super) fn fails(&self, goal: &str) {
        if let (false, Ok(mut unproved)) = (self.guessing, self.unproved.lock()) {
            unproved.insert(goal.to_string());
        }
    }
}

fn hashed(script: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    script.hash(&mut hasher);
    hasher.finish()
}

/// The guesses for each loop of a body, by the slot of its name.
type OfLoops = Vec<(usize, Vec<Guess>)>;

/// The guesses for the loops of a body, and what its callers ask of what it gives.
type OfBody = (OfLoops, Vec<Expr>);

/// What the rounds of the loops keep that are proved to: by the function a
/// loop is in and the slot of its name.
pub(super) type Rounds = HashMap<(usize, usize), Vec<Guess>>;

impl<'a> Proving<'a> {
    pub(super) fn of(program: &'a Program) -> Self {
        Proving {
            program,
            kept: Rounds::new(),
            again: false,
            items: Items::First,
            briefly: false,
            lemmas: Lemmas::default(),
            lambdas: std::sync::Arc::new(Lambdas::of(program)),
        }
    }

    /// The same program with calls read as `items` says.
    pub(super) fn reading(&self, items: Items) -> Self {
        Proving {
            items,
            ..self.with(self.kept.clone())
        }
    }

    pub(super) fn with(&self, kept: Rounds) -> Proving<'a> {
        Proving {
            program: self.program,
            kept,
            again: self.again,
            items: self.items,
            briefly: self.briefly,
            lemmas: self.lemmas.clone(),
            lambdas: self.lambdas.clone(),
        }
    }

    /// The same program, where those of `lambdas` that are not proved are to be proved
    /// where they are given.
    pub(super) fn asking(&self, lambdas: &std::sync::Arc<Lambdas>) -> Proving<'a> {
        Proving {
            lambdas: lambdas.clone(),
            ..self.with(self.kept.clone())
        }
    }

    /// What the rounds keep of the loop of `function` whose name is in `slot`.
    pub(super) fn kept_in(&self, function: &Function, slot: usize) -> &[Guess] {
        let kept = self.kept.get(&(place_in_memory(function), slot));
        kept.map_or(&[], Vec::as_slice)
    }
}

impl Proving<'_> {
    /// Whether some rounds keep a list with only some of the items of another.
    fn keeps_some(&self) -> bool {
        let some = |guess: &Guess| guess.items.as_ref().is_some_and(|items| items.some);
        self.kept.values().flatten().any(some)
    }
}

impl std::ops::Deref for Proving<'_> {
    type Target = Program;

    fn deref(&self) -> &Program {
        self.program
    }
}

pub(super) fn place_in_memory(function: &Function) -> usize {
    std::ptr::from_ref(function) as usize
}

/// Something the rounds of a loop may keep.
#[derive(Debug, Clone, PartialEq)]
pub(super) struct Guess {
    pub(super) name: String,
    /// On the parameters and slots of the function; the parameters after its
    /// own are `firsts`, in order.
    pub(super) expr: Expr,
    pub(super) firsts: Vec<First>,
    /// Instead of `expr`: that a list has the items of the first of `firsts`, in
    /// some order.
    pub(super) items: Option<SameItems>,
    from: From,
    /// What is asked after the loop that it says of the rounds so far.
    about: Option<Expr>,
    /// Whether it is proved to be kept where only others that are say so are
    /// taken to hold.
    proved: bool,
}

/// Where a guess is from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum From {
    /// It is written: an invariant of what the loop changes.
    Written,
    /// It is asked after the loop, or of a number the rounds change.
    Asked,
    /// It is asked, of a list that what is walked is made of.
    Made,
    /// It is what one round needs of the one before it.
    Needed,
    /// It is asked of what a round returns, `Param(n)` after the `n` parameters.
    Returned,
}

/// The order in which guesses are tried: those that were kept help the later ones.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stage {
    /// That a list keeps the items of another, which needs little else.
    Items,
    /// That a list has some of the items of another, where it is not proved to have all.
    Some,
    /// What is asked.
    Asked,
    /// What is asked, of what is walked instead of a list that is made of, only where
    /// nothing else that says it is proved.
    Made,
    /// What a round needs of the one before it, only where what is asked is not
    /// proved without.
    Needed,
}

/// The first `count` items of `of`, or those that so many rounds read.
#[derive(Debug, Clone, PartialEq)]
pub(super) struct First {
    pub(super) of: Expr,
    element: Ty,
    pub(super) count: Expr,
    /// Where a round reads another than the next one: the place of the item that a
    /// round reads, whose number from 0 is the parameter after those of the function.
    pub(super) at: Option<Expr>,
}

impl First {
    fn reads(&self, such: &dyn Fn(usize) -> bool) -> bool {
        let at = self.at.as_ref().is_some_and(|at| reads_let(at, such));
        at || reads_let(&self.of, such) || reads_let(&self.count, such)
    }
}

/// An item that a round reads of a list.
#[derive(Debug, Clone)]
struct Walked {
    list: Expr,
    element: Ty,
    /// Where in it.
    position: Expr,
    /// How many of them this round and those before it have read.
    count: Expr,
    /// As in [`First`].
    at: Option<Expr>,
}

impl Walked {
    /// The items read so far of `of`, which has one for each item of the list.
    fn first(&self, of: &Expr, element: &Ty) -> First {
        First {
            of: of.clone(),
            element: element.clone(),
            count: self.count.clone(),
            at: self.at.clone(),
        }
    }
}

impl Guess {
    /// Whether it is asked after the loop.
    pub(super) fn is_asked(&self) -> bool {
        self.from == From::Asked && self.about.is_some()
    }

    /// Whether it and `other` say the same thing asked after the loop, each in its way.
    pub(super) fn asks_as(&self, other: &Guess) -> bool {
        self.about == other.about
    }

    /// Whether it says what `other` says.
    pub(super) fn says(&self, other: &Guess) -> bool {
        self.expr == other.expr && self.firsts == other.firsts && self.items == other.items
    }

    /// Whether it is about what a round returns, not what it leaves.
    pub(super) fn of_returned(&self) -> bool {
        self.from == From::Returned
    }

    /// Whether it reads the number of the round, `slot`, also by the items walked
    /// so far.
    pub(super) fn says_the_round(&self, slot: usize) -> bool {
        let such = |k: usize| k == slot;
        reads_let(&self.expr, &such) || (self.firsts.iter()).any(|first| first.reads(&such))
    }
}

/// How many guesses there are for one loop at most.
const MOST: usize = 60;

/// How many things that are asked are read back through a body at most.
const MOST_ASKED: usize = 40;

/// How many names, one of what the other is of, a list is read through at most.
const MOST_NAMES: usize = 5;

/// How many calls in one of them are read as what they say at most.
const MOST_UNFOLDED: usize = 50;

/// How large each of them is at most: what is asked before a long row of
/// statements says what each of them does.
const MOST_PARTS: usize = 500;

/// How long what a guess says may be, read in full: one that is longer makes every
/// question about the others long too, and is not proved (nearly all that are take
/// a tenth of this).
pub(super) const LONGEST: usize = 10_000;

/// How many items that rounds append beside those they walk are looked at, and how
/// many tests they set.
const MOST_BESIDE: usize = 3;

/// How many numbers of a loop are compared with each other at most.
const MOST_NUMBERS: usize = 6;

/// How many sizes of steps are tried for them at most.
const MOST_STEP_SIZES: usize = 3;

/// Where the result of a function stands in what is asked of it by one that
/// calls it, and then its parameters: far from every parameter there is.
const RESULT: usize = 1 << 40;

/// What the first part of `item`, the one at `position` of `count`, that reads something
/// at a place reads, each with nothing worked out in it, so that the solver finds it: at
/// the position itself, or at the place that it is read by. Items that come from two lists
/// are read in both.
fn read_there(item: &Sym, position: &str, count: &str) -> Vec<Turned> {
    fn plain(s: &sums::S, position: &str) -> bool {
        match s {
            sums::S::Atom(a) => a.starts_with('|') || a == position,
            sums::S::List(items) => items.iter().all(|i| plain(i, position)),
        }
    }
    fn reads(s: &sums::S, position: &str, last: &str, out: &mut Vec<Turned>) {
        let sums::S::List(items) = s else { return };
        let term = sums::print(s);
        if !term.starts_with("(|") {
            items.iter().for_each(|i| reads(i, position, last, out));
            return;
        }
        if !names_in(&term).contains(&position) {
            return;
        }
        let read = turned(position, "0", last, &term).unwrap_or_else(|| Turned {
            from: "0".to_string(),
            to: last.to_string(),
            term,
            by: position.to_string(),
        });
        if sums::parse(&read.term).is_some_and(|term| plain(&term, position))
            && !out.contains(&read)
        {
            out.push(read);
        }
    }
    let first = |parts: &[Sym]| {
        (parts.iter())
            .map(|part| read_there(part, position, count))
            .find(|read| !read.is_empty())
            .unwrap_or_default()
    };
    match item {
        Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => {
            let mut out = Vec::new();
            if let Some(term) = sums::parse(t) {
                reads(&term, position, &format!("(- {count} 1)"), &mut out);
            }
            out
        }
        Sym::Record(_, parts) => first(parts),
        Sym::Entity { fields, .. } => first(fields),
        _ => Vec::new(),
    }
}

impl<'p> Unit<'p> {
    /// That the list `same` says has the items of `first`, in some order: as many of
    /// them, and as much together whatever each of them counts for. That is asked, and
    /// known, of a function nothing is known of ([Lean: `same_items`]).
    fn same_items(&mut self, env: &Env<'p>, same: &SameItems, first: &First) -> Option<String> {
        let (of, walked, there) = self.walked(env, first)?;
        let mut said = self.counts_as_much(env, same, (&of, &walked), same.some)?;
        // What each counts for may be anything, so it may be that which is not below 0:
        // read where another list is said to have only some of the items.
        if !same.some && self.program.keeps_some() {
            said = and(
                &said,
                &self.counts_as_much(env, same, (&of, &walked), true)?,
            );
        }
        Some(match there.as_str() {
            "true" => said,
            _ => format!("(=> {there} {said})"),
        })
    }

    /// That the list `same` says has as many items as the first `walked` of `of`, and
    /// that they count for as much, or at most so many and so much; with `least`, where
    /// no item counts for less than 0.
    fn counts_as_much(
        &mut self,
        env: &Env<'p>,
        same: &SameItems,
        (of, walked): (&Sym, &String),
        least: bool,
    ) -> Option<String> {
        let list = self.eval(env, &same.list, None);
        let element = &same.element;
        let mut sides = [(list, None), (of.clone(), Some(walked.clone()))].map(|(list, count)| {
            let count = count.unwrap_or_else(|| Self::count(&list));
            let weight = self.weight_of(&list, &count, element, least);
            (count, weight)
        });
        for more in &same.more {
            let when = self.boolean(env, &more.when, None);
            let item = self.eval(env, &more.item, None);
            let weight = self.weight(&item, least)?;
            let (count, all) = &mut sides[usize::from(!more.less)];
            *count = format!("(+ {count} (ite {when} 1 0))");
            *all = Some(format!("(+ {} (ite {when} {weight} 0))", all.take()?));
        }
        let [(count, all), (of_count, of_all)] = sides;
        let is = if same.some { "<=" } else { "=" };
        Some(format!(
            "(and ({is} {count} {of_count}) ({is} {} {}))",
            all?, of_all?
        ))
    }

    /// The list that `first` is of, how many of its first items are meant, and where it
    /// has so many. What the rounds read at other places is a list of its own.
    fn walked(&mut self, env: &Env<'p>, first: &First) -> Option<(Sym, String, String)> {
        let list = self.eval(env, &first.of, None);
        let Sym::Int(count) = self.eval(env, &first.count, None) else {
            unreachable!("a count is an Int");
        };
        let count = sums::simplest(&count);
        let Some(at) = &first.at else {
            let all = Self::count(&list);
            let there = match count == sums::simplest(&all) {
                true => "true".to_string(),
                false => format!("(and (<= 0 {count}) (<= {count} {all}))"),
            };
            return Some((list, count, there));
        };
        let of = self.by_position(&list)?;
        let since = self.lists.len();
        let round = self.each_name();
        let mut inside = env.copy();
        inside.params.push(Sym::Int(round.clone()));
        let Sym::Int(place) = self.eval(&inside, at, None) else {
            unreachable!("a place is an Int");
        };
        let item = self.each_item(of, &first.element, &sums::simplest(&place))?;
        let there = format!("(<= 0 {count})");
        let walked = ListDef::Walked { round, item, since };
        let read = self.derived(Self::so_many(&there, &count), walked);
        Some((read, count, there))
    }

    /// `count`, where a list has so many, and none elsewhere: what a function says of a
    /// list is said of every one it is given, and none has fewer than none.
    fn so_many(there: &str, count: &str) -> String {
        format!("(ite {there} {count} 0)")
    }

    /// The item of `list` at `position`, a name that stands for every place of it; `None`
    /// where it is not known for every one.
    fn each_item(&mut self, list: usize, element: &Ty, position: &str) -> Option<Sym> {
        let mark = self.mark();
        let item = self.item_at(list, element, position);
        self.kept(&mark).then_some(item)
    }

    /// After a loop: a list that is kept to have the items of another is, where `known`
    /// holds, those items in an order that nothing more is known of ([Lean:
    /// `same_items`]).
    pub(super) fn known_items(&mut self, env: &mut Env<'p>, keeps: &[Guess], known: &str) {
        if !self.position.is_empty() || self.bound > 0 {
            return;
        }
        let mut done = HashSet::new();
        for kept in keeps {
            let Some(SameItems {
                list: Expr::Let(slot),
                element,
                more,
                some,
            }) = &kept.items
            else {
                continue;
            };
            if !more.is_empty() || !done.insert(*slot) {
                continue;
            }
            let first = &kept.firsts[0];
            let Some((of, count, there)) = self.walked(env, first) else {
                continue;
            };
            let known = match there.as_str() {
                "true" => known.to_string(),
                there => and(known, there),
            };
            let Some(of) = self.by_position(&of) else {
                continue;
            };
            let old = env.lets[*slot].take().expect("set before the loop");
            // Rounds that are read exactly say more: which items, in which order.
            let exact = (self.by_position(&old)).is_some_and(|old| self.exact(old));
            if exact {
                env.lets[*slot] = Some(old);
                if let (true, Some(function)) = (*some, env.function) {
                    self.needless.insert((place_in_memory(function), *slot));
                }
                continue;
            }
            let list = match some {
                true => {
                    // Only there is it a list with some of the items at all.
                    let here = (self.guards.iter()).fold(known.clone(), |all, g| and(&all, g));
                    self.some_items(of, element, &count, Self::count(&old), &here)
                }
                false => self.in_some_order(of, element, count),
            };
            env.lets[*slot] = Some(match list {
                Some(list) => self.choose(&known, list, old),
                None => old,
            });
        }
    }

    /// Whether the rounds of a loop that made `list` are read one by one.
    fn exact(&self, list: usize) -> bool {
        match &self.lists[list] {
            ListDef::Picked { .. } | ListDef::Walked { .. } => true,
            ListDef::Choose {
                then, otherwise, ..
            } => self.exact(*then) || self.exact(*otherwise),
            _ => false,
        }
    }

    /// The first `count` items of `of`, in some order.
    fn in_some_order(&mut self, of: usize, element: &Ty, count: String) -> Option<Sym> {
        let since = self.lists.len();
        self.fresh += 1;
        let (rank, place) = (
            quoted(&format!("rank {}", self.fresh)),
            quoted(&format!("place {}", self.fresh)),
        );
        self.funs.add(rank.clone(), 1, "Int");
        self.funs.add(place.clone(), 1, "Int");
        for (one, other) in [(&rank, &place), (&place, &rank)] {
            let j = self.each_name();
            let item = self.each_item(of, element, &j)?;
            let seen = read_there(&item, &j, &count);
            let mut say = |from: &str, to: &str, by: &str, read: &str| {
                self.state(format!(
                    "(forall (({j} Int)) (! (=> (and (<= {from} {j}) (<= {j} {to})) (and (<= 0 \
                     ({one} {by})) (<= ({one} {by}) (- {count} 1)) (= ({other} ({one} {by})) \
                     {by}))) :pattern ({read})))"
                ));
            };
            say("0", &format!("(- {count} 1)"), &j, &format!("({one} {j})"));
            // An item of the one list is looked for in the other.
            if std::ptr::eq(one, &place) {
                for read in &seen {
                    say(&read.from, &read.to, &read.by, &read.term);
                }
            }
        }
        let round = self.each_name();
        let item = self.each_item(of, element, &round)?;
        self.sums.made(sums::Made {
            rank: Some(rank.clone()),
            spot: None,
            outer: Vec::new(),
            from: "0".to_string(),
            to: format!("(- {count} 1)"),
            round: round.clone(),
            size: "1".to_string(),
            cond: Some("true".to_string()),
            added: count.clone(),
            name: rank.clone(),
            any_order: true,
        });
        self.loose = true;
        Some(self.derived(
            count.clone(),
            ListDef::Picked {
                of: None,
                count: "0".to_string(),
                round,
                item,
                rank,
                spot: None,
                added: count,
                since,
            },
        ))
    }

    /// `some` of the first `count` items of `of`, each once, in some order: those for
    /// which something is so that nobody knows. None of them where `here` does not hold:
    /// nothing is known there of how many there are.
    fn some_items(
        &mut self,
        of: usize,
        element: &Ty,
        count: &str,
        some: String,
        here: &str,
    ) -> Option<Sym> {
        let since = self.lists.len();
        self.fresh += 1;
        let name = |what: &str| quoted(&format!("{what} {}", self.fresh));
        let (rank, place, kept) = (name("rank"), name("place"), name("one of the items"));
        self.funs.add(rank.clone(), 1, "Int");
        self.funs.add(place.clone(), 1, "Int");
        self.sums.declared(&kept, "Bool");
        self.funs.add(kept.clone(), 1, "Bool");
        let all = some;
        let some = self.constant(&format!("appended {}", self.fresh), "Int", None);
        self.state(format!("(= {some} (ite {here} {all} 0))"));
        self.state(format!(
            "(and (<= 0 {some}) (=> {here} (<= {some} {count})))"
        ));
        let j = self.each_name();
        self.state(format!(
            "(forall (({j} Int)) (! (=> (and (<= 0 {j}) (<= {j} (- {some} 1))) (and (<= 0 ({rank} \
             {j})) (<= ({rank} {j}) (- {count} 1)) ({kept} ({rank} {j})) (= ({place} ({rank} {j})) \
             {j}))) :pattern (({rank} {j}))))"
        ));
        let j = self.each_name();
        self.state(format!(
            "(forall (({j} Int)) (! (=> (and (<= 0 {j}) (<= {j} (- {count} 1)) ({kept} {j})) (and (<= 0 \
             ({place} {j})) (<= ({place} {j}) (- {some} 1)) (= ({rank} ({place} {j})) {j}))) \
             :pattern (({kept} {j}))))"
        ));
        let round = self.each_name();
        let item = self.each_item(of, element, &round)?;
        self.sums.made(sums::Made {
            rank: Some(rank.clone()),
            spot: None,
            outer: Vec::new(),
            from: "0".to_string(),
            to: format!("(- {count} 1)"),
            round: round.clone(),
            size: "1".to_string(),
            cond: Some(format!("({kept} {round})")),
            added: some.clone(),
            name: rank.clone(),
            any_order: true,
        });
        self.loose = true;
        Some(self.derived(
            some.clone(),
            ListDef::Picked {
                of: None,
                count: "0".to_string(),
                round,
                item,
                rank,
                spot: None,
                added: some,
                since,
            },
        ))
    }

    /// What the first `count` items of `list` count for together.
    fn weight_of(&mut self, list: &Sym, count: &str, element: &Ty, some: bool) -> Option<String> {
        if let Sym::List(items) = list
            && *count == items.len().to_string()
        {
            let mut all = vec!["0".to_string()];
            for item in items.iter() {
                all.push(self.weight(item, some)?);
            }
            return Some(match all.len() {
                1 => "0".to_string(),
                _ => format!("(+ {})", all.join(" ")),
            });
        }
        let list = self.by_position(list)?;
        let round = self.each_name();
        let item = self.each_item(list, element, &round)?;
        let weight = self.weight(&item, some)?;
        // The items of a list that an `if` changed are those of each side.
        let last = self.spelled(&format!("(- {count} 1)"), true);
        let weight = self.spelled(&weight, false);
        self.sums.sum("0", &last, &round, &weight, sums::Sort::Int)
    }

    /// What an item counts for: nothing is known of it, but that the same item counts
    /// for the same. Two decimals that are written with other digits are not the same.
    /// With `some` it is known not to be below 0: a list with only some of the items
    /// then never counts for more.
    fn weight(&mut self, item: &Sym, some: bool) -> Option<String> {
        let mut parts = Vec::new();
        if !self.flatten(item, &mut parts, false) {
            return None;
        }
        let (sorts, terms): (Vec<_>, Vec<_>) = parts.into_iter().unzip();
        let least = if some { "at least 0 " } else { "" };
        let function = quoted(&format!("{}{least}{}", sums::WEIGHT, sorts.join(" ")));
        if some {
            let names: Vec<String> = sorts.iter().map(|_| self.each_name()).collect();
            let binders: Vec<String> = (names.iter().zip(&sorts))
                .map(|(name, sort)| format!("({name} {sort})"))
                .collect();
            let of = format!("({function} {})", names.join(" "));
            self.state(format!(
                "(forall ({}) (! (<= 0 {of}) :pattern ({of})))",
                binders.join(" ")
            ));
        }
        self.declare_kept(&function, || sorts, "Int");
        let terms: Option<Vec<String>> = terms.iter().map(|t| self.in_full(t)).collect();
        Some(format!("({function} {})", terms?.join(" ")))
    }

    /// `term` with what each name of a long term that stands for a list says, so that
    /// it is seen which part of it the round decides; `None` where that is too long.
    fn in_full(&self, term: &str) -> Option<String> {
        fn out(
            s: &sums::S,
            long: &[(String, Vec<String>, String)],
            left: &mut usize,
        ) -> Option<sums::S> {
            let (name, args) = match s {
                sums::S::Atom(name) => (name, &[][..]),
                sums::S::List(items) => match items.first() {
                    Some(sums::S::Atom(name)) => (name, &items[1..]),
                    _ => (&String::new(), &[][..]),
                },
            };
            if let Some((_, positions, term)) = long.iter().find(|(n, ..)| n == name) {
                *left = left.checked_sub(term.len())?;
                let mut args = args.iter().map(|a| out(a, long, left));
                let args: HashMap<&str, sums::S> = (positions.iter())
                    .map(|p| Some((p.as_str(), args.next()??)))
                    .collect::<Option<_>>()?;
                let term = out(&sums::parse(term)?, long, left)?;
                return Some(sums::put_for(&term, &args));
            }
            match s {
                sums::S::Atom(_) => Some(s.clone()),
                sums::S::List(items) => {
                    let items: Option<_> = items.iter().map(|i| out(i, long, left)).collect();
                    Some(sums::S::List(items?))
                }
            }
        }
        if !names_in(term).iter().any(|name| name.starts_with("|list ")) {
            return Some(term.to_string());
        }
        let mut left = LONGEST;
        out(&sums::parse(term)?, &self.long_lists, &mut left).map(|s| sums::print(&s))
    }

    /// `e`, what a guess about a loop of the function that `env` is in says.
    pub(super) fn guess(&mut self, env: &Env<'p>, e: &Expr) -> String {
        let within = std::mem::replace(&mut self.guessing, true);
        let term = self.boolean(env, e, None);
        self.guessing = within;
        term
    }

    /// Whether `kept` holds here, as a term.
    pub(super) fn guessed(&mut self, env: &Env<'p>, kept: &Guess) -> String {
        if kept.firsts.is_empty() {
            return self.guess(env, &kept.expr);
        }
        if let Some(same) = &kept.items {
            return (self.same_items(env, same, &kept.firsts[0]))
                .unwrap_or_else(|| self.unknown("Bool"));
        }
        let mut inside = env.copy();
        let mut within = "true".to_string();
        for first in &kept.firsts {
            let Some((list, count, there)) = self.walked(env, first) else {
                return self.unknown("Bool");
            };
            if there != "true" {
                within = and(&within, &there);
            }
            let of = match first.at.is_some() || there == "true" {
                true => None,
                false => self.by_position(&list),
            };
            inside.params.push(match of {
                None => list,
                Some(of) => self.derived(Self::so_many(&there, &count), ListDef::First(of)),
            });
        }
        let term = self.guess(&inside, &kept.expr);
        match within.as_str() {
            "true" => term,
            _ => format!("(=> {within} {term})"),
        }
    }
}

/// A function, a command or a body, by its place in the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum At {
    Function(usize),
    Command(usize),
    Action(usize, usize),
    Deletion(usize, usize),
}

impl At {
    pub(super) fn function(self, program: &Program) -> &Function {
        match self {
            At::Function(k) => &program.functions[k],
            At::Command(k) => &program.commands[k],
            At::Action(b, k) => &program.bodies[b].actions[k],
            At::Deletion(b, k) => &program.bodies[b].deletions[k],
        }
    }

    /// The body that the statement `s` calls, with what it is given; what it changes or
    /// gives is in the slot after.
    fn called(program: &Program, s: &FnStmt) -> Option<(At, Vec<Expr>, Option<usize>)> {
        match s {
            FnStmt::Act {
                slot,
                aggregate,
                action,
                args,
                ..
            } => {
                let b = program.bodies.iter().position(|b| b.owner == *aggregate)?;
                let named = |all: &[Function]| all.iter().position(|f| f.name == *action);
                let bodies = &program.bodies[b];
                let at = match named(&bodies.actions) {
                    Some(k) => At::Action(b, k),
                    None => At::Deletion(b, named(&bodies.deletions)?),
                };
                let given = std::iter::once(Expr::Let(*slot)).chain(args.iter().cloned());
                Some((at, given.collect(), Some(*slot)))
            }
            // Of what a command gives only its promises are known.
            FnStmt::Command { command, args, .. } => {
                let k = program.commands.iter().position(|c| c.name == *command)?;
                Some((At::Command(k), args.clone(), None))
            }
            _ => None,
        }
    }

    pub(super) fn of(program: &Program, function: &Function) -> Option<At> {
        let same = |at: &At| std::ptr::eq(at.function(program), function);
        At::all(program).into_iter().find(same)
    }

    pub(super) fn subject<'p>(self, program: &'p Proving<'p>) -> Subject<'p> {
        let function = self.function(program);
        match self {
            At::Function(k) if function.role == Role::Plain => function_subject(program, k, false),
            At::Command(k) => command_subject(program, k),
            _ => action_subject(function),
        }
    }

    fn all(program: &Program) -> Vec<At> {
        let bodies = program.bodies.iter().enumerate().flat_map(|(b, bodies)| {
            let actions = (0..bodies.actions.len()).map(move |k| At::Action(b, k));
            actions.chain((0..bodies.deletions.len()).map(move |k| At::Deletion(b, k)))
        });
        (0..program.functions.len())
            .map(At::Function)
            .chain((0..program.commands.len()).map(At::Command))
            .chain(bodies)
            .collect()
    }
}

/// What a proof reads: bodies, and expressions of rules.
#[derive(Default, Clone)]
pub(super) struct Reads<'p> {
    pub(super) bodies: Vec<&'p Function>,
    pub(super) rules: Vec<&'p Expr>,
}

impl<'p> Reads<'p> {
    pub(super) fn body(function: &'p Function) -> Self {
        Reads {
            bodies: vec![function],
            rules: Vec::new(),
        }
    }

    pub(super) fn rule(rule: &'p Expr) -> Self {
        Reads {
            bodies: Vec::new(),
            rules: vec![rule],
        }
    }
}

pub(super) fn every_expr<'e>(e: &'e Expr, see: &mut dyn FnMut(&'e Expr)) {
    see(e);
    for part in e.children() {
        every_expr(part, see);
    }
}

pub(super) fn every_statement<'e>(block: &'e [FnStmt], see: &mut dyn FnMut(&'e FnStmt)) {
    for s in block {
        see(s);
        for inner in s.blocks() {
            every_statement(inner, see);
        }
    }
}

fn returns(block: &[FnStmt]) -> bool {
    let mut found = false;
    every_statement(block, &mut |s| found |= matches!(s, FnStmt::Return(_)));
    found
}

pub(super) fn has_loop(block: &[FnStmt]) -> bool {
    let mut found = false;
    every_statement(block, &mut |s| found |= matches!(s, FnStmt::For { .. }));
    found
}

/// Whether something is asked of the loops of a body: not where all that it does is
/// look for an item, which the proofs read as it is.
fn asked_about(body: &[FnStmt]) -> bool {
    has_loop(body) && looks_for(body).is_none()
}

/// The bodies that `block` calls, in statements and in expressions.
fn calls_of(program: &Program, block: &[FnStmt]) -> Vec<At> {
    let mut calls = Vec::new();
    every_statement(block, &mut |s| {
        calls.extend(At::called(program, s).map(|(at, ..)| at));
        for e in s.exprs() {
            every_expr(e, &mut |e| {
                if let Expr::Call { function, .. } = e {
                    calls.push(At::Function(*function));
                }
            });
        }
    });
    calls
}

/// `program` where the loops that the proofs `reads` read have guesses of their
/// own, those that are proved to be kept; for each of the proofs whether it
/// reads such a loop; what was proved of the guesses.
pub(super) fn guessed<'a>(
    program: &Proving<'a>,
    reads: &[Reads<'_>],
) -> (Proving<'a>, Vec<bool>, Vec<certify::Proved>) {
    let mut found = Found::new(program);
    for read in reads {
        found.all(read);
    }
    // Those that call others before those they call: what is asked of a result
    // is asked of the function that gives it.
    let order: Vec<At> = found.after.iter().rev().copied().collect();
    let mut asked: HashMap<At, Vec<Expr>> = HashMap::new();
    let mut guesses: HashMap<At, OfBody> = HashMap::new();
    for &at in &order {
        let function = at.function(program);
        let asked_of = asked.remove(&at).unwrap_or_default();
        let mut from = Guesser::new(program, function);
        match looks_for(&function.body) {
            Some(_) => from.whether(at, asked_of.clone()),
            None => from.whole(at, asked_of.clone()),
        }
        for (callee, what) in from.of_callees {
            let of = asked.entry(callee).or_default();
            if !of.contains(&what) && of.len() < MOST_ASKED {
                of.push(what);
            }
        }
        if !from.found.is_empty() {
            guesses.insert(at, (from.found, asked_of));
        }
    }
    // And proved the other way around: what a function that is called keeps
    // helps those that call it.
    let mut height: BTreeMap<usize, Vec<At>> = BTreeMap::new();
    for at in &found.after {
        if guesses.contains_key(at) {
            height.entry(found.heights[at]).or_default().push(*at);
        }
    }
    let mut now = program.with(program.kept.clone());
    now.lemmas.guessing = true;
    let mut proved = Vec::new();
    for places in height.into_values() {
        let asked = (places.into_iter())
            .map(|at| (at, guesses.remove(&at).expect("one with guesses")))
            .collect();
        let (kept, more) = keep_proved(&now, asked);
        now = now.with(kept);
        proved.extend(more);
    }
    // A proof that reads none of the loops something is kept in stays as it is.
    let helped = |at: &At| {
        let function = place_in_memory(at.function(program));
        (now.kept.iter()).any(|((of, slot), kept)| {
            *of == function
                && !kept.is_empty()
                && (program.kept.get(&(function, *slot))).is_none_or(|b| b.len() < kept.len())
        })
    };
    let helps = (reads.iter())
        .map(|read| {
            let mut found = Found::new(program);
            found.all(read);
            found.after.iter().any(helped)
        })
        .collect();
    now.again = true;
    (now, helps, proved)
}

/// The bodies some proofs read.
struct Found<'p> {
    program: &'p Program,
    places: HashMap<usize, At>,
    /// Each after those it calls.
    after: Vec<At>,
    heights: HashMap<At, usize>,
    /// Of the rules of refinements and of values.
    ruled: HashMap<(bool, usize), usize>,
}

impl<'p> Found<'p> {
    fn new(program: &'p Program) -> Self {
        let places = (At::all(program).into_iter())
            .map(|at| (place_in_memory(at.function(program)), at))
            .collect();
        Found {
            program,
            places,
            after: Vec::new(),
            heights: HashMap::new(),
            ruled: HashMap::new(),
        }
    }

    fn all(&mut self, reads: &Reads<'p>) {
        for body in &reads.bodies {
            self.enter(body);
        }
        for rule in &reads.rules {
            self.called_in(rule);
        }
    }

    /// How many calls deep it goes.
    fn enter(&mut self, function: &Function) -> usize {
        let at = self.places[&place_in_memory(function)];
        self.go(at)
    }

    fn go(&mut self, at: At) -> usize {
        if let Some(height) = self.heights.get(&at) {
            return *height;
        }
        // One that calls itself is met again here.
        self.heights.insert(at, 0);
        let function = at.function(self.program);
        let mut height = 0;
        // The rules of the values it is given, reads and gives.
        let types = &function.refined;
        for ty in (types.params.iter().chain(&types.lets)).chain(&types.result) {
            height = height.max(self.rules_of(ty));
        }
        for (_, refinement) in &types.sites {
            height = height.max(self.rules(true, *refinement));
        }
        let mut exprs: Vec<&'p Expr> = Vec::new();
        let mut called: Vec<At> = Vec::new();
        every_statement(&function.body, &mut |s| {
            exprs.extend(s.exprs());
            called.extend(At::called(self.program, s).map(|(at, ..)| at));
        });
        exprs.extend(function.refined.ensures.iter().map(|e| &e.expr));
        exprs.extend(function.requires.iter().map(|r| &r.expr));
        for e in exprs {
            height = height.max(self.called_in(e));
        }
        for at in called {
            height = height.max(self.go(at) + 1);
        }
        self.heights.insert(at, height);
        self.after.push(at);
        height
    }

    /// The functions `e` calls: one more than the deepest of them.
    fn called_in(&mut self, e: &Expr) -> usize {
        let mut called = Vec::new();
        let mut made = Vec::new();
        every_expr(e, &mut |e| match e {
            Expr::Call { function, .. } => called.push(*function),
            Expr::Record { value, .. } | Expr::With { value, .. } => made.push(*value),
            _ => {}
        });
        let made = made.into_iter().map(|k| self.rules(false, k)).max();
        (called.into_iter())
            .map(|k| self.go(At::Function(k)) + 1)
            .max()
            .max(made)
            .unwrap_or(0)
    }

    /// The same of the rules of every value in one of type `ty`.
    fn rules_of(&mut self, ty: &Ty) -> usize {
        match ty {
            Ty::List(of) | Ty::Option(of) => self.rules_of(of),
            Ty::Identity { base, .. } => self.rules_of(base),
            Ty::Refined { name: of, base } => {
                let of = (self.program.refinements.iter()).position(|r| r.name == *of);
                let own = of.map_or(0, |k| self.rules(true, k));
                own.max(self.rules_of(base))
            }
            Ty::ValueRef(of) => {
                let of = (self.program.values.iter()).position(|v| v.name == *of);
                of.map_or(0, |k| self.rules(false, k))
            }
            _ => 0,
        }
    }

    /// The same of the rules of a value, or of a refinement, with those of its parts.
    fn rules(&mut self, refinement: bool, value: usize) -> usize {
        if let Some(height) = self.ruled.get(&(refinement, value)) {
            return *height;
        }
        // A value may have one of its own type in it.
        self.ruled.insert((refinement, value), 0);
        let program = self.program;
        let rules = (program.invariants.iter())
            .filter(|rule| rule.refinement == refinement && rule.value == value);
        let mut height = rules
            .map(|rule| self.called_in(&rule.expr))
            .max()
            .unwrap_or(0);
        if !refinement {
            for field in &program.values[value].fields {
                height = height.max(self.rules_of(&field.ty));
            }
        }
        self.ruled.insert((refinement, value), height);
        height
    }
}

/// The numbers and lists a slot has before a statement: what was put in it
/// last, where every run put that there.
type Live = HashMap<usize, Option<Expr>>;

/// Reads what is asked of a body back to its loops.
pub(super) struct Guesser<'p> {
    program: &'p Program,
    function: &'p Function,
    /// How many parameters the function has.
    base: usize,
    firsts: Vec<First>,
    /// For each loop, by its slot.
    pub(super) found: OfLoops,
    /// What is asked of the results of functions that are called: on
    /// `Param(n)` for the result of one with `n` parameters.
    pub(super) of_callees: Vec<(At, Expr)>,
    /// What holds at every end, on `Param(base)` for what is returned.
    ends: Vec<Expr>,
    /// What is proved already of each loop, by its slot: what a round needs of
    /// the one before it for that is not looked for.
    kept: HashMap<usize, Vec<Guess>>,
    /// The loops around what is read, by their slots, the innermost last, with what the
    /// rounds of each set.
    inside: Vec<(usize, HashSet<usize>)>,
    /// Whether something is asked of a body that is called.
    asked: RefCell<HashMap<At, bool>>,
    /// What the lists in the slots are made of ([`made_in`]).
    made: HashMap<usize, Made>,
    /// Where only one thing is asked of the body: what is needed at that place, if any.
    alone: Option<Option<Span>>,
}

/// The one thing that is asked of a body.
#[derive(Clone)]
pub(super) enum Only {
    /// Of what it gives, on `Param(n)` after the `n` parameters.
    Ends(Vec<Expr>),
    /// What is needed at a place in it, or the invariant of a loop whose name is there.
    At(Span),
}

fn boxed(e: Expr) -> Box<Expr> {
    Box::new(e)
}

fn arith(op: ArithOp, left: Expr, right: Expr) -> Expr {
    match (op, &left, &right) {
        (ArithOp::Add, Expr::Int(a), Expr::Int(b)) if a.checked_add(*b).is_some() => {
            Expr::Int(a + b)
        }
        (ArithOp::Sub, Expr::Int(a), Expr::Int(b)) if a.checked_sub(*b).is_some() => {
            Expr::Int(a - b)
        }
        (ArithOp::Add | ArithOp::Sub, _, Expr::Int(0)) => left,
        (ArithOp::Add, Expr::Int(0), _) => right,
        // Two numbers added one after the other are one.
        (
            ArithOp::Add | ArithOp::Sub,
            Expr::Arith {
                op: inner @ (ArithOp::Add | ArithOp::Sub),
                dec: false,
                left: of,
                right: by,
                ..
            },
            Expr::Int(b),
        ) if matches!(**by, Expr::Int(a) if (-1000..1000).contains(&a) && (-1000..1000).contains(b)) =>
        {
            let Expr::Int(a) = **by else {
                unreachable!("a number");
            };
            let a = if *inner == ArithOp::Add { a } else { -a };
            let b = if op == ArithOp::Add { *b } else { -b };
            match a + b {
                n if n < 0 => arith(ArithOp::Sub, (**of).clone(), Expr::Int(-n)),
                n => arith(ArithOp::Add, (**of).clone(), Expr::Int(n)),
            }
        }
        _ => Expr::Arith {
            op,
            dec: false,
            left: boxed(left),
            right: boxed(right),
            written: Default::default(),
        },
    }
}

fn order(op: OrderOp, dec: bool, left: Expr, right: Expr) -> Expr {
    Expr::Order {
        op,
        dec,
        left: boxed(left),
        right: boxed(right),
        written: Default::default(),
    }
}

/// The parts of `e`, each with how many parameters of its own it is inside of.
fn parts_of(e: &Expr) -> Vec<(&Expr, usize)> {
    let own = match e {
        Expr::ListUpdate { .. }
        | Expr::ListMap { .. }
        | Expr::ListAll { .. }
        | Expr::Once { .. } => 1,
        Expr::ForEvery { params, .. } => params.len(),
        _ => 0,
    };
    let item: Option<&Expr> = match e {
        Expr::ListUpdate { item, .. }
        | Expr::ListMap { item, .. }
        | Expr::ListAll { item, .. }
        | Expr::Once { item, .. }
        | Expr::ForEvery { item, .. } => Some(item),
        _ => None,
    };
    (e.children().into_iter())
        .map(|part| {
            let inside = item.is_some_and(|item| std::ptr::eq(item, part));
            (part, if inside { own } else { 0 })
        })
        .collect()
}

/// `e` with `to(part)` for each part of it that `from` says yes to; both are
/// given the part with how many parameters it is inside of.
fn replaced(e: &Expr, inside: usize, to: &mut dyn FnMut(&Expr, usize) -> Option<Expr>) -> Expr {
    if let Some(new) = to(e, inside) {
        return new;
    }
    let parts: Vec<Expr> = (parts_of(e).into_iter())
        .map(|(part, own)| replaced(part, inside + own, to))
        .collect();
    let mut e = e.clone();
    for (part, new) in e.children_mut().into_iter().zip(parts) {
        *part = new;
    }
    e
}

/// `e`, which is written outside, inside of `inside` parameters.
fn moved_in(e: &Expr, inside: usize) -> Expr {
    match inside {
        0 => e.clone(),
        _ => e.map_params(&|k| k + inside),
    }
}

/// `e` with `to` wherever `from` is in it.
fn with_for(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    replaced(e, 0, &mut |part, inside| {
        (*part == moved_in(from, inside)).then(|| moved_in(to, inside))
    })
}

/// Whether `e` reads a slot that is `such`.
pub(super) fn reads_let(e: &Expr, such: &dyn Fn(usize) -> bool) -> bool {
    let mut found = false;
    every_expr(e, &mut |e| found |= matches!(e, Expr::Let(k) if such(*k)));
    found
}

/// The parameters `e` reads, from outside of it.
fn params_read(e: &Expr, inside: usize, out: &mut BTreeSet<usize>) {
    if let Expr::Param(k) = e
        && *k >= inside
    {
        out.insert(k - inside);
    }
    for (part, own) in parts_of(e) {
        params_read(part, inside + own, out);
    }
}

/// The lists that go into a list, each with the type of its items, or `None` where that is
/// the type of those of the list.
type Made = Vec<(Expr, Option<Ty>)>;

/// The lists that `e`, a list, is made of itself: what the calls in it are given, and what
/// has an item more, another or one less in it.
fn parts_of_list(program: &Program, e: &Expr, out: &mut Made) {
    let mut of_same = |e: &Expr| out.push((e.clone(), None));
    match &e.without_places() {
        Expr::ListAppend { of, .. }
        | Expr::ListUpdate { of, .. }
        | Expr::ListRemoveAt { of, .. } => {
            of_same(of);
        }
        Expr::Choose {
            then, otherwise, ..
        } => {
            of_same(then);
            of_same(otherwise);
        }
        Expr::ListMap { from, of, .. } => {
            out.push(((**of).clone(), Some(from.plain().clone())));
        }
        Expr::Call { function, args, .. } => {
            for (arg, param) in args.iter().zip(&program.functions[*function].params) {
                if let Ty::List(element) = param.ty.plain() {
                    out.push((arg.clone(), Some(element.plain().clone())));
                }
            }
        }
        _ => {}
    }
}

/// What the lists in the slots of `block` are made of there, however often one is set and
/// in whatever loop or `if`: what each is given, and what the loops around that read the
/// items of. `around` are the lists read by the loops around the block, `base` is how many
/// parameters the body has.
fn made_in(block: &[FnStmt], base: usize, around: &Made, out: &mut HashMap<usize, Made>) {
    for s in block {
        let mut here = Cow::Borrowed(around);
        if let FnStmt::For { body, .. } = s {
            every_statement(body, &mut |s| {
                for e in s.exprs() {
                    every_expr(e, &mut |e| {
                        if let Expr::ListAt { of, element, .. } = e {
                            let read = (of.without_places(), Some(element.plain().clone()));
                            // One that only a reading of every item has is none of the body.
                            let mut params = BTreeSet::new();
                            params_read(&read.0, 0, &mut params);
                            if params.iter().all(|k| *k < base) && !here.contains(&read) {
                                here.to_mut().push(read);
                            }
                        }
                    });
                }
            });
        }
        if let FnStmt::Let { slot, value } = s {
            let of = out.entry(*slot).or_default();
            for part in std::iter::once((value.without_places(), None)).chain(here.iter().cloned())
            {
                if part.0 != Expr::Let(*slot) && !of.contains(&part) {
                    of.push(part);
                }
            }
        }
        for inner in s.blocks() {
            made_in(inner, base, &here, out);
        }
    }
}

/// The slots set in `block`, at any depth.
fn set_in(block: &[FnStmt]) -> HashSet<usize> {
    let mut out = HashSet::new();
    every_statement(block, &mut |s| out.extend(s.sets()));
    out
}

/// `e` with what is known of its parts worked out: what is read back through a
/// round says much twice.
fn simple(e: &Expr) -> Expr {
    let mut e = e.clone();
    for part in e.children_mut() {
        *part = simple(part);
    }
    let truth = |e: &Expr| match e {
        Expr::Bool(b) => Some(*b),
        _ => None,
    };
    match &e {
        Expr::Not(of) => match &**of {
            Expr::Bool(b) => Expr::Bool(!b),
            Expr::Not(of) => (**of).clone(),
            _ => e,
        },
        Expr::And(a, b) => match (truth(a), truth(b)) {
            (Some(true), _) => (**b).clone(),
            (_, Some(true)) => (**a).clone(),
            (Some(false), _) | (_, Some(false)) => Expr::Bool(false),
            _ => e,
        },
        Expr::Or(a, b) => match (truth(a), truth(b)) {
            (Some(false), _) => (**b).clone(),
            (_, Some(false)) => (**a).clone(),
            (Some(true), _) | (_, Some(true)) => Expr::Bool(true),
            _ => e,
        },
        Expr::Implies(a, b) => match (truth(a), truth(b)) {
            (Some(true), _) => (**b).clone(),
            (Some(false), _) | (_, Some(true)) => Expr::Bool(true),
            (_, Some(false)) => simple(&Expr::Not(a.clone())),
            _ => e,
        },
        Expr::Field { of, value, field } => match &**of {
            Expr::Record { fields, .. } => fields[*field].clone(),
            Expr::With { base, fields, .. } => match fields.iter().find(|(k, _)| k == field) {
                Some((_, new)) => new.clone(),
                None => simple(&Expr::Field {
                    of: base.clone(),
                    value: *value,
                    field: *field,
                }),
            },
            Expr::Shape { of, fields, .. } => match &**of {
                Expr::Record { fields: all, .. } => all[fields[*field]].clone(),
                _ => e,
            },
            _ => e,
        },
        Expr::Choose {
            cond,
            then,
            otherwise,
        } => match truth(cond) {
            Some(true) => (**then).clone(),
            Some(false) => (**otherwise).clone(),
            None => e,
        },
        Expr::ListCount(of) => match &**of {
            Expr::List { items, .. } => Expr::Int(i64::try_from(items.len()).unwrap_or(0)),
            Expr::ListAppend { of, .. } => arith(
                ArithOp::Add,
                simple(&Expr::ListCount(of.clone())),
                Expr::Int(1),
            ),
            Expr::ListUpdate { of, .. } => simple(&Expr::ListCount(of.clone())),
            Expr::ListRemoveAt { of, .. } => arith(
                ArithOp::Sub,
                simple(&Expr::ListCount(of.clone())),
                Expr::Int(1),
            ),
            _ => e,
        },
        Expr::ListAll { of, item, .. } => match &**of {
            Expr::List { items, .. } if items.is_empty() => Expr::Bool(true),
            Expr::List { items, .. } if items.len() == 1 => simple(&on_item(item, &items[0])),
            _ => e,
        },
        Expr::ListAt { of, position, .. } => match &**of {
            Expr::ListUpdate {
                of: was,
                position: changed,
                item,
            } if changed == position => {
                let mut one = e.clone();
                *one.children_mut()[0] = (**was).clone();
                simple(&on_item(item, &one))
            }
            _ => e,
        },
        Expr::Once { of, item, .. } => simple(&on_item(item, of)),
        Expr::AggregateField { .. }
        | Expr::EntityField { .. }
        | Expr::EntityState { .. }
        | Expr::StateField { .. } => match read_of_entity(&e) {
            Some(read) => simple(&read),
            None => e,
        },
        Expr::Arith {
            op: op @ (ArithOp::Add | ArithOp::Sub),
            dec: false,
            left,
            right,
            ..
        } => arith(*op, (**left).clone(), (**right).clone()),
        Expr::Order {
            op, left, right, ..
        } => match (&**left, &**right) {
            (Expr::Int(a), Expr::Int(b)) => Expr::Bool(match op {
                OrderOp::Lt => a < b,
                OrderOp::Le => a <= b,
                OrderOp::Gt => a > b,
                OrderOp::Ge => a >= b,
            }),
            // A count is never less than 0. That it is 0 or more stays as it is said: a
            // proof is found sooner where it reads that.
            (Expr::ListCount(_), Expr::Int(n))
                if *n < i64::from(*op == OrderOp::Lt)
                    && matches!(op, OrderOp::Lt | OrderOp::Le) =>
            {
                Expr::Bool(false)
            }
            _ => e,
        },
        Expr::Equal { left, right, .. } => match (&**left, &**right) {
            (Expr::Int(a), Expr::Int(b)) => Expr::Bool(a == b),
            (Expr::Bool(a), Expr::Bool(b)) => Expr::Bool(a == b),
            _ => e,
        },
        _ => e,
    }
}

/// What the field, the state or the field of a state that `e` reads of an entity is,
/// where it is said what the entity is made of or changed to.
fn read_of_entity(e: &Expr) -> Option<Expr> {
    let of = match e {
        Expr::AggregateField { of, .. }
        | Expr::EntityField { of, .. }
        | Expr::EntityState { of, .. }
        | Expr::StateField { of, .. } => &**of,
        _ => return None,
    };
    // The same of what it was before a change to something else.
    let before = |was: &Expr| {
        let mut e = e.clone();
        for part in e.children_mut() {
            *part = was.clone();
        }
        Some(read_of_entity(&e).unwrap_or(e))
    };
    match (e, of) {
        (
            Expr::AggregateField { field, .. } | Expr::EntityField { field, .. },
            Expr::EntityWith { of, fields, .. },
        ) => match fields.iter().rfind(|(k, _)| k == field) {
            Some((_, new)) => Some(new.clone()),
            None => before(of),
        },
        (_, Expr::EntityWith { of, .. }) => before(of),
        (
            Expr::AggregateField { field, .. } | Expr::EntityField { field, .. },
            Expr::Entity { fields, .. },
        ) => fields.get(*field).cloned(),
        (
            Expr::EntityState { dim, .. },
            Expr::EntityMove {
                dim: moved, target, ..
            },
        ) if dim == moved => Some(Expr::Int(i64::try_from(*target).ok()?)),
        (
            Expr::StateField { dim, index, .. },
            Expr::EntityMove {
                dim: moved, fields, ..
            },
        ) if dim == moved => fields.get(*index).cloned(),
        (_, Expr::EntityMove { of, .. }) => before(of),
        (Expr::EntityState { dim, .. }, Expr::Entity { start, .. }) => match start.get(*dim)? {
            Expr::State { state, .. } => Some(Expr::Int(i64::try_from(*state).ok()?)),
            _ => None,
        },
        (Expr::StateField { dim, index, .. }, Expr::Entity { start, .. }) => {
            match start.get(*dim)? {
                Expr::State { fields, .. } => fields.get(*index).cloned(),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `item`, which reads `of` as parameter 0, on it.
fn on_item(item: &Expr, of: &Expr) -> Expr {
    item.substitute(
        &|k| match k {
            0 => of.clone(),
            _ => Expr::Param(k - 1),
        },
        &Expr::Let,
    )
}

/// `rule` on what `given` says its parameters are.
fn on(rule: &Expr, given: &[Expr]) -> Expr {
    let given: Vec<Expr> = given.iter().map(Expr::without_places).collect();
    rule.without_places().substitute(
        &|k| given.get(k).cloned().unwrap_or(Expr::Param(k)),
        &Expr::Let,
    )
}

/// What a body says that goes through a list until it finds an item for which something
/// is so, and gives whether there is one, or whether there is none.
fn looks_for(body: &[FnStmt]) -> Option<Expr> {
    let [
        FnStmt::For {
            slot,
            from: Expr::Int(0),
            to,
            body,
            ..
        },
        FnStmt::Return(none),
    ] = body
    else {
        return None;
    };
    let Expr::Bool(none) = none.without_places() else {
        return None;
    };
    let [
        names @ ..,
        FnStmt::If {
            cond,
            then,
            otherwise,
        },
    ] = body.as_slice()
    else {
        return None;
    };
    if !otherwise.is_empty()
        || !matches!(then.as_slice(), [FnStmt::Return(found)]
            if matches!(found.without_places(), Expr::Bool(b) if b != none))
    {
        return None;
    }
    let mut cond = cond.without_places();
    for name in names.iter().rev() {
        let FnStmt::Let { slot, value } = name else {
            return None;
        };
        let value = value.without_places();
        cond = cond.substitute(&Expr::Param, &|k| match k == *slot {
            true => value.clone(),
            false => Expr::Let(k),
        });
    }
    let Expr::Arith {
        op: ArithOp::Sub,
        left: all,
        right: one,
        ..
    } = to.without_places()
    else {
        return None;
    };
    let (Expr::ListCount(list), Expr::Int(1)) = (*all, *one) else {
        return None;
    };
    let mut of_items = None;
    let item = replaced(&cond, 0, &mut |part, inside| match part {
        Expr::ListAt {
            of,
            position,
            element,
            ..
        } if **of == moved_in(&list, inside) && **position == Expr::Let(*slot) => {
            of_items = Some(element.clone());
            Some(Expr::Param(RESULT + inside))
        }
        _ => None,
    });
    if reads_let(&item, &|_| true) || reads_let(&list, &|_| true) {
        return None;
    }
    let item = item.map_params(&|k| match k == RESULT {
        true => 0,
        false => k + 1,
    });
    let all = Expr::ListAll {
        element: of_items?.erased(),
        of: list,
        item: boxed(Expr::Not(boxed(item))),
    };
    Some(match none {
        true => all,
        false => Expr::Not(boxed(all)),
    })
}

/// What `function` requires, on its parameters. What a constructor, an action or a
/// deletion does is checked where its body begins.
fn required(function: &Function) -> Vec<Expr> {
    let rules = function.requires.iter().map(|rule| rule.expr.clone());
    let begin: Vec<&FnStmt> = (function.body.iter())
        .take_while(|s| matches!(s, FnStmt::Let { .. } | FnStmt::Check { .. }))
        .collect();
    let mut asked: Vec<Expr> = Vec::new();
    for s in begin.into_iter().rev() {
        match s {
            FnStmt::Check { cond, .. } => asked.push(cond.without_places()),
            FnStmt::Let { slot, value } => {
                let value = value.without_places();
                for e in &mut asked {
                    *e = e.substitute(&Expr::Param, &|k| match k == *slot {
                        true => value.clone(),
                        false => Expr::Let(k),
                    });
                }
            }
            _ => unreachable!("a test or a name"),
        }
    }
    rules.chain(asked).collect()
}

/// `e` with the parts of its sums left out that are `unknown`, given how many
/// parameters they are inside of. Without a part that is above 0 two may be equal.
fn without_unknown(e: &Expr, inside: usize, unknown: &dyn Fn(&Expr, usize) -> bool) -> Expr {
    replaced(e, inside, &mut |part, inside| {
        if let Expr::Order {
            op,
            dec,
            left,
            right,
            ..
        } = part
        {
            let sides = [left, right].map(|side| without_unknown(side, inside, unknown));
            let op = match op {
                _ if sides[0] == **left && sides[1] == **right => return None,
                OrderOp::Lt | OrderOp::Le => OrderOp::Le,
                OrderOp::Gt | OrderOp::Ge => OrderOp::Ge,
            };
            let [left, right] = sides;
            return Some(order(op, *dec, left, right));
        }
        let Expr::Arith {
            op: op @ (ArithOp::Add | ArithOp::Sub),
            dec,
            left,
            right,
            ..
        } = part
        else {
            return None;
        };
        let zero = match dec {
            true => Expr::Dec("0".to_string()),
            false => Expr::Int(0),
        };
        match (unknown(left, inside), unknown(right, inside), op) {
            (_, true, _) => Some(without_unknown(left, inside, unknown)),
            (true, _, ArithOp::Add) => Some(without_unknown(right, inside, unknown)),
            (true, ..) => {
                let mut part = part.clone();
                *part.children_mut()[0] = zero;
                Some(without_unknown(&part, inside, unknown))
            }
            _ => None,
        }
    })
}

/// Whether `e` has more than `most` parts.
fn larger(e: &Expr, most: usize) -> bool {
    fn left(e: &Expr, most: usize) -> Option<usize> {
        let mut most = most.checked_sub(1)?;
        for part in e.children() {
            most = left(part, most)?;
        }
        Some(most)
    }
    left(e, most).is_none()
}

fn put(out: &mut Vec<Expr>, e: Expr) {
    if out.len() >= MOST_ASKED || larger(&e, 10 * MOST_PARTS) {
        return;
    }
    let e = simple(&e);
    if !matches!(e, Expr::Bool(_)) && !larger(&e, MOST_PARTS) && !out.contains(&e) {
        out.push(e);
    }
}

/// Which of the tests `flags` add to a number once they are set, and which take from it:
/// each way in which at least one does.
fn numbers_by(flags: &[Expr]) -> Vec<Vec<(ArithOp, Expr)>> {
    let mut out = vec![Vec::new()];
    for flag in flags {
        for k in 0..out.len() {
            for op in [ArithOp::Sub, ArithOp::Add] {
                let mut with = out[k].clone();
                with.push((op, flag.clone()));
                out.push(with);
            }
        }
    }
    out.remove(0);
    out
}

/// That `e` is not so.
fn negated(e: &Expr) -> Expr {
    match e {
        Expr::Not(of) => (**of).clone(),
        e => Expr::Not(boxed(e.clone())),
    }
}

/// What `e` says that it is one of, however that is written: one part where it says no
/// such thing.
fn ways(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Or(a, b) => {
            ways(a, out);
            ways(b, out);
        }
        Expr::Implies(a, b) => {
            ways(&negated(a), out);
            ways(b, out);
        }
        Expr::Not(of) => match &**of {
            Expr::And(a, b) => {
                ways(&negated(a), out);
                ways(&negated(b), out);
            }
            Expr::Not(of) => ways(of, out),
            _ => put(out, e.clone()),
        },
        _ => put(out, e.clone()),
    }
}

/// `e`, and what it is made of that may hold on its own.
fn taken_apart(e: &Expr, out: &mut Vec<Expr>) {
    put(out, e.clone());
    match e {
        Expr::And(a, b) | Expr::Or(a, b) => {
            taken_apart(a, out);
            taken_apart(b, out);
        }
        // All that it rests on, or the last of that, or nothing.
        Expr::Implies(_, b) => match &**b {
            Expr::Implies(..) => {
                let mut last = b;
                while let Expr::Implies(_, inner) = &**last
                    && let Expr::Implies(..) = &**inner
                {
                    last = inner;
                }
                taken_apart(last, out);
            }
            _ => taken_apart(b, out),
        },
        Expr::Choose {
            then, otherwise, ..
        } => {
            taken_apart(then, out);
            taken_apart(otherwise, out);
        }
        Expr::Not(of) => match &**of {
            Expr::And(a, b) | Expr::Or(a, b) => {
                for part in [a, b] {
                    taken_apart(&negated(part), out);
                }
            }
            Expr::Implies(a, b) => {
                taken_apart(a, out);
                taken_apart(&negated(b), out);
            }
            Expr::Not(of) => taken_apart(of, out),
            _ => {}
        },
        // Of a list with one item changed or added: of what it was, and of that item.
        Expr::ListAll { of, item, element } => {
            let (was, one) = match &**of {
                Expr::ListAppend { of, item, .. } => (of, (**item).clone()),
                Expr::ListUpdate {
                    of,
                    position,
                    item: to,
                } => {
                    let was = Expr::ListAt {
                        element: element.clone(),
                        of: of.clone(),
                        position: position.clone(),
                        written: Default::default(),
                    };
                    (of, on_item(to, &was))
                }
                _ => return,
            };
            let of_was = Expr::ListAll {
                element: element.clone(),
                of: was.clone(),
                item: item.clone(),
            };
            taken_apart(&of_was, out);
            taken_apart(&on_item(item, &one), out);
        }
        // A sum is not below 0 where neither part is.
        Expr::Order {
            op: OrderOp::Ge | OrderOp::Gt,
            dec,
            left,
            right,
            ..
        } if is_zero(right) => {
            if let Expr::Arith {
                op: ArithOp::Add,
                left: a,
                right: b,
                ..
            } = &**left
            {
                for part in [a, b] {
                    let part = order(OrderOp::Ge, *dec, (**part).clone(), (**right).clone());
                    taken_apart(&part, out);
                }
            }
        }
        _ => {}
    }
}

fn is_zero(e: &Expr) -> bool {
    match e {
        Expr::Int(0) => true,
        Expr::Dec(text) => text.chars().all(|c| matches!(c, '0' | '.' | '-')),
        _ => false,
    }
}

/// The parts of a loop that guesses are made from.
struct Walk<'a> {
    slot: usize,
    from: &'a Expr,
    to: &'a Expr,
    body: &'a [FnStmt],
    /// What its rounds set.
    changed: HashSet<usize>,
    /// The lists a round reads the next item of, with how many it and those
    /// before it have read, and the type of an item.
    walked: Vec<Walked>,
}

impl<'p> Guesser<'p> {
    pub(super) fn new(program: &'p Program, function: &'p Function) -> Self {
        let mut made = HashMap::new();
        if has_loop(&function.body) {
            made_in(
                &function.body,
                function.params.len(),
                &Made::new(),
                &mut made,
            );
        }
        Guesser {
            made,
            program,
            function,
            base: function.params.len(),
            firsts: Vec::new(),
            found: Vec::new(),
            of_callees: Vec::new(),
            ends: Vec::new(),
            kept: HashMap::new(),
            inside: Vec::new(),
            asked: RefCell::default(),
            alone: None,
        }
    }

    /// Reads the body, of which only `only` is asked.
    pub(super) fn only(&mut self, at: At, only: Only) {
        self.alone = Some(match only {
            Only::Ends(ends) => {
                self.ends = ends;
                None
            }
            Only::At(span) => Some(span),
        });
        self.back_from_ends(at);
    }

    /// Reads the whole body, of whose result a caller asks `asked`.
    fn whole(&mut self, at: At, asked: Vec<Expr>) {
        let function = self.function;
        (self.ends).extend(function.refined.ensures.iter().map(|e| e.expr.clone()));
        self.ends.extend(asked);
        if let At::Action(b, _) = at {
            self.ends
                .extend(self.own_rules(&self.program.bodies[b].owner));
        } else if let Role::Makes(owner) = &function.role {
            self.ends.extend(self.own_rules(owner));
        }
        self.back_from_ends(at);
    }

    /// Reads the body from its ends back, where `ends` is asked.
    fn back_from_ends(&mut self, at: At) {
        let function = self.function;
        self.ends = (self.ends.iter())
            .map(|e| self.of_parts(&e.without_places()))
            .collect();
        let ends = self.ends.clone();
        self.back(
            &function.body,
            ends_of_actions(at, &ends, self.base),
            &Live::new(),
        );
        self.found.reverse();
    }

    /// The same of a body whose loop needs no guesses: it says whether there is an item
    /// for which something is so, which is asked of what that calls.
    fn whether(&mut self, at: At, mut asked: Vec<Expr>) {
        let At::Function(function) = at else { return };
        let ensures = &self.function.refined.ensures;
        asked.extend(ensures.iter().map(|e| e.expr.without_places()));
        let base = self.base;
        let gives = Expr::Call {
            function,
            args: (0..base).map(Expr::Param).collect(),
            written: Default::default(),
        };
        for e in asked {
            let e = replaced(&e, 0, &mut |part, inside| {
                (*part == Expr::Param(base + inside)).then(|| moved_in(&gives, inside))
            });
            self.asked_of_calls(&self.unfolded(&e));
        }
    }

    /// The rules of the entity or aggregate `name`, on what a body gives.
    fn own_rules(&self, name: &str) -> Vec<Expr> {
        let base = self.base;
        (self.rules_of(name).iter())
            .map(|rule| rule.map_params(&|k| k + base))
            .collect()
    }

    /// The rules of the entity or aggregate `name` and of the entities in its lists,
    /// on it as parameter 0.
    fn rules_of(&self, name: &str) -> Vec<Expr> {
        let program = self.program;
        let mut out: Vec<Expr> = (program.bodies.iter().filter(|b| b.owner == name))
            .flat_map(|b| b.invariants.iter().map(|rule| rule.expr.clone()))
            .collect();
        let aggregate = program.aggregates.iter().find(|a| a.name == name);
        let entity = program.entities.iter().find(|e| e.name == name);
        let fields = (aggregate.map(|a| &a.fields)).or(entity.map(|e| &e.fields));
        for (k, field) in fields.into_iter().flatten().enumerate() {
            let Ty::List(of) = field.ty.plain() else {
                continue;
            };
            let Ty::EntityRef(inner) = of.plain() else {
                continue;
            };
            let own = boxed(Expr::Param(0));
            let (name, field) = (name.to_string(), k);
            let list = match aggregate {
                Some(_) => Expr::AggregateField {
                    of: own,
                    aggregate: name,
                    field,
                },
                None => Expr::EntityField {
                    of: own,
                    entity: name,
                    field,
                },
            };
            for rule in self.rules_of(inner) {
                out.push(Expr::ListAll {
                    element: (**of).clone(),
                    of: boxed(list.clone()),
                    item: boxed(rule),
                });
            }
        }
        out
    }

    /// `e` with every slot `l(k)`, also in the lists its firsts are of.
    fn substituted(&mut self, e: &Expr, l: &dyn Fn(usize) -> Expr) -> Expr {
        let base = self.base;
        let mut read = BTreeSet::new();
        params_read(e, 0, &mut read);
        let mut now: HashMap<usize, usize> = HashMap::new();
        for k in read.into_iter().filter(|k| *k >= base) {
            let first = self.firsts[k - base].clone();
            let first = First {
                of: first.of.substitute(&Expr::Param, l),
                element: first.element,
                count: first.count.substitute(&Expr::Param, l),
                at: (first.at.as_ref()).map(|at| at.substitute(&Expr::Param, l)),
            };
            now.insert(k, self.first(first));
        }
        e.substitute(&|k| Expr::Param(now.get(&k).copied().unwrap_or(k)), l)
    }

    /// The parameter that stands for `first`.
    fn first(&mut self, first: First) -> usize {
        let known = self.firsts.iter().position(|f| *f == first);
        self.base
            + known.unwrap_or_else(|| {
                self.firsts.push(first);
                self.firsts.len() - 1
            })
    }

    /// Whether `e` reads one of `slots`, also in what its firsts are of.
    fn reads(&self, e: &Expr, slots: &HashSet<usize>) -> bool {
        let such = |k: usize| slots.contains(&k);
        let mut read = BTreeSet::new();
        params_read(e, 0, &mut read);
        reads_let(e, &such)
            || (read.into_iter())
                .filter_map(|k| self.firsts.get(k.checked_sub(self.base)?))
                .any(|first| first.reads(&such))
    }

    /// What is asked at the begin of `block`, where `after` is asked at its
    /// end, and the guesses for the loops in it. `live`: what the slots have
    /// before it.
    fn back(&mut self, block: &'p [FnStmt], after: Vec<Expr>, live: &Live) -> Vec<Expr> {
        let mut lives = Vec::new();
        if has_loop(block) {
            let mut live = live.clone();
            for s in block {
                lives.push(live.clone());
                for inner in s.blocks() {
                    live.extend(set_in(inner).into_iter().map(|k| (k, None)));
                }
                live.extend(s.sets().into_iter().map(|k| (k, None)));
                if let FnStmt::Let { slot, value } = s {
                    let own = reads_let(value, &|k| k == *slot);
                    live.insert(*slot, (!own).then(|| value.without_places()));
                }
            }
        }
        let mut asked = after;
        for (k, s) in block.iter().enumerate().rev() {
            asked = self.step(s, asked, lives.get(k).unwrap_or(live));
        }
        asked
    }

    fn step(&mut self, s: &'p FnStmt, after: Vec<Expr>, live: &Live) -> Vec<Expr> {
        let mut out = Vec::new();
        match s {
            FnStmt::Return(value) => {
                let value = value.without_places();
                let base = self.base;
                let around = self.inside.last().and_then(|(slot, _)| self.kept.get(slot));
                let kept = |end: &Expr| {
                    around.is_some_and(|kept| {
                        (kept.iter()).any(|kept| kept.of_returned() && kept.expr == *end)
                    })
                };
                let ends = self.ends.iter().filter(|end| !kept(end)).cloned();
                for end in ends.collect::<Vec<_>>() {
                    let end = end.substitute(
                        &|k| match k == base {
                            true => value.clone(),
                            false => Expr::Param(k),
                        },
                        &Expr::Let,
                    );
                    put(&mut out, end);
                }
            }
            FnStmt::Let { slot, .. }
            | FnStmt::Make { slot, .. }
            | FnStmt::Identify { slot, .. } => {
                let value = match s {
                    FnStmt::Let { value, .. } | FnStmt::Make { value, .. } => {
                        value.without_places()
                    }
                    FnStmt::Identify {
                        source,
                        aggregate,
                        identity,
                        ..
                    } => self.identified(*source, aggregate, identity),
                    _ => unreachable!("puts a value in a slot"),
                };
                for e in after {
                    let e = self.substituted(&e, &|k| match k == *slot {
                        true => value.clone(),
                        false => Expr::Let(k),
                    });
                    put(&mut out, e);
                }
            }
            FnStmt::If {
                cond,
                then,
                otherwise,
            } => {
                let cond = cond.without_places();
                let a = self.back(then, after.clone(), live);
                let b = self.back(otherwise, after, live);
                let not = Expr::Not(boxed(cond.clone()));
                for (side, other, when) in [(&a, &b, &cond), (&b, &a, &not)] {
                    for e in side {
                        match other.contains(e) {
                            true => put(&mut out, e.clone()),
                            false => {
                                put(
                                    &mut out,
                                    Expr::Implies(boxed(when.clone()), boxed(e.clone())),
                                );
                            }
                        }
                    }
                }
            }
            FnStmt::Match { arms, .. } => {
                for arm in arms {
                    for e in self.back(arm, after.clone(), live) {
                        put(&mut out, e);
                    }
                }
            }
            FnStmt::For {
                slot,
                from,
                to,
                invariants,
                body,
                ..
            } => {
                let walk = self.walk(*slot, from, to, body);
                let written: Vec<Expr> = (invariants.iter())
                    .filter(|i| self.alone.is_none() || self.is_at(i.site))
                    .map(|i| i.expr.without_places())
                    .collect();
                out = self.through(&walk, after, &written, live);
            }
            FnStmt::Repeat { body } | FnStmt::Try { body, .. } => {
                let sets = s.sets().into_iter().collect();
                let after: Vec<Expr> = (after.into_iter())
                    .filter(|e| !self.reads(e, &sets))
                    .collect();
                let after = match s {
                    FnStmt::Try { .. } => after,
                    _ => Vec::new(),
                };
                out = self.back(body, after, live);
            }
            FnStmt::Check { cond, .. } => {
                out = after;
                if self.alone.is_none() || self.asks_here(cond) {
                    put(&mut out, self.of_parts(&cond.without_places()));
                }
            }
            FnStmt::Fail { .. } | FnStmt::Stop => {}
            FnStmt::Write(_)
            | FnStmt::Defer(_)
            | FnStmt::Ask { .. }
            | FnStmt::Command { .. }
            | FnStmt::Act { .. }
            | FnStmt::Store { .. } => {
                if let Some((callee, args, slot)) = At::called(self.program, s) {
                    self.asked_of(callee, slot.map(Expr::Let).as_ref(), &args, &after);
                    let needs = required(callee.function(self.program));
                    for rule in needs.into_iter().filter(|_| self.alone.is_none()) {
                        put(&mut out, self.of_parts(&on(&rule, &args)));
                    }
                }
                let sets = s.sets().into_iter().collect();
                let after = after.into_iter().filter(|e| !self.reads(e, &sets));
                after.for_each(|e| put(&mut out, e));
            }
        }
        for e in s.exprs() {
            if !matches!(s, FnStmt::For { .. }) {
                self.needs(e, self.alone.is_none(), &mut out);
            }
        }
        for e in &out {
            self.asked_of_calls(e);
        }
        out
    }

    /// What the values made in `e` and the functions it calls need, outside of
    /// what it does with each item. Not `here`: only of what is at the place that is asked
    /// about.
    fn needs(&self, e: &Expr, here: bool, out: &mut Vec<Expr>) {
        let here = here || self.is_place(e);
        let of_value = |value: usize, fields: &[Expr], out: &mut Vec<Expr>| {
            for rule in &self.program.invariants {
                if !rule.refinement && rule.value == value {
                    put(out, on(&rule.expr, fields));
                }
            }
        };
        match e {
            _ if !here => {}
            Expr::Call { function, args, .. } => {
                for rule in required(&self.program.functions[*function]) {
                    put(out, self.of_parts(&on(&rule, args)));
                }
            }
            Expr::Record { value, fields, .. } => of_value(*value, fields, out),
            // All its fields: the others are those it had.
            Expr::With {
                base,
                value,
                fields: new,
                ..
            } => {
                let many = self.program.values[*value].fields.len();
                let field = |field: usize| match new.iter().find(|(k, _)| *k == field) {
                    Some((_, new)) => new.clone(),
                    None => Expr::Field {
                        of: base.clone(),
                        value: *value,
                        field,
                    },
                };
                of_value(*value, &(0..many).map(field).collect::<Vec<_>>(), out);
            }
            Expr::At { site, of } => {
                let sites = &self.function.refined.sites;
                if let Some((_, k)) = sites.iter().find(|(s, _)| s == site) {
                    let name = self.program.refinements[*k].name.clone();
                    let base = Box::new(Ty::Bool);
                    for (_, rule) in self.program.rule_chain(&Ty::Refined { name, base }) {
                        let rule = &self.program.invariants[rule].expr;
                        put(out, on(rule, std::slice::from_ref(&**of)));
                    }
                }
                if let Expr::ListAt { of, position, .. } = &**of {
                    let (of, position) = (of.without_places(), position.without_places());
                    let count = Expr::ListCount(boxed(of));
                    put(
                        out,
                        order(OrderOp::Ge, false, position.clone(), Expr::Int(0)),
                    );
                    put(out, order(OrderOp::Lt, false, position, count));
                }
            }
            _ => {}
        }
        for (part, own) in parts_of(e) {
            if own == 0 {
                self.needs(part, here, out);
            }
        }
    }

    /// Whether `e` is at the place that is asked about.
    fn is_place(&self, e: &Expr) -> bool {
        matches!(e, Expr::At { site, .. } if self.is_at(*site))
    }

    fn is_at(&self, site: usize) -> bool {
        let span = self.function.sites.get(site);
        matches!(self.alone, Some(Some(asked)) if span == Some(&asked))
    }

    /// Whether something in `e` is.
    fn asks_here(&self, e: &Expr) -> bool {
        let mut is = false;
        every_expr(e, &mut |e| is |= self.is_place(e));
        is
    }

    /// Whether `body` calls one that something is asked of.
    fn calls_a_loop(&self, body: &[FnStmt]) -> bool {
        (calls_of(self.program, body).into_iter()).any(|at| self.is_asked(at))
    }

    /// Whether something is asked of the body `at`: where it has a loop, or calls one
    /// that does, however many calls are between them.
    fn is_asked(&self, at: At) -> bool {
        if let Some(is) = self.asked.borrow().get(&at) {
            return *is;
        }
        let mut seen = HashSet::from([at]);
        let mut left = vec![at];
        let mut is = false;
        while let Some(next) = left.pop() {
            let body = &next.function(self.program).body;
            is = asked_about(body);
            if is {
                break;
            }
            let calls = calls_of(self.program, body).into_iter();
            left.extend(calls.filter(|called| seen.insert(*called)));
        }
        self.asked.borrow_mut().insert(at, is);
        is
    }

    /// Says to the functions that `e` calls what it asks of their results, also of those
    /// that are called for each item of a list, whatever is around them.
    fn asked_of_calls(&mut self, e: &Expr) {
        self.asked_inside(e);
        let mut left = vec![self.unfolded(e)];
        let mut items = 0;
        while let Some(e) = left.pop() {
            every_expr(&e, &mut |part| {
                // The item is a value of which nothing is known, a name of its own.
                if let Expr::ListAll { item, .. } | Expr::Once { item, .. } = part
                    && self.calls_asked(item)
                {
                    items += 1;
                    left.push(on_item(item, &Expr::Let(RESULT + items)));
                }
            });
            if items > 0 {
                self.asked_inside(&e);
            }
        }
    }

    /// Whether `e` calls a function that something is asked of.
    fn calls_asked(&self, e: &Expr) -> bool {
        let mut is = false;
        every_expr(e, &mut |e| {
            is = is
                || matches!(e, Expr::Call { function, .. } if self.is_asked(At::Function(*function)));
        });
        is
    }

    /// The same of the calls in `e` that read nothing which only an item of a list in
    /// `e` says.
    fn asked_inside(&mut self, e: &Expr) {
        fn within(e: &Expr, inside: usize, out: &mut Vec<Expr>) {
            if let Expr::Call { .. } = e {
                let mut read = BTreeSet::new();
                params_read(e, 0, &mut read);
                if read.first().is_none_or(|k| *k >= inside) {
                    out.push(e.map_params(&|k| k - inside));
                }
            }
            for (part, own) in parts_of(e) {
                within(part, inside + own, out);
            }
        }
        let mut calls = Vec::new();
        within(e, 0, &mut calls);
        for call in calls {
            let Expr::Call { function, args, .. } = &call else {
                unreachable!("a call");
            };
            if !self.is_asked(At::Function(*function)) || *e == call {
                continue;
            }
            self.asked_of(
                At::Function(*function),
                Some(&call),
                args,
                std::slice::from_ref(e),
            );
        }
    }

    /// Says to the body `callee`, that is given `args` and gives `result`, or changes it
    /// to that, what `asked` asks of it: each part of that which may hold on its own,
    /// without what is not known there.
    fn asked_of(&mut self, callee: At, result: Option<&Expr>, args: &[Expr], asked: &[Expr]) {
        let Some(result) = result else { return };
        if !self.is_asked(callee) {
            return;
        }
        let mut parts = Vec::new();
        asked.iter().for_each(|e| taken_apart(e, &mut parts));
        let own = Expr::Param(RESULT + args.len());
        // As it is written, and what that says.
        let said: Vec<Expr> = parts.iter().map(|e| self.unfolded(e)).collect();
        for e in said {
            if !parts.contains(&e) {
                taken_apart(&e, &mut parts);
            }
        }
        // Or what something rests on is never so, where that says nothing of it; not
        // that a test gives `false` whatever it is given.
        for e in parts.clone() {
            if let Expr::Implies(when, of) = &e
                && !matches!(**of, Expr::Implies(..))
                && **when != *result
                && with_for(of, result, &own) == **of
            {
                taken_apart(&negated(when), &mut parts);
            }
        }
        for e in parts {
            let mut of = with_for(&e, result, &own);
            if of == e {
                continue;
            }
            // What it is given is read there by its own names.
            for (k, arg) in args.iter().enumerate() {
                let written = matches!(
                    arg,
                    Expr::Int(_) | Expr::Bool(_) | Expr::Dec(_) | Expr::Text(_)
                );
                if !written && arg != result {
                    of = with_for(&of, &arg.without_places(), &Expr::Param(RESULT + k));
                }
            }
            let unknown = |e: &Expr, inside: usize| {
                let mut read = BTreeSet::new();
                params_read(e, inside, &mut read);
                read.iter().any(|k| *k < RESULT) || reads_let(e, &|_| true)
            };
            // Of an item somewhere in a list that is known: of each of its items.
            let mut found = None;
            every_expr(&of, &mut |part| {
                if let Expr::ListAt {
                    element,
                    of,
                    position,
                    ..
                } = part
                    && found.is_none()
                    && unknown(position, 0)
                    && !unknown(of, 0)
                {
                    found = Some((part.clone(), element.erased(), of.clone()));
                }
            });
            if let Some((item, element, list)) = found {
                let each = replaced(&of, 0, &mut |part, inside| {
                    if *part == moved_in(&item, inside) {
                        return Some(Expr::Param(inside));
                    }
                    match part {
                        Expr::Param(k) if *k >= inside => Some(Expr::Param(k + 1)),
                        _ => None,
                    }
                });
                of = Expr::ListAll {
                    element,
                    of: list,
                    item: boxed(each),
                };
            }
            // What is asked of a list may be so of one that is made of it.
            let params = &callee.function(self.program).params;
            let mut all = vec![of.clone()];
            for (k, (arg, param)) in args.iter().zip(params).enumerate() {
                let Ty::List(element) = param.ty.plain() else {
                    continue;
                };
                let mut lists = Vec::new();
                self.lists_in(arg, element, &mut lists);
                for (list, ty) in lists {
                    if ty.erased() == element.erased() {
                        put(&mut all, with_for(&of, &list, &Expr::Param(RESULT + k)));
                    }
                }
            }
            for of in all {
                let of = simple(&without_unknown(&of, 0, &unknown));
                if unknown(&of, 0) {
                    continue;
                }
                let of = replaced(&of, 0, &mut |part, _| match part {
                    Expr::Param(k) if *k >= RESULT => Some(Expr::Param(k - RESULT)),
                    _ => None,
                });
                let asked = (callee, of);
                if !self.of_callees.contains(&asked) {
                    self.of_callees.push(asked);
                }
            }
        }
    }

    /// `e` with what the calls in it say that work out one expression, or look for an
    /// item for which something is so.
    fn unfolded(&self, e: &Expr) -> Expr {
        simple(&self.said(e, &mut { MOST_UNFOLDED }, &|_| true))
    }

    /// `e`, where what is asked of something with fields is asked of those of its fields
    /// that it reads: the others may change.
    fn of_parts(&self, e: &Expr) -> Expr {
        fn has_fields(ty: &Ty) -> bool {
            matches!(
                ty.plain(),
                Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::ValueRef(_)
            )
        }
        let functions = &self.program.functions;
        let whole = |function: &Function| function.refined.params.iter().any(has_fields);
        simple(&self.said(e, &mut { MOST_UNFOLDED }, &|function| {
            whole(&functions[function])
        }))
    }

    /// `e` with what the calls say that are `such`, of at most `left` calls: a function
    /// may call itself.
    fn said(&self, e: &Expr, left: &mut usize, such: &dyn Fn(usize) -> bool) -> Expr {
        replaced(e, 0, &mut |part, _| {
            let Expr::Call { function, args, .. } = part else {
                return None;
            };
            if !such(*function) {
                return None;
            }
            let body = &self.program.functions[*function].body;
            let says = match body.as_slice() {
                [FnStmt::Return(value)] => value.without_places(),
                _ => looks_for(body)?,
            };
            *left = left.checked_sub(1)?;
            let args: Vec<Expr> = (args.iter())
                .map(|arg| self.said(arg, left, such))
                .collect();
            let says = on(&says, &args);
            (!larger(&says, MOST_PARTS)).then(|| self.said(&says, left, such))
        })
    }

    /// The aggregate in the slot `source` with its identity.
    fn identified(&self, source: usize, aggregate: &str, identity: &Expr) -> Expr {
        let of = self
            .program
            .aggregates
            .iter()
            .find(|a| a.name == *aggregate);
        Expr::EntityWith {
            of: boxed(Expr::Let(source)),
            entity: aggregate.to_string(),
            fields: (of.iter())
                .map(|a| (a.key, identity.without_places()))
                .collect(),
            written: Default::default(),
        }
    }

    fn walk<'a>(&self, slot: usize, from: &'a Expr, to: &'a Expr, body: &'a [FnStmt]) -> Walk<'a> {
        let mut changed = set_in(body);
        changed.insert(slot);
        // What a round gives a name once.
        let mut named: HashMap<usize, Option<Expr>> = HashMap::new();
        every_statement(body, &mut |s| {
            for k in s.sets() {
                let is = match s {
                    FnStmt::Let { value, .. } if !named.contains_key(&k) => {
                        Some(value.without_places())
                    }
                    _ => None,
                };
                named.insert(k, is);
            }
        });
        // `e`, where it is of the number of the round and of nothing else that changes.
        let by_number = |e: &Expr| {
            let mut e = e.without_places();
            for _ in 0..MOST_NAMES {
                if !reads_let(&e, &|k| k != slot && changed.contains(&k)) {
                    return reads_let(&e, &|k| k == slot).then_some(e);
                }
                e = e.substitute(&Expr::Param, &|k| match named.get(&k) {
                    Some(Some(is)) => is.clone(),
                    _ => Expr::Let(k),
                });
            }
            None
        };
        let mut walked: Vec<Walked> = Vec::new();
        every_statement(body, &mut |s| {
            for e in s.exprs() {
                every_expr(e, &mut |e| {
                    let Expr::ListAt {
                        of,
                        position,
                        element,
                        ..
                    } = e
                    else {
                        return;
                    };
                    let list = of.without_places();
                    if reads_let(&list, &|k| changed.contains(&k)) {
                        return;
                    }
                    let Some(position) = by_number(position) else {
                        return;
                    };
                    let mut read = BTreeSet::new();
                    params_read(&position, 0, &mut read);
                    // What only a reading of every item has.
                    if read.iter().any(|k| *k >= self.base) {
                        return;
                    }
                    let next = match &position {
                        Expr::Let(_) => true,
                        Expr::Arith {
                            op: ArithOp::Add | ArithOp::Sub,
                            dec: false,
                            left,
                            right,
                            ..
                        } => **left == Expr::Let(slot) && matches!(**right, Expr::Int(_)),
                        _ => false,
                    };
                    let (count, at) = match next {
                        true => (arith(ArithOp::Add, position.clone(), Expr::Int(1)), None),
                        false => {
                            let from = from.without_places();
                            let (first, round) = (Expr::Let(slot), Expr::Param(self.base));
                            let (last, round) = match from {
                                Expr::Int(0) => (first, round),
                                from => (
                                    arith(ArithOp::Sub, first, from.clone()),
                                    arith(ArithOp::Add, from, round),
                                ),
                            };
                            let at = position.substitute(&Expr::Param, &|k| match k == slot {
                                true => round.clone(),
                                false => Expr::Let(k),
                            });
                            (arith(ArithOp::Add, last, Expr::Int(1)), Some(at))
                        }
                    };
                    if !walked.iter().any(|w| w.list == list && w.at == at) {
                        walked.push(Walked {
                            list,
                            element: element.clone(),
                            position,
                            count,
                            at,
                        });
                    }
                });
            }
        });
        Walk {
            slot,
            from,
            to,
            body,
            changed,
            walked,
        }
    }

    /// What `e`, asked after the loop, is said of the rounds so far: every way.
    /// And what is asked of a list may be so of what is walked where that is made of it.
    fn so_far(&mut self, walk: &Walk<'_>, live: &Live, e: &Expr) -> (Vec<Expr>, Vec<Expr>) {
        let mut out = vec![e.clone()];
        let round = Expr::Let(walk.slot);
        let to = walk.to.without_places();
        // The list may have a name of its own, or be of something that has one, and what
        // is asked say what that is.
        let named = |list: &Expr| {
            let mut called = vec![list.clone()];
            while called.len() <= MOST_NAMES {
                let last = called.last().expect("the list");
                let is = last.substitute(&Expr::Param, &|k| match live.get(&k) {
                    Some(Some(is)) => is.clone(),
                    _ => Expr::Let(k),
                });
                if is == *last || reads_let(&is, &|k| walk.changed.contains(&k)) {
                    break;
                }
                called.push(is);
            }
            called
        };
        let mut firsts = e.clone();
        for walked in &walk.walked {
            let (list, count) = (&walked.list, &walked.count);
            let first = Expr::Param(self.first(walked.first(list, &walked.element)));
            // How many there are, of what is said of those so far, is how many
            // those are.
            for list in named(list) {
                let all = Expr::ListCount(boxed(list.clone()));
                firsts = with_for(&with_for(&firsts, &all, count), &list, &first);
            }
        }
        put(&mut out, firsts.clone());
        let mut made = Vec::new();
        for walked in &walk.walked {
            let is = named(&walked.list);
            let element = walked.element.plain().clone();
            let list = is.last().expect("the list").clone();
            let mut lists = vec![(list.clone(), element.clone())];
            self.lists_in(&list, &element, &mut lists);
            for (of, ty) in &lists {
                for (some, other) in &lists {
                    // The list itself is asked about above.
                    let itself = of == some && *of == lists[0].0;
                    let made_of = !itself && (some == of || self.is_in(some, of, ty));
                    if other.erased() != ty.erased() || !made_of {
                        continue;
                    }
                    let first = Expr::Param(self.first(walked.first(of, ty)));
                    let now = with_for(e, some, &first);
                    if now != *e {
                        put(&mut made, now);
                    }
                }
            }
        }
        // The number after the last one, too.
        let mut ends = vec![(to.clone(), round.clone())];
        if let Expr::Arith {
            op: ArithOp::Sub,
            dec: false,
            left,
            right,
            ..
        } = &to
            && **right == Expr::Int(1)
        {
            ends.push((
                (**left).clone(),
                arith(ArithOp::Add, round.clone(), Expr::Int(1)),
            ));
        }
        let now = |mut e: Expr| {
            for (from, now) in &ends {
                if !matches!(from, Expr::Int(_)) {
                    e = with_for(&e, from, now);
                }
            }
            e
        };
        put(&mut out, now(firsts));
        put(&mut out, now(e.clone()));
        for e in made.clone() {
            put(&mut made, now(e));
        }
        (out, made)
    }

    /// The lists that `e`, one of items of type `element`, is made of, with the types of
    /// their items: by calls, and in the body so far ([`made_in`]).
    fn lists_in(&self, e: &Expr, element: &Ty, out: &mut Vec<(Expr, Ty)>) {
        let mut parts = Vec::new();
        parts_of_list(self.program, e, &mut parts);
        // One that the rounds around still make is of more than they read so far.
        let being_made = |slot: &usize| self.inside.iter().any(|(_, sets)| sets.contains(slot));
        if let Expr::Let(slot) = e
            && !being_made(slot)
        {
            parts.extend(self.made.get(slot).into_iter().flatten().cloned());
        }
        for (list, ty) in parts {
            let ty = ty.unwrap_or_else(|| element.clone());
            if !out.iter().any(|(known, _)| *known == list) {
                out.push((list.clone(), ty.clone()));
                self.lists_in(&list, &ty, out);
            }
        }
    }

    /// Whether `of`, one of items of type `element`, is made of `list`.
    fn is_in(&self, list: &Expr, of: &Expr, element: &Ty) -> bool {
        let mut lists = Vec::new();
        self.lists_in(of, element, &mut lists);
        lists.iter().any(|(is, _)| is == list)
    }

    /// The numbers and lists the rounds of a loop change, with whether they are
    /// `Decimal`s, or `None` for a list: slots, and fields of what is in one.
    fn changing(&self, walk: &Walk<'_>, live: &Live) -> Vec<(Expr, Option<bool>)> {
        let mut out: Vec<(Expr, Option<bool>)> = Vec::new();
        let kind = |ty: &Ty| match ty.plain() {
            Ty::Int => Some(Some(false)),
            Ty::Decimal => Some(Some(true)),
            Ty::List(_) => Some(None),
            _ => None,
        };
        let own = |k: usize| walk.changed.contains(&k) && live.contains_key(&k);
        let mut add = |e: &Expr, ty: &Ty| {
            let e = e.without_places();
            if let Some(kind) = kind(ty)
                && !out.iter().any(|(known, _)| *known == e)
            {
                out.push((e, kind));
            }
        };
        let mut slots: Vec<usize> = walk.changed.iter().copied().filter(|k| own(*k)).collect();
        slots.sort_unstable();
        for k in slots {
            add(&Expr::Let(k), &self.function.let_types[k]);
        }
        fn root(e: &Expr) -> Option<usize> {
            match e {
                Expr::Let(k) => Some(*k),
                Expr::Field { of, .. }
                | Expr::AggregateField { of, .. }
                | Expr::EntityField { of, .. }
                | Expr::At { of, .. } => root(of),
                _ => None,
            }
        }
        every_statement(walk.body, &mut |s| {
            for e in s.exprs() {
                every_expr(e, &mut |e| {
                    let ty = match e {
                        Expr::Field { value, field, .. } => self.program.field_type(*value, *field),
                        Expr::AggregateField {
                            aggregate: name,
                            field,
                            ..
                        }
                        | Expr::EntityField {
                            entity: name,
                            field,
                            ..
                        } => (self.program.aggregates.iter().map(|a| (&a.name, &a.fields)))
                            .chain(self.program.entities.iter().map(|e| (&e.name, &e.fields)))
                            .find(|(n, _)| *n == name)
                            .map(|(_, fields)| &fields[*field].ty),
                        _ => None,
                    };
                    if let Some(ty) = ty
                        && root(e).is_some_and(own)
                    {
                        add(e, ty);
                    }
                });
            }
        });
        out
    }

    /// What is asked before a loop, where `after` is asked after it, and the
    /// guesses for it and the loops in it.
    fn through(
        &mut self,
        walk: &Walk<'p>,
        after: Vec<Expr>,
        written: &[Expr],
        live: &Live,
    ) -> Vec<Expr> {
        let mut apart = Vec::new();
        for e in after.iter().chain(written) {
            taken_apart(e, &mut apart);
        }
        let mut guesses: Vec<Expr> = Vec::new();
        let mut made = Vec::new();
        let mut abouts = Vec::new();
        let mut changes = walk.changed.clone();
        changes.remove(&walk.slot);
        for e in &apart {
            let (so_far, of_made) = self.so_far(walk, live, e);
            for e in so_far {
                self.guess(walk, &mut guesses, e);
            }
            abouts.resize(guesses.len(), e.clone());
            // Where the rounds change nothing of it, what each of them found is known
            // without.
            if self.reads(e, &changes) {
                made.extend(of_made.into_iter().map(|made| (made, e.clone())));
            }
        }
        let said = guesses.len();
        for (e, about) in made {
            self.guess(walk, &mut guesses, e);
            abouts.resize(guesses.len(), about);
        }
        let of_made = said..guesses.len();
        // What is asked holds after a round where the loops in it are asked for
        // it; what is guessed of numbers they guess of their own.
        let mut ends = guesses.clone();
        let flags = self.flags(walk, live, written);
        for e in self.by_flags(&flags, &ends) {
            self.guess(walk, &mut guesses, e);
        }
        for e in self.numbers(walk, live, &flags) {
            self.guess(walk, &mut guesses, e);
        }
        let mut inside = live.clone();
        inside.extend(
            walk.changed
                .iter()
                .filter(|k| live.contains_key(k))
                .map(|k| (*k, None)),
        );
        ends.extend(written.iter().cloned());
        let all = ends.clone();
        if let Some(kept) = self.kept.get(&walk.slot) {
            ends.retain(|e| {
                let (expr, firsts) = self.with_firsts(e);
                !(kept.iter())
                    .any(|kept| kept.expr == expr && kept.firsts == firsts && kept.items.is_none())
            });
        }
        ends.truncate(MOST_ASKED);
        self.inside.push((walk.slot, walk.changed.clone()));
        let asked = guesses.len();
        let of_each = match (walk.body.iter()).any(|s| s.blocks().into_iter().any(has_loop))
            || walk.body.iter().any(|s| matches!(s, FnStmt::For { .. }))
        {
            true => self.of_each_part(walk, &ends),
            false => {
                // A function called in a round is asked about its item, too.
                let ends = self.of_each_part(walk, &ends);
                if !ends.is_empty() && self.calls_a_loop(walk.body) {
                    self.back(walk.body, ends, &inside);
                }
                Vec::new()
            }
        };
        let mut inner = ends.clone();
        inner.extend(of_each);
        let begin = self.back(walk.body, inner, &inside);
        self.inside.pop();
        // What a round needs where it begins, the round before it is to leave.
        let next = arith(ArithOp::Add, Expr::Let(walk.slot), Expr::Int(1));
        let mut needed = Vec::new();
        for e in &begin {
            put(&mut needed, e.clone());
            let mut only = e;
            // Also where the round does not come to what needs it.
            while let Expr::Implies(_, inner) = only {
                only = inner;
                put(&mut needed, only.clone());
            }
            taken_apart(only, &mut needed);
        }
        let mut before: Vec<Expr> = (after.iter())
            .filter(|e| !self.reads(e, &walk.changed))
            .cloned()
            .collect();
        for e in needed {
            // What no round changes is so before the first.
            if !self.reads(&e, &walk.changed) {
                put(&mut before, e);
                continue;
            }
            for walked in &walk.walked {
                if let Some(e) = self.of_all_items(walk, &e, walked) {
                    put(&mut before, e);
                }
            }
            let e = self.substituted(&e, &|k| match k == walk.slot {
                true => next.clone(),
                false => Expr::Let(k),
            });
            // Where there is a next round.
            let more = order(
                OrderOp::Lt,
                false,
                Expr::Let(walk.slot),
                walk.to.without_places(),
            );
            self.guess(walk, &mut guesses, Expr::Implies(boxed(more), boxed(e)));
        }
        // Before the first round nothing is walked.
        let start = arith(ArithOp::Sub, walk.from.without_places(), Expr::Int(1));
        for e in self.walked_nothing(&all) {
            let e = self.substituted(&e, &|k| match k == walk.slot {
                true => start.clone(),
                false => Expr::Let(k),
            });
            put(&mut before, e);
        }
        let base = self.base;
        let mut guesses: Vec<Guess> = (guesses.iter().enumerate())
            .map(|(k, e)| {
                let (expr, firsts) = self.with_firsts(e);
                Guess {
                    name: format!("guess {}", k + 1),
                    expr,
                    firsts,
                    items: None,
                    from: match k {
                        _ if of_made.contains(&k) => From::Made,
                        _ if k < asked => From::Asked,
                        _ => From::Needed,
                    },
                    about: abouts.get(k).cloned(),
                    proved: false,
                }
            })
            .collect();
        if returns(walk.body) {
            for e in &self.ends {
                let mut read = BTreeSet::new();
                params_read(e, 0, &mut read);
                if read.contains(&base) {
                    guesses.push(Guess {
                        name: format!("guess {}", guesses.len() + 1),
                        expr: e.clone(),
                        firsts: Vec::new(),
                        items: None,
                        from: From::Returned,
                        about: None,
                        proved: false,
                    });
                }
            }
        }
        guesses.extend(self.keeps_items(walk, live));
        self.found.push((walk.slot, guesses));
        before
    }

    /// That a list the rounds build has the items they walked, in some order, and maybe
    /// one more or one less: what is appended beside them, or what one of them is
    /// compared with, where a test the rounds set says so.
    fn keeps_items(&self, walk: &Walk<'_>, live: &Live) -> Vec<Guess> {
        let own = |k: &usize| walk.changed.contains(k) && live.contains_key(k);
        let mut slots: Vec<usize> = walk.changed.iter().copied().filter(own).collect();
        slots.sort_unstable();
        let ty = |k: usize| self.function.let_types[k].plain();
        let built = |k: &&usize| matches!(ty(**k), Ty::List(_));
        let mut out: Vec<Guess> = Vec::new();
        for list in slots.iter().filter(built) {
            let Ty::List(element) = ty(*list) else {
                unreachable!("a list");
            };
            for walked in &walk.walked {
                let of = &walked.list;
                if walked.element.erased() != element.erased() {
                    continue;
                }
                let mut beside: Vec<(Expr, bool)> = Vec::new();
                every_statement(walk.body, &mut |s| {
                    for e in s.exprs() {
                        every_expr(e, &mut |e| self.beside(walk, of, element, e, &mut beside));
                    }
                });
                beside.truncate(MOST_BESIDE);
                let mut more = vec![Vec::new()];
                let flags = slots.iter().filter(|k| matches!(ty(**k), Ty::Bool));
                for flag in flags.take(MOST_BESIDE) {
                    for (item, less) in &beside {
                        for when in [Expr::Let(*flag), Expr::Not(boxed(Expr::Let(*flag)))] {
                            more.push(vec![More {
                                when,
                                item: item.clone(),
                                less: *less,
                            }]);
                        }
                    }
                }
                let all = more.iter().map(|more| (more, false));
                let some = more.iter().map(|more| (more, true));
                out.extend(all.chain(some).map(|(more, some)| Guess {
                    name: if some { "some items" } else { "same items" }.to_string(),
                    expr: Expr::Bool(true),
                    firsts: vec![walked.first(of, element)],
                    items: Some(SameItems {
                        list: Expr::Let(*list),
                        element: (**element).clone(),
                        more: more.clone(),
                        some,
                    }),
                    from: From::Asked,
                    about: None,
                    proved: false,
                }));
            }
        }
        out
    }

    /// An item that no round changes and that `e` appends, or compares with one of
    /// `of`.
    fn beside(
        &self,
        walk: &Walk<'_>,
        of: &Expr,
        element: &Ty,
        e: &Expr,
        out: &mut Vec<(Expr, bool)>,
    ) {
        let mut add = |item: &Expr, less: bool| {
            let item = item.without_places();
            let mut read = BTreeSet::new();
            params_read(&item, 0, &mut read);
            if !self.reads(&item, &walk.changed)
                && read.iter().all(|k| *k < self.base)
                && !out.contains(&(item.clone(), less))
            {
                out.push((item, less));
            }
        };
        match e {
            Expr::ListAppend { item, .. } => add(item, false),
            Expr::Equal { ty, left, right } if ty.erased() == element.erased() => {
                for (one, other) in [(left, right), (right, left)] {
                    if matches!(&one.without_places(), Expr::ListAt { of: list, .. } if **list == *of)
                    {
                        add(other, true);
                    }
                }
            }
            _ => {}
        }
    }

    /// `e` as a guess says it: with only the firsts that it reads.
    fn with_firsts(&self, e: &Expr) -> (Expr, Vec<First>) {
        let base = self.base;
        let mut read = BTreeSet::new();
        params_read(e, 0, &mut read);
        let firsts: Vec<usize> = read.into_iter().filter(|k| *k >= base).collect();
        let place = |k: usize| firsts.iter().position(|f| *f == k).map(|p| base + p);
        (
            e.map_params(&|k| place(k).unwrap_or(k)),
            (firsts.iter())
                .map(|k| self.firsts[k - base].clone())
                .collect(),
        )
    }

    /// What `ends` say of the items walked so far, said of those before the last
    /// one and of the last one alone: a loop in a round is about that one.
    fn of_each_part(&mut self, walk: &Walk<'_>, ends: &[Expr]) -> Vec<Expr> {
        let mut out = Vec::new();
        for e in ends {
            let mut read = BTreeSet::new();
            params_read(e, 0, &mut read);
            let base = self.base;
            for k in read.into_iter().filter(|k| *k >= base) {
                let mut first = self.firsts[k - self.base].clone();
                let read = (walk.walked.iter()).find(|walked| {
                    walked.list == first.of && walked.count == first.count && walked.at == first.at
                });
                let Some(Walked {
                    element, position, ..
                }) = read
                else {
                    continue;
                };
                let of = first.of.clone();
                first.count = arith(ArithOp::Sub, first.count, Expr::Int(1));
                let last = Expr::List {
                    element: element.clone(),
                    items: vec![Expr::ListAt {
                        element: element.clone(),
                        of: boxed(of),
                        position: boxed(position.clone()),
                        written: Default::default(),
                    }],
                    written: Default::default(),
                };
                let before = Expr::Param(self.first(first));
                // A number that a call gives of all may be that of the ones before and
                // that of the last one together, as a sum is; also of a list with those
                // in it, as what a loop around this one walks so far.
                let together = replaced(e, 0, &mut |part, inside| {
                    let all = Expr::Param(k + inside);
                    let number = match part {
                        Expr::ListCount(of) => **of == all,
                        Expr::Call { function, args, .. } => {
                            let gives = self.program.functions[*function].result.plain();
                            matches!(gives, Ty::Int | Ty::Decimal)
                                && args
                                    .iter()
                                    .any(|arg| with_for(arg, &all, &Expr::Int(0)) != *arg)
                        }
                        _ => false,
                    };
                    let of = |some: &Expr| with_for(part, &all, &moved_in(some, inside));
                    number.then(|| Expr::Arith {
                        op: ArithOp::Add,
                        dec: self.is_decimal(part),
                        left: boxed(of(&before)),
                        right: boxed(of(&last)),
                        written: Default::default(),
                    })
                });
                put(&mut out, together);
                for part in [&before, &last] {
                    put(&mut out, with_for(e, &Expr::Param(k), part));
                }
            }
        }
        out
    }

    fn is_decimal(&self, number: &Expr) -> bool {
        matches!(number, Expr::Call { function, .. }
            if *self.program.functions[*function].result.plain() == Ty::Decimal)
    }

    /// Those of `guesses` that say nothing of what is walked so far.
    fn walked_nothing(&self, guesses: &[Expr]) -> Vec<Expr> {
        let base = self.base;
        let walks = |e: &Expr| {
            let mut read = BTreeSet::new();
            params_read(e, 0, &mut read);
            read.into_iter().any(|k| k >= base)
        };
        guesses.iter().filter(|e| !walks(e)).cloned().collect()
    }

    /// Adds `e` to `guesses`, if it may say something of the rounds: it reads
    /// what they change, or what they have walked.
    fn guess(&self, walk: &Walk<'_>, guesses: &mut Vec<Expr>, e: Expr) {
        let e = simple(&e);
        let mut changed = walk.changed.clone();
        changed.remove(&walk.slot);
        // What only a round has is not there after it.
        let mut read = BTreeSet::new();
        params_read(&e, 0, &mut read);
        let walks = (read
            .iter()
            .filter_map(|k| self.firsts.get(k.checked_sub(self.base)?)))
        .any(|first| reads_let(&first.count, &|k| k == walk.slot));
        if (walks || self.reads(&e, &changed))
            && !matches!(e, Expr::Bool(_))
            && guesses.len() < MOST
            && !guesses.contains(&e)
        {
            guesses.push(e);
        }
    }

    /// `e`, which a round needs of the next item of `list`, said of all of them:
    /// where it reads nothing else that a round changes.
    fn of_all_items(&self, walk: &Walk<'_>, e: &Expr, walked: &Walked) -> Option<Expr> {
        let Walked {
            list,
            position,
            element,
            ..
        } = walked;
        let marker = RESULT;
        let of = replaced(e, 0, &mut |part, inside| match part {
            Expr::ListAt {
                of, position: at, ..
            } if **of == moved_in(list, inside) && **at == moved_in(position, inside) => {
                Some(Expr::Param(marker + inside))
            }
            _ => None,
        });
        if of == *e || self.reads(&of, &walk.changed) {
            return None;
        }
        let item = of.map_params(&|k| match k == marker {
            true => 0,
            false => k + 1,
        });
        Some(Expr::ListAll {
            element: element.erased(),
            of: boxed(list.clone()),
            item: boxed(item),
        })
    }

    /// The tests that the rounds set (`gone` in a loop that leaves out the first `d` it
    /// finds). Not one that a written rule of the loop reads: that says what it stands
    /// for.
    fn flags(&self, walk: &Walk<'_>, live: &Live, written: &[Expr]) -> Vec<Expr> {
        let said = |flag: usize| written.iter().any(|e| reads_let(e, &|k| k == flag));
        let mut flags: Vec<usize> = (walk.changed.iter().copied())
            .filter(|k| live.contains_key(k) && !said(*k))
            .filter(|k| matches!(self.function.let_types[*k].plain(), Ty::Bool))
            .collect();
        flags.sort_unstable();
        flags.truncate(MOST_BESIDE);
        flags.into_iter().map(Expr::Let).collect()
    }

    /// Of what is asked to be one of several things: which of them it is, by the tests
    /// that the rounds set. Not of what says that of them already.
    fn by_flags(&self, flags: &[Expr], asked: &[Expr]) -> Vec<Expr> {
        let mut out = Vec::new();
        let is_flag = |k: usize| flags.contains(&Expr::Let(k));
        for e in asked.iter().filter(|e| !reads_let(e, &is_flag)) {
            let mut all = Vec::new();
            ways(e, &mut all);
            if all.len() < 2 {
                continue;
            }
            for flag in flags {
                for is in &all {
                    for when in [flag.clone(), negated(flag)] {
                        out.push(Expr::Implies(boxed(when), boxed(is.clone())));
                    }
                }
            }
        }
        out
    }

    /// Guesses about the numbers the rounds change and how many items the lists
    /// have: against what they were, how many rounds there were, and each other.
    fn numbers(&self, walk: &Walk<'_>, live: &Live, flags: &[Expr]) -> Vec<Expr> {
        let mut out = Vec::new();
        let slot = Expr::Let(walk.slot);
        // How many rounds there were.
        let rounds = match walk.from.without_places() {
            Expr::Int(from) => arith(ArithOp::Add, slot, Expr::Int(1 - from)),
            from => arith(ArithOp::Add, arith(ArithOp::Sub, slot, from), Expr::Int(1)),
        };
        let at_start = |e: &Expr| -> Option<Expr> {
            let Expr::Let(k) = e else { return None };
            let start = live.get(k)?.clone()?;
            (!reads_let(&start, &|k| walk.changed.contains(&k))).then_some(start)
        };
        let places = self.changing(walk, live);
        let whole: Vec<Expr> = (places.iter())
            .filter_map(|(e, kind)| match kind {
                Some(true) => None,
                Some(false) => Some(e.clone()),
                None => Some(Expr::ListCount(boxed(e.clone()))),
            })
            .take(MOST_NUMBERS)
            .collect();
        let steps = steps_of(walk.body);
        let by_flags = numbers_by(flags);
        // `e` changes by at most a step in each round, or by one in every round, or in
        // every one but those that set a test.
        let by_steps = |out: &mut Vec<Expr>, e: &Expr, start: &Expr, down: bool| {
            for step in &steps {
                let all = match step {
                    1 => rounds.clone(),
                    step => Expr::Arith {
                        op: ArithOp::Mul,
                        dec: false,
                        left: boxed(Expr::Int(*step)),
                        right: boxed(rounds.clone()),
                        written: Default::default(),
                    },
                };
                for (op, bound) in [(ArithOp::Add, OrderOp::Le), (ArithOp::Sub, OrderOp::Ge)] {
                    if op == ArithOp::Sub && !down {
                        continue;
                    }
                    let end = arith(op, start.clone(), all.clone());
                    out.push(Expr::Equal {
                        ty: Ty::Int,
                        left: boxed(e.clone()),
                        right: boxed(end.clone()),
                    });
                    for by in &by_flags {
                        let left = by.iter().fold(end.clone(), |end, (op, flag)| {
                            arith(
                                *op,
                                end,
                                Expr::Choose {
                                    cond: boxed(flag.clone()),
                                    then: boxed(Expr::Int(*step)),
                                    otherwise: boxed(Expr::Int(0)),
                                },
                            )
                        });
                        out.push(Expr::Equal {
                            ty: Ty::Int,
                            left: boxed(e.clone()),
                            right: boxed(left),
                        });
                    }
                    out.push(order(bound, false, e.clone(), end));
                }
            }
        };
        for (e, kind) in &places {
            let start = at_start(e);
            let Some(dec) = *kind else {
                let count = Expr::ListCount(boxed(e.clone()));
                let start = match start {
                    Some(Expr::List { items, .. }) => {
                        Expr::Int(i64::try_from(items.len()).unwrap_or(0))
                    }
                    Some(start) => Expr::ListCount(boxed(start)),
                    None => Expr::Int(0),
                };
                by_steps(&mut out, &count, &start, false);
                out.push(order(OrderOp::Ge, false, count, start));
                continue;
            };
            let zero = match dec {
                true => Expr::Dec("0".to_string()),
                false => Expr::Int(0),
            };
            out.push(order(OrderOp::Ge, dec, e.clone(), zero));
            if let Some(start) = &start {
                for op in [OrderOp::Ge, OrderOp::Le] {
                    out.push(order(op, dec, e.clone(), start.clone()));
                }
            }
            if !dec {
                let start = start.unwrap_or(Expr::Int(0));
                by_steps(&mut out, e, &start, true);
            }
        }
        for a in &whole {
            for b in &whole {
                if a != b {
                    out.push(order(OrderOp::Le, false, a.clone(), b.clone()));
                }
            }
        }
        out
    }
}

/// By how much a round may change a number: 1, and the first numbers written in
/// `body`.
fn steps_of(body: &[FnStmt]) -> Vec<i64> {
    let mut out = vec![1];
    every_statement(body, &mut |s| {
        for e in s.exprs() {
            every_expr(e, &mut |e| {
                if let Expr::Int(k) = e
                    && (2..=1000).contains(k)
                    && out.len() < MOST_STEP_SIZES
                    && !out.contains(k)
                {
                    out.push(*k);
                }
            });
        }
    });
    out
}

/// What is asked at the end of a body that does not end with a `return`: of an
/// action its rules, on what it changed (slot 0).
fn ends_of_actions(at: At, ends: &[Expr], base: usize) -> Vec<Expr> {
    match at {
        At::Action(..) => (ends.iter())
            .map(|e| {
                e.substitute(
                    &|k| match k == base {
                        true => Expr::Let(0),
                        false => Expr::Param(k),
                    },
                    &Expr::Let,
                )
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// Leaves out the guesses about the loops of `at` that some run shows are wrong.
pub(super) fn leave_out_wrong(program: &mut Proving<'_>, at: At) {
    let function = at.function(program.program);
    let of = place_in_memory(function);
    let mut wrong: HashMap<usize, Vec<bool>> = HashMap::new();
    let mut guesses = Vec::new();
    for ((_, slot), kept) in program.kept.iter().filter(|((f, _), _)| *f == of) {
        let of_rounds = kept.iter().filter(|guess| !guess.of_returned());
        guesses.extend(of_rounds.map(|guess| {
            decided::tried::Guessed {
                slot: *slot,
                holds: &guess.expr,
                firsts: (guess.firsts.iter())
                    .map(|f| (&f.of, &f.count, f.at.as_ref()))
                    .collect(),
                items: guess.items.as_ref(),
            }
        }));
    }
    for (guess, is) in (guesses.iter()).zip(decided::tried::wrong(program, function, &guesses)) {
        wrong.entry(guess.slot).or_default().push(is);
    }
    for (slot, wrong) in wrong {
        let mut wrong = wrong.into_iter();
        let kept = program.kept.get_mut(&(of, slot)).expect("one with guesses");
        kept.retain(|guess| guess.of_returned() || !wrong.next().expect("one for each"));
    }
}

/// Of the guesses for the loops of each body of `asked`, those that are proved
/// to be kept, with what the rounds of the loops of `program` keep already, and
/// what was proved.
fn keep_proved(program: &Proving<'_>, asked: Vec<(At, OfBody)>) -> (Rounds, Vec<certify::Proved>) {
    let found: Vec<_> = (asked.iter())
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    let jobs: Vec<Run<'_>> = (asked.iter().zip(&found))
        .map(|((at, (loops, asked)), found)| -> Run<'_> {
            Box::new(move |_| {
                let mut now = program.with(program.kept.clone());
                let function = place_in_memory(at.function(program));
                let mut tries = Tries::default();
                let add = |now: &mut Proving<'_>, loops: &OfLoops, stage: Stage| {
                    for (slot, guesses) in loops {
                        let kept = now.kept.entry((function, *slot)).or_default();
                        kept.iter_mut().for_each(|kept| kept.proved = true);
                        let said: Vec<Expr> = (kept.iter())
                            .filter_map(|kept| kept.about.clone())
                            .collect();
                        let said = |guess: &Guess| {
                            (guess.about.as_ref()).is_some_and(|about| said.contains(about))
                        };
                        for guess in guesses {
                            let known = |k: &Guess| k.says(guess);
                            // Some of the items is said already where it is all of them.
                            let only_some = (guess.items.as_ref()).is_some_and(|some| {
                                let all = |k: &Guess| {
                                    (k.items.as_ref()).is_some_and(|i| {
                                        !i.some
                                            && i.list == some.list
                                            && (i.more.is_empty() || i.more == some.more)
                                    })
                                };
                                some.some && !kept.iter().any(all)
                            });
                            let items = guess.items.as_ref().map(|i| i.some);
                            let now = match stage {
                                Stage::Items => items == Some(false),
                                Stage::Some => only_some,
                                Stage::Asked => {
                                    items.is_none()
                                        && !matches!(guess.from, From::Made | From::Needed)
                                }
                                Stage::Made => guess.from == From::Made && !said(guess),
                                Stage::Needed => {
                                    (items != Some(true) || only_some)
                                        && (guess.from != From::Made || !said(guess))
                                }
                            };
                            if now && !kept.iter().any(known) {
                                kept.push(guess.clone());
                            }
                        }
                    }
                };
                let mut settled = false;
                let stages = [
                    Stage::Items,
                    Stage::Some,
                    Stage::Asked,
                    Stage::Made,
                    Stage::Needed,
                ];
                for stage in stages {
                    let all = |now: &Proving<'_>| {
                        (loops.iter())
                            .filter_map(|(slot, _)| now.kept.get(&(function, *slot)))
                            .map(Vec::len)
                            .sum::<usize>()
                    };
                    let before = all(&now);
                    match stage {
                        Stage::Items | Stage::Some | Stage::Asked | Stage::Made => {
                            add(&mut now, loops, stage);
                        }
                        Stage::Needed if settled => break,
                        Stage::Needed => {
                            let mut more = Guesser::new(program, at.function(program));
                            more.kept = (loops.iter())
                                .map(|(slot, _)| (*slot, now.kept[&(function, *slot)].clone()))
                                .collect();
                            more.whole(*at, asked.clone());
                            add(&mut now, &more.found, stage);
                        }
                    }
                    let added = match stage {
                        Stage::Items | Stage::Some => all(&now) > 0,
                        Stage::Made => all(&now) > before,
                        Stage::Asked | Stage::Needed => true,
                    };
                    if !added {
                        continue;
                    }
                    leave_out_wrong(&mut now, *at);
                    let guessed = all(&now);
                    while let Some(fewer) = drop_unkept(&now, *at, &mut tries) {
                        now = now.with(fewer);
                    }
                    let needs = |(_, guesses): &(usize, Vec<Guess>)| {
                        guesses.iter().any(|guess| guess.from == From::Needed)
                    };
                    settled = all(&now) == guessed && (settled || stage == Stage::Asked)
                        || !loops.iter().any(needs);
                }
                now.kept.retain(|(of, _), _| *of == function);
                *found.lock().expect("no proof panicked") = Some(now.kept);
            })
        })
        .collect();
    let outcomes = in_parallel(&jobs.iter().collect::<Vec<_>>(), &|| {});
    drop(jobs);
    let mut kept = program.kept.clone();
    for found in found {
        let found = found.into_inner().expect("no proof panicked");
        kept.extend(found.expect("every proof ran"));
    }
    let proved = outcomes.into_iter().flat_map(|outcome| outcome.proved);
    (kept, proved.collect())
}

/// What the rounds keep of the loops of actions that call actions (SPEC.md
/// §7.13.5): of the invariants of the aggregate those that are proved to be
/// kept. With what was proved.
pub(super) fn with_kept_rounds(program: Proving<'_>) -> (Proving<'_>, Vec<certify::Proved>) {
    let mut asked = Vec::new();
    for at in At::all(program.program) {
        let function = at.function(program.program);
        let mut loops = Vec::new();
        every_statement(&function.body, &mut |s| {
            if let FnStmt::For { slot, keeps, .. } = s
                && !keeps.is_empty()
            {
                let guesses = keeps.iter().map(|rule| Guess {
                    name: rule.name.clone(),
                    expr: rule.expr.clone(),
                    firsts: Vec::new(),
                    items: None,
                    from: From::Written,
                    about: None,
                    proved: false,
                });
                loops.push((*slot, guesses.collect()));
            }
        });
        if !loops.is_empty() {
            asked.push((at, (loops, Vec::new())));
        }
    }
    if asked.is_empty() {
        return (program, Vec::new());
    }
    let (kept, proved) = keep_proved(&program, asked);
    (program.with(kept), proved)
}

/// How many steps the solver may take for the guesses of one body.
const MOST_STEPS: u64 = BUDGET as u64;

/// The proofs of guesses that were looked for.
#[derive(Default)]
struct Tries {
    /// Whether what a script asks was proved: leaving out a guess that a proof
    /// does not read leaves the script as it was.
    known: HashMap<u64, Option<u32>>,
    steps: u64,
}

impl Tries {
    /// The proof of what `script` asks. Few tries with few steps each: most guesses
    /// are wrong.
    fn proved(&mut self, unit: &Unit<'_>, script: String) -> Option<(u32, String)> {
        // Reading a long one takes time too, of which the solver counts nothing.
        self.steps += (script.len() / 25) as u64;
        let sums = &unit.sums;
        let nearest = near::nearest(&script);
        let scripts = [
            (nearest.clone(), Models::None),
            (sums.with_near_firsts(&script, false), Models::None),
            (sums.with_near_firsts(&script, true), Models::None),
            (sums.with_firsts_only(&script), Models::None),
            (nearest, Models::Few),
            (Some(script), Models::Few),
        ];
        for (script, models) in scripts {
            let Some(script) = script else { continue };
            let script = grounded(&script).unwrap_or(script);
            let mut hasher = DefaultHasher::new();
            (&script, models == Models::None).hash(&mut hasher);
            let key = hasher.finish();
            let found = match self.known.get(&key) {
                Some(found) => *found,
                None if self.steps > MOST_STEPS => return None,
                None => {
                    let (found, used) = solved_in(&script, BUDGET / 50, models);
                    self.steps += u64::from(used);
                    let found = matches!(found, Direct::Proved(_)).then_some(used);
                    self.known.insert(key, found);
                    found
                }
            };
            if let Some(used) = found {
                return Some((used, script));
            }
        }
        None
    }
}

/// What the rounds of the loops of `at` keep without the guesses that are not
/// proved to be kept when all that are left are; `None` where all are.
fn drop_unkept(program: &Proving<'_>, at: At, tries: &mut Tries) -> Option<Rounds> {
    let settled = Settled::default();
    let subject = at.subject(program);
    let (mut unit, mut env, assumed) = begun(Constants::Read, program, &subject, &settled);
    let assumed = unit.requires(&env, &subject, assumed);
    unit.keeping = Some(Vec::new());
    unit.body(&mut env, &subject);
    if let (false, Some(span)) = (unit.compares_none(), subject.sites.first()) {
        unit.settle_merges(&|from| assumed.at(from), subject.path, *span);
    }
    let function = place_in_memory(at.function(program));
    let guess = |slot: usize, k: usize| &program.kept[&(function, slot)][k];
    // What is asked nowhere is not proved.
    let asked = unit.keeping.take().expect("looked for");
    let known: BTreeSet<(usize, usize)> = asked.iter().map(|(slot, k, _)| (*slot, *k)).collect();
    // Nor is what helps nothing: a proof is tried again where something is kept.
    let needless = |slot: usize, k: usize| {
        (guess(slot, k).items.as_ref()).is_some_and(|items| {
            items.some
                && matches!(items.list, Expr::Let(list) if unit.needless.contains(&(function, list)))
        })
    };
    let mut unkept: BTreeSet<(usize, usize)> = (program.kept.iter())
        .filter(|((of, _), _)| *of == function)
        .flat_map(|((_, slot), guesses)| (0..guesses.len()).map(|k| (*slot, k)))
        .filter(|(slot, k)| !known.contains(&(*slot, *k)) || needless(*slot, *k))
        .collect();
    // The long ones go before anything is asked: what is taken to hold is in every
    // question.
    let long: Vec<_> = (asked.iter())
        .filter(|(slot, k, index)| {
            guess(*slot, *k).from != From::Written && unit.obligations[*index].term.len() > LONGEST
        })
        .map(|(slot, k, _)| (*slot, *k))
        .collect();
    let asked = if long.is_empty() { asked } else { Vec::new() };
    unkept.extend(long);
    let mut proofs = Vec::new();
    for (slot, k, index) in asked {
        if unkept.contains(&(slot, k)) || guess(slot, k).proved {
            continue;
        }
        if guess(slot, k).from != From::Written && tries.steps > MOST_STEPS {
            unkept.insert((slot, k));
            continue;
        }
        let obligation = &unit.obligations[index];
        let script = unit.script(index, assumed.at(index), obligation);
        let proof = match guess(slot, k).from {
            From::Written => match solve_lemma(&script, &unit.sums) {
                Answer::Proved(used, proved) => Some((used, proved.unwrap_or(script))),
                _ => unit.prove_focused(&script),
            },
            From::Asked | From::Made | From::Needed | From::Returned => tries.proved(&unit, script),
        };
        match proof {
            Some((used, script)) if !fragile(used) => proofs.push((obligation, script)),
            _ => {
                unkept.insert((slot, k));
            }
        }
    }
    if unkept.is_empty() {
        for (obligation, script) in proofs {
            let (Goal::Loop { name, .. }, Some(span)) = (&obligation.goal, subject.sites.first())
            else {
                continue;
            };
            let what = format!("the invariant `{name}` in the rounds of a loop");
            certify::record(subject.path, *span, &what, None, &script);
        }
        return None;
    }
    let mut kept = program.kept.clone();
    for ((of, slot), guesses) in &mut kept {
        if *of == function {
            let mut k = 0..;
            guesses.retain(|_| !unkept.contains(&(*slot, k.next().expect("endless"))));
        }
    }
    Some(kept)
}
