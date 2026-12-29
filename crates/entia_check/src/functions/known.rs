//! What is known of a place where a line is (SPEC.md §7.61.3): which of the
//! few it can be are left. Tests, moves and what a place is set to tell it; it
//! holds until the place is changed. Every body and every rule reads its places
//! through it.

use super::Expr;
use std::collections::HashMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};

/// A place, as the run form reads it, and which of its few it can still be,
/// by their numbers: of an option 0 is `none` and 1 what it holds, of a
/// choice its cases, of a dimension (an [`Expr::EntityState`]) its states,
/// of what `try` gave (the slot of its tag) its cases.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Fact {
    pub(super) of: Expr,
    pub(super) left: Vec<usize>,
    /// Those left by what was asked alone, without what the place was set to:
    /// `None` when nothing was asked. An expression is read by these first
    /// ([`Known::asked`]).
    asked: Option<Vec<usize>>,
}

impl Fact {
    /// A test or a move told it.
    pub(super) fn told(of: Expr, left: Vec<usize>) -> Fact {
        let asked = Some(left.clone());
        Fact { of, left, asked }
    }

    /// It was set to number `one`.
    pub(super) fn set(of: Expr, left: Vec<usize>) -> Fact {
        Fact {
            of,
            left,
            asked: None,
        }
    }

    /// What it says is told by what the place was set to alone.
    pub(super) fn set_only(&mut self) {
        self.asked = None;
    }
}

pub(super) type Facts = Vec<Fact>;

/// What a condition says where it is true, and where it is false.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Said {
    pub(super) yes: Facts,
    pub(super) no: Facts,
}

#[derive(Debug, Clone, Default, PartialEq)]
struct Here {
    facts: Facts,
    /// The conditions kept in a `let`, and what each says.
    kept: Vec<(Expr, Said)>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct Known {
    here: Here,
    /// In a called action: what is known around each call of it, less what
    /// it changed. It is not known in it.
    around: Vec<Here>,
    /// No run comes here: a test says that a place is not what it was set to.
    never: bool,
    /// Where this is only what was asked ([`Known::asked`]): all that is known.
    all: Option<Box<Known>>,
}

/// A step from an aggregate or entity to a part of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Step {
    Field(usize),
    /// A state dimension, or a field of the state it is in.
    Dimension(usize),
    /// An entity of a list.
    Item,
    /// Any other part, or something worked out from it.
    Part,
}

/// How much is known at most of a copy of a value, but for what is up to
/// [`STEPS_COPIED`] steps deep in it. Where nothing is shared, each is written
/// somewhere; but a value with another in it twice, and that one with a third in it
/// twice, has twice as many for each.
const MOST_COPIED: usize = 1000;

/// How many steps into a copy ([`is_step`]) all is known of it.
const STEPS_COPIED: usize = 3;

/// The part that `e` is read of, where it is a part.
fn part_of(e: &Expr) -> Option<&Expr> {
    match e {
        Expr::Field { of, .. }
        | Expr::AggregateField { of, .. }
        | Expr::EntityField { of, .. }
        | Expr::StateField { of, .. }
        | Expr::EntityState { of, .. }
        | Expr::Held(of)
        | Expr::CaseOf { of, .. } => Some(of),
        _ => None,
    }
}

/// What `e` is read of, where it is a part or an item of a list.
fn inside(e: &Expr) -> Option<&Expr> {
    match e {
        // A field of a state is read as an option where not each state has it.
        Expr::ListAt { of, .. } | Expr::Some(of) => Some(of),
        e => part_of(e),
    }
}

/// `place`, what it is inside, and so on.
fn around(place: &Expr) -> impl Iterator<Item = &Expr> {
    std::iter::successors(Some(place), |e| inside(e))
}

/// Whether `e` goes a step into a value: a field, whatever has it, or an item.
fn is_step(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Field { .. }
            | Expr::AggregateField { .. }
            | Expr::EntityField { .. }
            | Expr::StateField { .. }
            | Expr::ListAt { .. }
    )
}

/// `of`, which reads a part of `from`, as it is read of `to`; `Err` where that is not
/// to be seen from the parts alone.
fn moved(of: &Expr, from: &Expr, to: &Expr) -> Result<Option<Expr>, ()> {
    let mut steps = 0;
    for e in around(of) {
        match e {
            e if e == from => {
                let mut out = of.clone();
                let mut place = &mut out;
                for _ in 0..steps {
                    place = place.children_mut().swap_remove(0);
                }
                place.clone_from(to);
                return Ok(Some(out));
            }
            // The position may read it too.
            Expr::ListAt { position, .. } if !matches!(**position, Expr::Int(_)) => break,
            Expr::Param(_) | Expr::Let(_) => return Ok(None),
            _ => steps += 1,
        }
    }
    Err(())
}

/// Of `facts` those of the parts that are least deep.
fn nearest(mut facts: Facts) -> Facts {
    if facts.len() > MOST_COPIED {
        let depth = |f: &Fact| {
            let steps = around(&f.of).filter(|e| is_step(e)).count();
            (steps, around(&f.of).count())
        };
        facts.sort_by_cached_key(depth);
        let near = facts.partition_point(|f| depth(f).0 <= STEPS_COPIED);
        facts.truncate(near.max(MOST_COPIED));
    }
    facts
}

/// Facts by their places: there may be hundreds, whose places are long and alike.
struct ByPlace(HashMap<u64, Vec<usize>>);

impl ByPlace {
    fn of(facts: &[Fact]) -> Self {
        let mut found = ByPlace(HashMap::new());
        for (k, fact) in facts.iter().enumerate() {
            found.put(&fact.of, k);
        }
        found
    }

    /// A number that is the same for the same place.
    fn key(place: &Expr) -> u64 {
        fn put(place: &Expr, hasher: &mut DefaultHasher) {
            for e in around(place) {
                std::mem::discriminant(e).hash(hasher);
                match e {
                    Expr::Param(k) | Expr::Let(k) => k.hash(hasher),
                    Expr::Int(k) => k.hash(hasher),
                    Expr::Field { field, .. }
                    | Expr::AggregateField { field, .. }
                    | Expr::EntityField { field, .. } => field.hash(hasher),
                    Expr::EntityState { dim, .. } => dim.hash(hasher),
                    Expr::StateField {
                        dim, state, index, ..
                    } => (dim, state, index).hash(hasher),
                    Expr::CaseOf { case, .. } => case.hash(hasher),
                    Expr::ListAt { position, .. } => put(position, hasher),
                    e if inside(e).is_none() => {
                        e.children().into_iter().for_each(|e| put(e, hasher));
                    }
                    _ => {}
                }
            }
        }
        let mut hasher = DefaultHasher::new();
        put(place, &mut hasher);
        hasher.finish()
    }

    fn put(&mut self, place: &Expr, k: usize) {
        self.0.entry(Self::key(place)).or_default().push(k);
    }

    /// Where the one of `place` is in `facts`.
    fn find(&self, facts: &[Fact], place: &Expr) -> Option<usize> {
        let alike = self.0.get(&Self::key(place))?;
        alike.iter().copied().find(|k| facts[*k].of == *place)
    }
}

/// What is true where both are.
fn both(mut a: Facts, b: &[Fact]) -> Facts {
    if b.is_empty() {
        return a;
    }
    let mut places = ByPlace::of(&a);
    for fact in b {
        match places.find(&a, &fact.of).map(|k| &mut a[k]) {
            Some(known) => {
                known.left.retain(|k| fact.left.contains(k));
                match (&mut known.asked, &fact.asked) {
                    (Some(a), Some(b)) => a.retain(|k| b.contains(k)),
                    (a @ None, b) => a.clone_from(b),
                    (Some(_), None) => {}
                }
                // No run comes to where a test says that it is not what it
                // was set to: there it reads as the test says.
                if known.left.is_empty()
                    && let Some(asked) = &known.asked
                {
                    known.left.clone_from(asked);
                }
            }
            None => {
                places.put(&fact.of, a.len());
                a.push(fact.clone());
            }
        }
    }
    a
}

/// What is true where either is.
pub(super) fn either(a: &[Fact], b: &[Fact]) -> Facts {
    let places = ByPlace::of(b);
    a.iter()
        .filter_map(|fact| {
            let other = &b[places.find(b, &fact.of)?];
            let or = |a: &[usize], b: &[usize]| {
                let mut left = a.to_vec();
                left.extend(b.iter().filter(|k| !a.contains(k)));
                left.sort_unstable();
                left
            };
            Some(Fact {
                of: fact.of.clone(),
                left: or(&fact.left, &other.left),
                asked: (fact.asked.as_ref().zip(other.asked.as_ref())).map(|(a, b)| or(a, b)),
            })
        })
        .collect()
}

/// `facts`, which are true where a run comes, beside `never`, where none does:
/// what was asked is what was asked in both.
fn beside(facts: &mut Facts, never: &[Fact]) {
    let places = ByPlace::of(never);
    for fact in facts {
        let other = places.find(never, &fact.of).map(|k| &never[k]);
        let other = other.and_then(|f| f.asked.as_ref());
        fact.asked = (fact.asked.take().zip(other)).map(|(mut a, b)| {
            a.extend(
                b.iter()
                    .filter(|k| !a.contains(k))
                    .copied()
                    .collect::<Vec<_>>(),
            );
            a.sort_unstable();
            a
        });
    }
}

/// `sure`, and what `more` says of other places, as told by what they were
/// set to.
fn and_set(sure: &Facts, more: Facts) -> Facts {
    let mut out = sure.clone();
    let places = ByPlace::of(sure);
    for mut fact in more {
        if places.find(sure, &fact.of).is_none() {
            fact.set_only();
            out.push(fact);
        }
    }
    out
}

/// What was asked of these.
fn asked(facts: &Facts) -> Facts {
    (facts.iter())
        .filter_map(|fact| Some(Fact::told(fact.of.clone(), fact.asked.clone()?)))
        .collect()
}

impl Said {
    /// What it says is told by what a place was set to.
    pub(super) fn set(mut self) -> Said {
        for fact in self.yes.iter_mut().chain(&mut self.no) {
            fact.set_only();
        }
        self
    }

    pub(super) fn is_empty(&self) -> bool {
        self.yes.is_empty() && self.no.is_empty()
    }

    /// Without what `changed`.
    pub(super) fn without(mut self, changed: &dyn Fn(&Expr) -> bool) -> Said {
        for facts in [&mut self.yes, &mut self.no] {
            facts.retain(|f| !changed(&f.of));
        }
        self
    }

    fn not(self) -> Said {
        Said {
            yes: self.no,
            no: self.yes,
        }
    }

    /// Of both. A way for them to be false that is not `possible` is none.
    fn and(self, other: Said, possible: &dyn Fn(&Facts) -> bool) -> Said {
        let first = both(self.yes.clone(), &other.no);
        Said {
            no: match (possible(&self.no), possible(&first)) {
                (true, false) => self.no,
                (false, true) => first,
                _ => either(&self.no, &first),
            },
            yes: both(self.yes, &other.yes),
        }
    }
}

/// Whether something can be known of `e`, which has no marks: it is worked
/// out only from names and literals, so it is the same each time until one
/// of those names is changed. What is worked out for each item of a list has
/// names of its own.
pub(super) fn is_place(e: &Expr) -> bool {
    !matches!(
        e,
        Expr::ListUpdate { .. }
            | Expr::ListMap { .. }
            | Expr::ListAll { .. }
            | Expr::ForEvery { .. }
    ) && e.children().into_iter().all(is_place)
}

/// Whether `part` is in `e`.
pub(super) fn has(e: &Expr, part: &Expr) -> bool {
    e == part || e.children().into_iter().any(|e| has(e, part))
}

/// Whether `e` only reads a name or a part of one, so that to read it twice
/// is no more work.
pub(super) fn is_read(e: &Expr) -> bool {
    match e {
        Expr::Param(_) | Expr::Let(_) => true,
        e => part_of(e).is_some_and(is_read),
    }
}

/// Whether what `e` reads changes when, of what is in `slot`, the part at
/// `at` does.
pub(super) fn reads(e: &Expr, slot: usize, at: &[Step]) -> bool {
    let mut steps = Vec::new();
    let mut place = e;
    loop {
        let (of, step) = match place {
            Expr::AggregateField { of, field, .. } | Expr::EntityField { of, field, .. } => {
                (of, Step::Field(*field))
            }
            Expr::EntityState { of, dim, .. } | Expr::StateField { of, dim, .. } => {
                (of, Step::Dimension(*dim))
            }
            Expr::ListAt { of, position, .. } => match &**position {
                // Which entity it is, its identity says, and that stays.
                Expr::ListFind { of: list, key, .. } if list == of => {
                    if reads(key, slot, at) {
                        return true;
                    }
                    (of, Step::Item)
                }
                _ => break,
            },
            Expr::Field { of, .. } | Expr::Held(of) | Expr::CaseOf { of, .. } => (of, Step::Part),
            _ => break,
        };
        steps.push(step);
        place = of;
    }
    if let Expr::Let(k) = place {
        let mut ways = steps.iter().rev().zip(at);
        return *k == slot
            && ways.all(|(a, b)| match (a, b) {
                (Step::Part, _) | (_, Step::Part) => true,
                (a, b) => a == b,
            });
    }
    place.children().into_iter().any(|e| reads(e, slot, at))
}

/// Whether a key by which `e` finds an entity reads what changes when, of
/// what is in `slot`, the part at `at` does.
pub(super) fn finds_by(e: &Expr, slot: usize, at: &[Step]) -> bool {
    matches!(e, Expr::ListFind { key, .. } if reads(key, slot, at))
        || e.children().into_iter().any(|e| finds_by(e, slot, at))
}

/// `e` with every part that `f` gives another reading for read that way;
/// `None` when it reads a name that `f` gives none for.
fn carried(e: &Expr, f: &dyn Fn(&Expr) -> Option<Expr>) -> Option<Expr> {
    if let Some(e) = f(e) {
        return Some(e);
    }
    if matches!(e, Expr::Param(_) | Expr::Let(_)) {
        return None;
    }
    let mut out = e.clone();
    for (to, from) in out.children_mut().into_iter().zip(e.children()) {
        *to = carried(from, f)?;
    }
    Some(out)
}

impl Here {
    fn forget(&mut self, changed: &dyn Fn(&Expr) -> bool) {
        let keep = |facts: &mut Facts| facts.retain(|f| !changed(&f.of));
        keep(&mut self.facts);
        self.kept.retain(|(of, _)| !changed(of));
        for (_, said) in &mut self.kept {
            keep(&mut said.yes);
            keep(&mut said.no);
        }
        self.kept.retain(|(_, said)| !said.is_empty());
    }

    fn and_set(&self, more: Here) -> Here {
        let none = Said::default();
        let sure = |of: &Expr| self.kept.iter().find(|(o, _)| o == of);
        let kept = more.kept.into_iter().map(|(of, said)| {
            let sure = sure(&of).map_or(&none, |(_, said)| said);
            let yes = and_set(&sure.yes, said.yes);
            let no = and_set(&sure.no, said.no);
            (of, Said { yes, no })
        });
        Here {
            facts: and_set(&self.facts, more.facts),
            kept: kept.filter(|(_, said)| !said.is_empty()).collect(),
        }
    }

    /// As [`beside`].
    fn beside(&mut self, never: &Here) {
        beside(&mut self.facts, &never.facts);
        for (of, said) in &mut self.kept {
            let other = never.kept.iter().find(|(o, _)| o == of);
            let none = Said::default();
            let other = other.map_or(&none, |(_, said)| said);
            beside(&mut said.yes, &other.yes);
            beside(&mut said.no, &other.no);
        }
    }

    fn or(&mut self, other: &Here) {
        self.facts = either(&self.facts, &other.facts);
        self.kept.retain_mut(|(of, said)| {
            let Some((_, other)) = other.kept.iter().find(|(o, _)| o == of) else {
                return false;
            };
            said.yes = either(&said.yes, &other.yes);
            said.no = either(&said.no, &other.no);
            true
        });
    }
}

impl Known {
    pub(super) fn is_empty(&self) -> bool {
        self.here.facts.is_empty()
    }

    /// Which `place` can still be, where that is known.
    pub(super) fn left(&self, place: &Expr) -> Option<&[usize]> {
        let fact = self.here.facts.iter().find(|f| f.of == *place)?;
        Some(&fact.left)
    }

    /// The one that `place` is, where only one is left.
    pub(super) fn one(&self, place: &Expr) -> Option<usize> {
        match self.left(place)? {
            [one] => Some(*one),
            _ => None,
        }
    }

    pub(super) fn tell(&mut self, facts: &[Fact]) {
        if facts.is_empty() {
            return;
        }
        let places = ByPlace::of(&self.here.facts);
        self.never |= facts.iter().any(|fact| {
            let known = places.find(&self.here.facts, &fact.of);
            let known = known.map(|k| &self.here.facts[k]);
            known.is_some_and(|f| f.left.iter().all(|k| !fact.left.contains(k)))
        });
        self.here.facts = both(std::mem::take(&mut self.here.facts), facts);
    }

    /// What is known without what places were set to; `None` when that is the
    /// same.
    pub(super) fn asked(&self) -> Option<Known> {
        let set = |facts: &Facts| facts.iter().any(|f| f.asked.as_ref() != Some(&f.left));
        let kept = &self.here.kept;
        if !set(&self.here.facts) && !kept.iter().any(|(_, s)| set(&s.yes) || set(&s.no)) {
            return None;
        }
        let kept = kept.iter().map(|(of, said)| {
            let said = Said {
                yes: asked(&said.yes),
                no: asked(&said.no),
            };
            (of.clone(), said)
        });
        Some(Known {
            here: Here {
                facts: asked(&self.here.facts),
                kept: kept.filter(|(_, said)| !said.is_empty()).collect(),
            },
            around: self.around.clone(),
            never: self.never,
            all: Some(Box::new(self.clone())),
        })
    }

    /// All that is known, also what places were set to.
    pub(super) fn all(&self) -> &Known {
        self.all.as_deref().unwrap_or(self)
    }

    /// The condition kept in `place` says `said`.
    pub(super) fn keep(&mut self, place: Expr, said: Said) {
        if !said.is_empty() {
            self.here.kept.push((place, said));
        }
    }

    /// What is known no more when the part at `at` of what is in `slot`
    /// changes.
    pub(super) fn forget(&mut self, slot: usize, at: &[Step]) {
        for here in self.around.iter_mut().chain([&mut self.here]) {
            here.forget(&|e| reads(e, slot, at));
        }
    }

    /// What the option in `slot` holds changed.
    pub(super) fn forget_held(&mut self, slot: usize) {
        for here in self.around.iter_mut().chain([&mut self.here]) {
            here.forget(&|e| *e != Expr::Let(slot) && reads(e, slot, &[]));
        }
    }

    /// What the calls inside the one around which `around[k]` is known know of
    /// places that `other` knows there and this does not: as by setting them.
    fn set_since(&self, k: usize, other: &Known) -> Facts {
        let lost = |f: &&Fact| self.around[k].facts.iter().all(|mine| mine.of != f.of);
        let inner = || {
            [&self.here]
                .into_iter()
                .chain(self.around[k + 1..].iter().rev())
        };
        (other.around[k].facts.iter())
            .filter(lost)
            .filter_map(|f| {
                let mut known = inner().flat_map(|here| &here.facts);
                let mut fact = known.find(|mine| mine.of == f.of)?.clone();
                fact.set_only();
                Some(fact)
            })
            .collect()
    }

    /// What is known after either of two ways here. One that no run takes
    /// says nothing of what is known, but what was asked is not known to be so
    /// by asking alone.
    pub(super) fn or(&mut self, other: &Known) {
        if self.never != other.never {
            let never = match self.never {
                true => std::mem::replace(self, other.clone()),
                false => other.clone(),
            };
            self.here.beside(&never.here);
            for (a, b) in self.around.iter_mut().zip(&never.around) {
                a.beside(b);
            }
            return;
        }
        // What is known around a call of a place that the called action set on one
        // of the ways.
        for k in 0..self.around.len() {
            let (mine, others) = (self.set_since(k, other), other.set_since(k, self));
            self.around[k].facts.extend(mine);
            let mut around = other.around[k].clone();
            around.facts.extend(others);
            self.around[k].or(&around);
        }
        self.here.or(&other.here);
    }

    /// This, which no round of a loop changes, and of the rest what `more`
    /// says, which every round leaves so (SPEC.md §7.61.3). That takes nothing
    /// away from the lines of a round, as what a place is set to does not.
    pub(super) fn and_set(&self, more: Known) -> Known {
        let around = self.around.iter().zip(more.around);
        Known {
            around: around.map(|(sure, more)| sure.and_set(more)).collect(),
            here: self.here.and_set(more.here),
            never: more.never,
            all: None,
        }
    }

    /// Where a called action begins.
    pub(super) fn enter(&mut self) {
        self.around.push(std::mem::take(&mut self.here));
    }

    /// Where it ends: what it did not change is as it was before it.
    pub(super) fn leave(&mut self) {
        let mut around = self.around.pop().unwrap_or_default();
        around.facts = both(around.facts, &self.here.facts);
        self.here = around;
    }

    /// What is known, of what `f` gives a reading for: as it is read there.
    pub(super) fn carried(&self, f: &dyn Fn(&Expr) -> Option<Expr>) -> Known {
        let facts = |facts: &Facts| -> Facts {
            (facts.iter())
                .filter_map(|fact| {
                    Some(Fact {
                        of: carried(&fact.of, f)?,
                        ..fact.clone()
                    })
                })
                .collect()
        };
        let kept = (self.here.kept.iter()).filter_map(|(of, said)| {
            let said = Said {
                yes: facts(&said.yes),
                no: facts(&said.no),
            };
            Some((carried(of, f)?, said))
        });
        Known {
            here: Here {
                facts: facts(&self.here.facts),
                kept: kept.collect(),
            },
            around: Vec::new(),
            never: false,
            all: self.all.as_ref().map(|all| Box::new(all.carried(f))),
        }
    }

    /// What is known of `from`, as facts of a copy of it in `to`, less what
    /// also reads something that `changed` when it was put there.
    pub(super) fn copied(&self, from: &Expr, to: &Expr, changed: &dyn Fn(&Expr) -> bool) -> Facts {
        // Nothing is kept of what reads no name.
        if carried(from, &|_| None).is_some() {
            return Vec::new();
        }
        let within = |e: &Expr, to: &Expr| {
            carried(e, &|e| match e {
                e if e == from => Some(to.clone()),
                Expr::Param(_) | Expr::Let(_) => Some(e.clone()),
                _ => None,
            })
        };
        let facts = (self.here.facts.iter()).filter_map(|fact| {
            match moved(&fact.of, from, to) {
                Ok(of) => {
                    let (left, asked) = (fact.left.clone(), fact.asked.clone());
                    return of.map(|of| Fact { of, left, asked });
                }
                Err(()) => has(&fact.of, from).then_some(())?,
            }
            let rest = within(&fact.of, &Expr::Bool(true))?;
            (rest != fact.of && !changed(&rest)).then_some(())?;
            let of = within(&fact.of, to)?;
            Some(Fact { of, ..fact.clone() })
        });
        nearest(facts.collect())
    }

    /// Whether what was asked leaves room for `facts`.
    fn may_be_so(&self, facts: &Facts) -> bool {
        let ruled_out = |fact: &Fact| {
            let known = self.here.facts.iter().find(|f| f.of == fact.of);
            let asked = known.and_then(|f| f.asked.as_ref());
            asked.is_some_and(|asked| asked.iter().all(|k| !fact.left.contains(k)))
        };
        !facts.iter().any(ruled_out)
    }

    /// What `cond` says; `count` gives how many a place can be, where it is
    /// one of a few, and `place` which place an expression is.
    pub(super) fn says(
        &self,
        cond: &Expr,
        count: &dyn Fn(&Expr) -> Option<usize>,
        place: &dyn Fn(&Expr) -> Option<Expr>,
    ) -> Said {
        let one = |of: &Expr, k: usize, all: usize| {
            let Some(of) = place(of) else {
                return Said::default();
            };
            let fact = |left: Vec<usize>| vec![Fact::told(of.clone(), left)];
            Said {
                yes: fact(vec![k]),
                no: fact((0..all).filter(|other| *other != k).collect()),
            }
        };
        let possible = |facts: &Facts| self.may_be_so(facts);
        match cond {
            Expr::At { of, .. } => self.says(of, count, place),
            Expr::Once { .. } => self.says(&cond.unfolded(), count, place),
            Expr::Not(of) => self.says(of, count, place).not(),
            Expr::And(a, b) => {
                (self.says(a, count, place)).and(self.says(b, count, place), &possible)
            }
            // `a or b` is `not (not a and not b)`.
            Expr::Or(a, b) => {
                let (a, b) = (self.says(a, count, place), self.says(b, count, place));
                a.not().and(b.not(), &possible).not()
            }
            Expr::Implies(a, b) => {
                let (a, b) = (self.says(a, count, place), self.says(b, count, place));
                a.and(b.not(), &possible).not()
            }
            Expr::IsNone(of) => one(of, 0, 2),
            Expr::IsCase { of, case, .. } => match count(cond) {
                Some(all) => one(of, *case, all),
                None => Said::default(),
            },
            Expr::Equal { left, right, .. } => match (&**right, count(left)) {
                (Expr::Int(k), Some(all)) => one(left, *k as usize, all),
                _ => Said::default(),
            },
            // One kept under a name.
            _ => {
                let kept = &self.here.kept;
                (place(cond))
                    .and_then(|cond| kept.iter().find(|(of, _)| *of == cond))
                    .map(|(_, said)| said.clone())
                    .unwrap_or_default()
            }
        }
    }
}
