//! That two names of a command do not hold the same aggregate (SPEC.md
//! §7.28.2). What is changed by one name makes every other name of the same
//! aggregate out of date. Where the checker cannot tell from where two names
//! came whether they do ([`Near`]), it is asked here, where the change is made:
//! that the identities are not the same. What a called command changes is asked
//! about by reading its body, with those it calls.
//!
//! Also what the stores say of what they give: what is got again is what
//! the command holds already.

use std::rc::Rc;
use std::sync::Arc;

use entia_check::run::{Apart, Changed, Near, Origin};

use super::*;

/// How many calls are read of what one call in a command does. Where there are
/// more, nothing is known of what they change.
const MOST_READ: usize = 1000;

/// The calls read of what one call in a command does.
#[derive(Clone, Default)]
pub(super) struct Read {
    count: usize,
    calls: Vec<Call>,
}

/// A called command that was read, what it was given, and what was known there:
/// where all of that is so again, it is not read again.
#[derive(Clone)]
struct Call {
    command: String,
    given: Vec<Sym>,
    inside: Vec<(*const Vec<Held>, Vec<bool>, u8)>,
    known: Vec<String>,
}

/// What must not be changed in a command that is called.
#[derive(Clone)]
pub(super) struct Kept {
    /// The aggregates.
    all: Rc<Vec<Held>>,
    /// The parameters of the command being read that may give one of these.
    params: Vec<bool>,
    /// The stores they may be of.
    stores: u8,
    /// The store they are of, 0 where it is not known.
    of: u8,
    said: Arc<Vec<Diagnostic>>,
    /// The call in the command that is proved, and what is known there.
    site: usize,
    facts: Rc<Vec<String>>,
    guards: usize,
    passed: usize,
}

impl Kept {
    fn meets(&self, origin: &Origin) -> bool {
        origin.stores & self.stores != 0
            || (origin.params.iter()).any(|p| self.params.get(*p) == Some(&true))
    }
}

impl<'p> Unit<'p> {
    /// The aggregates in `value`, one entry for all those that one position in
    /// each of the lists around it gives. `false` where there may be others.
    fn aggregates(&mut self, ty: &Ty, value: &Sym, around: &Held, out: &mut Vec<Held>) -> bool {
        if !self.has_entity(ty, &mut Vec::new()) {
            return true;
        }
        let when = |around: &Held, term: String| {
            let mut here = around.clone();
            here.when.push(term);
            here
        };
        match (ty, value) {
            (Ty::Refined { base, .. }, _) => self.aggregates(base, value, around, out),
            (Ty::Aggregate(_) | Ty::Deleted(_), Sym::Entity { entity, fields, .. }) => {
                let key = Owner::of(self.program, *entity).key;
                out.push(Held {
                    entity: Some((*entity, fields[key].clone())),
                    whole: Some(value.clone()),
                    ..around.clone()
                });
                true
            }
            // It has no identity yet.
            (Ty::Unidentified(_), _) => true,
            (Ty::Option(of), Sym::Option { some, value }) => match some.as_str() {
                "false" => true,
                "true" => self.aggregates(of, value, around, out),
                some => self.aggregates(of, value, &when(around, some.to_string()), out),
            },
            (Ty::List(of), Sym::List(items)) => {
                (items.iter()).all(|item| self.aggregates(of, item, around, out))
            }
            (Ty::List(of), Sym::Items(count, Some(list))) => {
                let position = self.each_name();
                let item = self.item_at(*list, of, &position);
                let mut here = around.clone();
                here.at.push((position, count.clone()));
                self.aggregates(of, &item, &here, out)
            }
            (Ty::ValueRef(_), Sym::Record(value, parts)) => {
                let types = self.program.value_fields[*value].clone();
                (types.iter().zip(parts)).all(|(ty, part)| self.aggregates(ty, part, around, out))
            }
            (Ty::Choice(name), Sym::Choice { tag, cases }) if !name.starts_with("function(") => {
                let types = self.choice(name).typed.clone();
                types.len() == cases.len()
                    && (types.iter().zip(cases).enumerate()).all(|(k, (ty, case))| {
                        match tag.parse::<usize>() {
                            Ok(is) if is != k => true,
                            Ok(_) => self.aggregates(ty, case, around, out),
                            Err(_) => {
                                let here = when(around, format!("(= {tag} {k})"));
                                self.aggregates(ty, case, &here, out)
                            }
                        }
                    })
            }
            _ => false,
        }
    }

    /// What `read` says for every position; `None` where that is not known.
    fn for_every<T>(&mut self, read: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let mark = self.mark();
        let value = read(self);
        if self.kept(&mark) {
            return value;
        }
        None
    }

    /// Whether no aggregate of `a` is one of `b`: where `b` is `None`, whether no
    /// two of `a` are the same.
    fn no_two(&mut self, a: (&Ty, &Sym), b: Option<(&Ty, &Sym)>) -> Option<String> {
        self.for_every(|unit| {
            let (mut x, mut y) = (Vec::new(), Vec::new());
            let (ty, value) = b.unwrap_or(a);
            let whole = unit.aggregates(a.0, a.1, &Held::default(), &mut x)
                && unit.aggregates(ty, value, &Held::default(), &mut y);
            whole.then(|| unit.apart(&x, &y, b.is_none()))
        })
    }

    /// Whether the aggregate `value` is none of these.
    fn is_none_of(&mut self, (ty, value): (&Ty, &Sym), all: &[Held]) -> Option<String> {
        self.for_every(|unit| {
            let mut one = Vec::new();
            let whole = unit.aggregates(ty, value, &Held::default(), &mut one);
            whole.then(|| unit.apart(&one, all, false))
        })
    }

    /// Whether something is asked here. A loop that is read for what its rounds
    /// give is read again for what is asked in one.
    fn asks_apart(&self) -> bool {
        self.failing.is_none()
            && !self.foresees
            && self.bound == 0
            && self.position.is_empty()
            && self.rounds.is_empty()
    }

    fn ask_apart(&mut self, site: usize, path: Vec<String>, term: Option<String>, said: Said) {
        let term = term.map_or_else(|| "false".to_string(), |term| untested(&term, &path));
        if term == "true" {
            return;
        }
        self.obligations.push(Obligation {
            site,
            goal: Goal::Apart(said),
            path,
            term,
            approximate: true,
        });
    }

    fn slot_type(&self, env: &Env<'p>, slot: usize) -> Ty {
        let function = env.function.expect("a slot is in a body");
        let refined = function.refined.lets.get(slot);
        refined.unwrap_or(&function.let_types[slot]).clone()
    }

    /// The type of a value that [`Apart`] names: that of a name, or of what a
    /// call is given.
    fn other_type(&self, env: &Env<'p>, other: &Expr) -> Option<Ty> {
        match other {
            Expr::At { of, .. } => self.other_type(env, of),
            Expr::Let(slot) => Some(self.slot_type(env, *slot)),
            Expr::Param(p) => env.function?.refined.params.get(*p).cloned(),
            _ => None,
        }
    }

    /// The aggregate in `slot` is changed, or takes the place of one a store
    /// has, or leaves it: nothing that is used after this is the same one.
    pub(super) fn changes_one(
        &mut self,
        env: &Env<'p>,
        near: &Near,
        (slot, site): (usize, usize),
        facts: Option<&[String]>,
    ) {
        if near.apart.is_empty() && self.inside.is_empty() || !self.asks_apart() {
            return;
        }
        let ty = self.slot_type(env, slot);
        let Some(value) = env.lets[slot].clone() else {
            return;
        };
        if let Some(facts) = facts {
            for apart in &near.apart {
                let other = self.other_type(env, &apart.other);
                let other = other.map(|ty| (ty, self.eval(env, &apart.other, None)));
                let other = other.as_ref().map(|(ty, other)| (ty, other));
                self.asks_of(apart, (&ty, &value), other, site, facts);
            }
        }
        let origin = near.from.first().cloned().unwrap_or_default();
        for kept in self
            .inside
            .clone()
            .iter()
            .filter(|kept| kept.meets(&origin))
        {
            let term = self.is_none_of((&ty, &value), &kept.all);
            let mut path = kept.facts.to_vec();
            path.extend_from_slice(&self.guards[kept.guards..]);
            path.extend_from_slice(&self.passed[kept.passed..]);
            self.ask_apart(kept.site, path, term, Said(kept.said.clone()));
        }
    }

    fn asks_of(
        &mut self,
        apart: &Apart,
        one: (&Ty, &Sym),
        other: Option<(&Ty, &Sym)>,
        site: usize,
        facts: &[String],
    ) {
        let term = other.and_then(|other| match apart.of {
            Changed::Within => self.no_two(other, None),
            _ => self.no_two(one, Some(other)),
        });
        let said = Said(Arc::new(apart.said.clone()));
        self.ask_apart(site, facts.to_vec(), term, said);
    }

    /// A command is called: what it changes is none of what is used after the
    /// call.
    pub(super) fn changes_inside(
        &mut self,
        env: &Env<'p>,
        near: &Near,
        (callee, args, call): (&'p Function, &[Expr], &[Sym]),
        site: usize,
        facts: Option<&[String]>,
    ) {
        if near.apart.is_empty() && self.inside.is_empty() || !self.asks_apart() {
            return;
        }
        // What was asked about around it is so of what this one is given.
        let mut inside: Vec<Kept> = (self.inside.iter())
            .map(|kept| Kept {
                params: near.from.iter().map(|origin| kept.meets(origin)).collect(),
                ..kept.clone()
            })
            .collect();
        for apart in facts.map_or(&[][..], |_| &near.apart) {
            let facts = facts.expect("asked about");
            let Changed::Here { params, stores } = &apart.of else {
                let given = |k: usize| (&callee.refined.params[k], &call[k]);
                let other = args.iter().position(|a| *a == apart.other).map(given);
                let one = match apart.of {
                    Changed::Given(k) => Some(given(k)),
                    _ => other,
                };
                let one = one.expect("what the call is given");
                self.asks_of(apart, one, other, site, facts);
                continue;
            };
            let all = self.other_type(env, &apart.other).and_then(|ty| {
                let other = self.eval(env, &apart.other, None);
                let mut all = Vec::new();
                let whole = self.aggregates(&ty, &other, &Held::default(), &mut all);
                whole.then_some(all)
            });
            let said = Arc::new(apart.said.clone());
            let Some(all) = all else {
                self.ask_apart(site, facts.to_vec(), None, Said(said));
                continue;
            };
            inside.push(Kept {
                all: Rc::new(all),
                params: (0..call.len()).map(|k| params.contains(&k)).collect(),
                stores: *stores,
                of: apart.sure,
                said,
                site,
                facts: Rc::new(facts.to_vec()),
                guards: self.guards.len(),
                passed: self.passed.len(),
            });
        }
        inside.retain(|kept| kept.stores != 0 || kept.params.contains(&true));
        if inside.is_empty() {
            return;
        }
        if self.inside.is_empty() {
            self.read = Read::default();
        }
        self.read.count += 1;
        if self.read.count > MOST_READ {
            for kept in &inside {
                self.ask_apart(kept.site, Vec::new(), None, Said(kept.said.clone()));
            }
            return;
        }
        let known: Vec<String> = self.guards.iter().chain(&self.passed).cloned().collect();
        let new = Call {
            command: callee.name.clone(),
            given: call.to_vec(),
            inside: (inside.iter())
                .map(|kept| (Rc::as_ptr(&kept.all), kept.params.clone(), kept.stores))
                .collect(),
            known,
        };
        let again = |before: &Call| {
            before.command == new.command
                && before.given == new.given
                && before.inside == new.inside
                && before.known.iter().all(|fact| new.known.contains(fact))
        };
        if self.read.calls.iter().any(again) {
            return;
        }
        self.read.calls.push(new);
        let around = std::mem::replace(&mut self.inside, inside);
        let trying = self.trying.take();
        let known = (self.approximate, self.loose, self.lists_compared);
        self.called(callee, callee.name.clone(), call.to_vec(), None);
        (self.approximate, self.loose, self.lists_compared) = known;
        self.trying = trying;
        self.inside = around;
    }

    /// The store `bit` was given `value`, and had none with its identity.
    pub(super) fn is_new_in(
        &mut self,
        env: &Env<'p>,
        near: &Near,
        (slot, store): (usize, &str),
        value: &Sym,
    ) {
        let ty = self.slot_type(env, slot);
        for &other in near.stored.iter().filter(|other| **other != slot) {
            let Some(held) = env.lets[other].clone() else {
                continue;
            };
            let of = self.slot_type(env, other);
            if let Some(term) = self.no_two((&ty, value), Some((&of, &held))) {
                self.known(term);
            }
        }
        let bit = entia_check::held::store_bit(store);
        for kept in self.inside.clone().iter().filter(|kept| kept.of == bit) {
            if let Some(term) = self.is_none_of((&ty, value), &kept.all) {
                self.known(term);
            }
        }
    }

    /// What a store gives under `identity` is what the command holds of it, where
    /// it holds one: that value itself, where the identity is the same term.
    pub(super) fn is_as_held(
        &mut self,
        env: &Env<'p>,
        near: &Near,
        ty: &Ty,
        got: impl FnOnce(&mut Self) -> Sym,
        identity: Option<&Sym>,
    ) -> Sym {
        let mut held: Vec<(Ty, Sym)> = Vec::new();
        for &slot in &near.current {
            let Some(value) = env.lets[slot].clone() else {
                continue;
            };
            let of = self.slot_type(env, slot);
            if let (Sym::Entity { entity, fields, .. }, Some(id)) = (&value, identity) {
                let key = Owner::of(self.program, *entity).key;
                if fields[key] == *id {
                    return value;
                }
            }
            if !held.iter().any(|(_, other)| *other == value) {
                held.push((of, value));
            }
        }
        let got = got(self);
        if self.bound > 0 || !self.position.is_empty() {
            return got;
        }
        // A store has each identity once.
        if identity.is_none()
            && let Some(term) = self.no_two((ty, &got), None)
        {
            self.known(term);
        }
        for (of, value) in held {
            let same = self.for_every(|unit| {
                let (mut x, mut y) = (Vec::new(), Vec::new());
                let whole = unit.aggregates(ty, &got, &Held::default(), &mut x)
                    && unit.aggregates(&of, &value, &Held::default(), &mut y);
                whole.then(|| unit.same_where_one(&x, &y))
            });
            if let Some(term) = same {
                self.known(term);
            }
        }
        got
    }

    /// Each of `a` and each of `b` with the same identity are the same.
    fn same_where_one(&mut self, a: &[Held], b: &[Held]) -> String {
        let mut each = String::new();
        for (x, y) in a.iter().flat_map(|x| b.iter().map(move |y| (x, y))) {
            let (Some(p), Some(q)) = (&x.whole, &y.whole) else {
                continue;
            };
            let Some(one) = self.same_identity(x, y) else {
                continue;
            };
            let Sym::Entity { entity, .. } = p else {
                unreachable!("an aggregate, not {p:?}");
            };
            let ty = Ty::Aggregate(self.owner(*entity).name.to_string());
            let equal = self.equal(&ty, p, q, true);
            let (binders, when) = both(x, y);
            let said = format!("(=> (and {} {one}) {equal})", when.join(" "));
            each += &match binders.is_empty() {
                true => format!(" {said}"),
                false => format!(" (forall ({}) {said})", binders.join(" ")),
            };
        }
        format!("(and true{each})")
    }

    /// That the two have the same identity; `None` where they are of two types.
    pub(super) fn same_identity(&mut self, x: &Held, y: &Held) -> Option<String> {
        let (Some((of, x)), Some((other, y))) = (&x.entity, &y.entity) else {
            return None;
        };
        if of != other {
            return None;
        }
        let owner = Owner::of(self.program, *of);
        let id = owner.fields[owner.key].ty.clone();
        Some(self.equal(&id, x, y, false))
    }
}

/// `term` without the parts that are tests of the program as they stand in
/// `path`: most often the identities themselves are compared.
fn untested(term: &str, path: &[String]) -> String {
    let known: HashSet<String> = path.iter().flat_map(|fact| conjuncts(fact)).collect();
    let turned = |part: &str| {
        let [not, equal] = parts(part)?[..] else {
            return None;
        };
        let [is, a, b] = parts(equal)?[..] else {
            return None;
        };
        (not == "not" && is == "=").then(|| format!("(not (= {b} {a}))"))
    };
    let mut open = conjuncts(term);
    open.retain(|part| {
        !known.contains(part) && !turned(part).is_some_and(|part| known.contains(&part))
    });
    match open.is_empty() {
        true => "true".to_string(),
        false => format!("(and true {})", open.join(" ")),
    }
}

/// The positions of the two, and where they are.
pub(super) fn both(x: &Held, y: &Held) -> (Vec<String>, Vec<String>) {
    let mut binders = Vec::new();
    let mut when = vec!["true".to_string()];
    for (position, count) in x.at.iter().chain(&y.at) {
        binders.push(format!("({position} Int)"));
        when.push(format!("(<= 0 {position})"));
        when.push(format!("(< {position} {count})"));
    }
    when.extend(x.when.iter().chain(&y.when).cloned());
    (binders, when)
}
