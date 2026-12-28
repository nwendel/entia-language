//! The state checker (SPEC.md §7.4–§7.9, §7.14.7): runs every constructor
//! and action on abstract values, from every state an aggregate can be in,
//! until no new state is found.
//!
//! What is followed is the **root**: an aggregate, or one entity of it
//! ([`crate::track`]). Of the root the checker knows the state of every
//! dimension and, per owned list and combination of states, how many
//! entities may be in it: none, one or more, or any of these ([`Counts`]).
//! Of anything else it knows only what it has to.
//!
//! Combinations nothing asks about stay open, however many there are: a
//! state is split only where a condition depends on whether an entity in one
//! combination is there ([`Checker::parts`]), and two that differ in one
//! number become one ([`State::join`]). So the time it takes follows what the
//! actions and the rules ask, not how many states there are.
//!
//! Nothing here proves anything (SPEC.md §7.8): it gives warnings, and
//! runs to try. Three things are done to be fast with loops inside loops;
//! they change no answer: a slot nothing reads any more is forgotten
//! ([`live`]), a state that comes to the same place twice is gone on from
//! once ([`Passed`]), and a loop whose rounds have nothing to do with each
//! other is worked out from one round ([`Checker::apart`]).

use crate::asked::{Part, Parts};
use crate::belongs::each;
use crate::core::{Dimension, Field, Ty};
use crate::counts::{ANY, Counts, Kinds, MORE, NONE, Number, ONE};
use crate::run::{ArithOp, Expr, FnStmt, Function, Needed, Program};
use crate::track;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};
use std::rc::Rc;

/// A state per dimension, [`HIDDEN`] where it is not followed.
pub type Tags = Vec<usize>;
/// The state of a dimension that is not followed: any of them.
pub const HIDDEN: usize = usize::MAX;

/// What is known of a value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Known {
    Nothing,
    Bool(bool),
    Int(i64),
    /// The root, as it is now.
    Root,
    /// An entity in these states.
    Entity(Tags),
    /// The position of the entity in focus `j`.
    Position(usize),
    /// Made outside the root, so every entity in it is as a constructor
    /// made it.
    Made,
    /// An entity made outside the root, in these states.
    Born(Tags),
    /// Not known before it is whether an entity in these states is in the
    /// owned list ([`State::split`]).
    Open(usize, Tags),
}

impl Known {
    fn is_made(&self) -> bool {
        !matches!(
            self,
            Known::Nothing | Known::Root | Known::Entity(_) | Known::Open(..)
        )
    }

    /// The value where the root is another one.
    fn apart(self) -> Known {
        match self {
            Known::Root => Known::Nothing,
            other => other,
        }
    }
}

/// One owned list of the root: the entities the loop over it has not been
/// at, and those it is done with.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Entities {
    rest: Counts,
    done: Counts,
}

impl Entities {
    fn none(kinds: &Rc<Kinds>) -> Entities {
        Entities {
            rest: Counts::none(kinds),
            done: Counts::none(kinds),
        }
    }

    fn counts(&mut self, done: bool) -> &mut Counts {
        if done { &mut self.done } else { &mut self.rest }
    }
}

/// An entity followed one by one.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Focus {
    list: usize,
    tags: Tags,
    /// Whether the loop over its list is done with it.
    done: bool,
}

/// What is known at one point of a body.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct State {
    /// The states of the root.
    pub tags: Tags,
    lists: Vec<Entities>,
    foci: Vec<Option<Focus>>,
    slots: Vec<Known>,
    /// The owned lists a loop is walking: none gets shorter or longer.
    walked: Vec<usize>,
}

/// Moves an entity in the states `tags`, where that is followed.
fn move_to(tags: &mut Tags, dim: usize, target: usize) {
    if tags[dim] != HIDDEN {
        tags[dim] = target;
    }
}

/// What is left when one entity in the states `tags`, which may be there,
/// has left: of more than one there may be more than one still.
/// With `few` more than one are two.
fn without_one(counts: &Counts, tags: &Tags, few: bool) -> Counts {
    let left = match counts.number(tags) & (ONE | MORE) {
        ONE => NONE,
        MORE if few => ONE,
        MORE => ONE | MORE,
        _ => ANY,
    };
    let mut out = counts.clone();
    out.set(tags, left);
    out
}

/// What a list of entities in the states `tags` may start with: as many as
/// its literal shows, any number where it shows none.
fn start_counts(kinds: &Rc<Kinds>, tags: &[Tags], size: Option<usize>) -> Vec<Counts> {
    let Some(size) = size else {
        let mut any = Counts::none(kinds);
        tags.iter().for_each(|t| any.set(t, ANY));
        return vec![any];
    };
    let Some((first, others)) = tags.split_first() else {
        return if size == 0 {
            vec![Counts::none(kinds)]
        } else {
            vec![]
        };
    };
    let mut out = Vec::new();
    for n in 0..=size {
        for mut counts in start_counts(kinds, others, Some(size - n)) {
            counts.set(first, [NONE, ONE, MORE][n.min(2)]);
            if !out.contains(&counts) {
                out.push(counts);
            }
        }
    }
    out
}

/// How `many` entities may be spread when each goes one of `ways` ways: per
/// way its number.
fn spread(many: Number, ways: usize) -> Vec<Vec<Number>> {
    // `at` the ways named `n`, of the others `rest`.
    let with = |rest: Number, at: &[usize], n: Number| {
        let mut out = vec![rest; ways];
        for k in at {
            out[*k] = n;
        }
        out
    };
    if ways == 0 {
        return if many & NONE != 0 {
            vec![vec![]]
        } else {
            vec![]
        };
    }
    let one_each = |rest: Number, n: Number| (0..ways).map(move |k| with(rest, &[k], n));
    let mut out = Vec::new();
    match many & (ONE | MORE) {
        // All of it, whatever the way.
        _ if many == ANY => return vec![vec![ANY; ways]],
        ONE => out.extend(one_each(NONE, ONE)),
        MORE => {
            out.extend(one_each(ANY, MORE));
            for k in 0..ways {
                out.extend((0..k).map(|j| with(ANY, &[j, k], ONE | MORE)));
            }
        }
        0 => {}
        _ => out.extend(one_each(ANY, ONE | MORE)),
    }
    if many & NONE != 0 {
        out.push(vec![NONE; ways]);
    }
    out
}

/// One choice for each.
pub fn choices<T: Clone>(of: &[Vec<T>]) -> Vec<Vec<T>> {
    of.iter().fold(vec![Vec::new()], |made, options| {
        (made.iter())
            .flat_map(|before| {
                options.iter().map(move |o| {
                    let mut next = before.clone();
                    next.push(o.clone());
                    next
                })
            })
            .collect()
    })
}

/// `and`, `not` and the like on what is known. What is open stays so unless
/// the other side decides.
fn both(a: Known, b: Known) -> Known {
    match (a, b) {
        (Known::Bool(false), _) | (_, Known::Bool(false)) => Known::Bool(false),
        (Known::Bool(true), Known::Bool(true)) => Known::Bool(true),
        (open @ Known::Open(..), _) | (_, open @ Known::Open(..)) => open,
        _ => Known::Nothing,
    }
}

fn opposite(a: Known) -> Known {
    match a {
        Known::Bool(b) => Known::Bool(!b),
        open @ Known::Open(..) => open,
        _ => Known::Nothing,
    }
}

fn either(a: Known, b: Known) -> Known {
    opposite(both(opposite(a), opposite(b)))
}

/// `all` (`every`) or `any` over the owned list `list`: per combination of
/// states whether an entity in it is there for sure (it may be there
/// otherwise), and what the test gives of it. Open at the first that may be
/// there and makes a difference. One of which the test is not known makes
/// none: `any(t => t.id = id)` must not split the state once for each
/// combination.
fn over(every: bool, list: usize, each: impl Iterator<Item = (Tags, bool, Known)>) -> Known {
    let mut sure = true;
    let mut decides = None;
    for (tags, there, one) in each {
        match one {
            Known::Bool(b) if b == every => {}
            Known::Bool(_) if there => return Known::Bool(!every),
            Known::Bool(_) => decides = decides.or(Some(Known::Open(list, tags))),
            open @ Known::Open(..) if there => decides = decides.or(Some(open)),
            _ => sure = false,
        }
    }
    let known = if sure {
        Known::Bool(every)
    } else {
        Known::Nothing
    };
    decides.unwrap_or(known)
}

/// How a literal of an entity says it starts: its states, and per owned
/// list how many entities it has, where the literal shows it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Literal {
    /// Per dimension, those it may start in: one, or some for a value.
    states: Vec<Vec<usize>>,
    sizes: Vec<Option<usize>>,
}

/// One owned list: its field, and the entity it holds.
type Owned = (usize, String);

/// What a function does with the entities it is given.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Gives {
    /// It changes none.
    plain: bool,
    /// Per parameter, whether what it returns may have an entity of it. Of
    /// the others it returns nothing, however it looks at them.
    keeps: Vec<bool>,
}

/// The first entity or aggregate in a value of type `ty` that `is` accepts.
pub fn within(program: &Program, ty: &Ty, is: &dyn Fn(&str) -> bool) -> Option<String> {
    fn within<'t>(
        program: &'t Program,
        ty: &'t Ty,
        is: &dyn Fn(&str) -> bool,
        seen: &mut HashSet<&'t str>,
    ) -> Option<String> {
        match ty {
            Ty::List(of) | Ty::Option(of) => within(program, of, is, seen),
            Ty::Refined { base, .. } => within(program, base, is, seen),
            Ty::EntityRef(name) | Ty::Aggregate(name) | Ty::Unidentified(name) => {
                is(name).then(|| name.clone())
            }
            Ty::ValueRef(name) if seen.insert(name) => {
                let value = program.values.iter().find(|v| v.name == *name)?;
                (value.fields.iter()).find_map(|f| within(program, &f.ty, is, seen))
            }
            Ty::Choice(name) if seen.insert(name) => {
                let choice = program.choices.iter().find(|c| c.name == *name)?;
                (choice.cases.iter()).find_map(|c| within(program, c, is, seen))
            }
            _ => None,
        }
    }
    within(program, ty, is, &mut HashSet::new())
}

/// How the entities and aggregates of a program are made: only by the
/// literals of their constructors.
#[derive(Clone)]
pub struct Making<'p> {
    pub(crate) program: &'p Program,
    /// The dimensions that are followed; every one when `None`.
    asked: Option<Parts>,
    /// What each function does with entities, as in the program.
    gives: Vec<Gives>,
    owned: HashMap<&'p str, Vec<Owned>>,
    /// Per entity its literals, with the name of the constructor each is in.
    literals: HashMap<&'p str, Vec<(&'p str, Literal)>>,
    /// The lambda and its captured values of each instance of `all` (true)
    /// and `any` (false) of `standard`, by its place among the functions.
    quantifiers: HashMap<usize, (bool, usize, &'p [Expr])>,
}

/// The literals of entities called `name` that `body`, a constructor,
/// writes, wherever it does. One that is kept in a `var` and replaced later
/// counts too.
fn made_in<'e>(name: &str, body: &'e [FnStmt], out: &mut Vec<&'e Expr>) {
    fn literals<'e>(name: &str, e: &'e Expr, out: &mut Vec<&'e Expr>) {
        if matches!(e, Expr::Entity { entity, .. } if entity == name) {
            out.push(e);
        }
        e.children()
            .into_iter()
            .for_each(|e| literals(name, e, out));
    }
    for s in body {
        match s {
            FnStmt::Return(e) | FnStmt::Let { value: e, .. } => literals(name, e, out),
            FnStmt::If {
                then, otherwise, ..
            } => {
                made_in(name, then, out);
                made_in(name, otherwise, out);
            }
            FnStmt::For { body, .. } => made_in(name, body, out),
            FnStmt::Match { arms, .. } => arms.iter().for_each(|a| made_in(name, a, out)),
            _ => {}
        }
    }
}

pub(crate) fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::At { of, .. } => bare(of),
        e => e,
    }
}

/// The list a loop from `from` to `to` walks: `0` to its last position.
pub(crate) fn walks<'e>(from: &Expr, to: &'e Expr) -> Option<&'e Expr> {
    match (bare(from), bare(to)) {
        (
            Expr::Int(0),
            Expr::Arith {
                op: ArithOp::Sub,
                left,
                right,
                ..
            },
        ) if matches!(bare(right), Expr::Int(1)) => match bare(left) {
            Expr::ListCount(list) => Some(bare(list)),
            _ => None,
        },
        _ => None,
    }
}

/// Every let slot `e` reads goes in `live`.
pub(crate) fn reads(e: &Expr, live: &mut BTreeSet<usize>) {
    if let Expr::Let(k) = e {
        live.insert(*k);
    }
    for sub in e.children() {
        reads(sub, live);
    }
}

/// The slots read from each statement of `body` on, and last those read
/// `after` it; `kept` are the slots read of what a `return` leaves.
/// `None` for a statement an action has not.
fn live(body: &[FnStmt], after: &Slots, kept: &Slots) -> Option<Vec<Slots>> {
    let first = |body: &[FnStmt], after: &Slots| Some(live(body, after, kept)?.swap_remove(0));
    let mut out = vec![after.clone()];
    for s in body.iter().rev() {
        let mut now = out.last().expect("one is there").clone();
        match s {
            FnStmt::Let { slot, value } => {
                now.remove(slot);
                reads(value, &mut now);
            }
            FnStmt::Return(e) => {
                now.clone_from(kept);
                reads(e, &mut now);
            }
            FnStmt::Check { cond, .. } => reads(cond, &mut now),
            FnStmt::If {
                cond,
                then,
                otherwise,
            } => {
                let mut both = first(then, &now)?;
                both.append(&mut first(otherwise, &now)?);
                reads(cond, &mut both);
                now = both;
            }
            FnStmt::Match { arms, .. } => {
                let mut all = Slots::new();
                for arm in arms {
                    all.append(&mut first(arm, &now)?);
                }
                now = all;
            }
            FnStmt::For {
                slot,
                from,
                to,
                body,
                ..
            } => {
                now.append(&mut first(body, &now)?);
                now.remove(slot);
                reads(from, &mut now);
                reads(to, &mut now);
            }
            _ => return None,
        }
        out.push(now);
    }
    out.reverse();
    Some(out)
}

/// Whether a round of a loop reads and sets the owned list `field` of
/// `root` only at the round's own position, in `slot`.
fn alone(root: &str, field: usize, slot: usize, body: &[FnStmt]) -> bool {
    fn within(e: &Expr, list: &dyn Fn(&Expr) -> bool, slot: usize) -> bool {
        let sub = |e: &Expr| within(e, list, slot);
        let here =
            |of: &Expr, at: &Expr| list(of) && matches!(bare(at), Expr::Let(k) if *k == slot);
        let owner = |of: &Expr| entity_field(of).is_some_and(|(of, _)| sub(of));
        match bare(e) {
            Expr::ListAt { of, position, .. } if here(of, position) => owner(of),
            Expr::ListUpdate { of, position, item } if here(of, position) => owner(of) && sub(item),
            e => !list(e) && e.children().into_iter().all(sub),
        }
    }
    let list = |e: &Expr| match bare(e) {
        Expr::EntityField {
            entity, field: f, ..
        }
        | Expr::AggregateField {
            aggregate: entity,
            field: f,
            ..
        } => entity == root && *f == field,
        _ => false,
    };
    let sub = |e: &Expr| within(e, &list, slot);
    let block = |body: &[FnStmt]| alone(root, field, slot, body);
    body.iter().all(|s| match s {
        FnStmt::Let { value, .. } => sub(value),
        FnStmt::Check { cond, .. } => sub(cond),
        FnStmt::If {
            cond,
            then,
            otherwise,
        } => sub(cond) && block(then) && block(otherwise),
        FnStmt::Match { arms, .. } => arms.iter().all(|a| block(a)),
        FnStmt::For { from, to, body, .. } => sub(from) && sub(to) && block(body),
        _ => false,
    })
}

/// `of.field` of an entity or an aggregate.
pub(crate) fn entity_field(e: &Expr) -> Option<(&Expr, usize)> {
    match bare(e) {
        Expr::EntityField { of, field, .. } | Expr::AggregateField { of, field, .. } => {
            Some((bare(of), *field))
        }
        _ => None,
    }
}

/// The test of `standard`'s `all` or `any`, read by its body: whether it is
/// `all`, the function called on every item, and what that is given after
/// the item.
pub(crate) fn quantifier(function: &Function) -> Option<(bool, usize, &[Expr])> {
    let [
        FnStmt::For {
            slot: 0,
            from,
            to,
            body,
            ..
        },
        FnStmt::Return(Expr::Bool(end)),
    ] = &function.body[..]
    else {
        return None;
    };
    if !matches!(walks(from, to), Some(Expr::Param(0))) {
        return None;
    }
    let [
        FnStmt::If {
            cond,
            then,
            otherwise,
        },
    ] = &body[..]
    else {
        return None;
    };
    let [FnStmt::Return(Expr::Bool(found))] = &then[..] else {
        return None;
    };
    if found == end || !otherwise.is_empty() {
        return None;
    }
    let test = match (*end, bare(cond)) {
        (true, Expr::Not(test)) => bare(test),
        (false, test) => test,
        _ => return None,
    };
    let Expr::Call { function, args, .. } = test else {
        return None;
    };
    let (item, given) = args.split_first()?;
    match bare(item) {
        Expr::ListAt { of, position, .. }
            if matches!(bare(of), Expr::Param(0)) && matches!(bare(position), Expr::Let(0)) => {}
        _ => return None,
    }
    let fixed = |e: &Expr| matches!(bare(e), Expr::Param(k) if *k > 0);
    given.iter().all(fixed).then_some((*end, *function, given))
}

/// Whether the states decide a rule: it reads nothing but those of its own
/// aggregate or entity and, through `all` and `any`, those of the entities
/// it owns. Any other reads data, or the states of what those entities own
/// in turn, which the states of one owner do not tell: it is proved.
pub(crate) fn on_states(program: &Program, e: &Expr) -> bool {
    decided(program, e, true)
}

/// [`on_states`], where the lists of the entity read are known (`lists`).
fn decided(program: &Program, e: &Expr, lists: bool) -> bool {
    let on = |e: &Expr| decided(program, e, lists);
    let named = |e: &Expr| matches!(bare(e), Expr::Param(_) | Expr::Let(_));
    match bare(e) {
        Expr::Bool(_) | Expr::Int(_) | Expr::Param(_) | Expr::Let(_) => true,
        Expr::EntityState { of, .. } => named(of),
        Expr::Equal { left, right, .. } => {
            matches!(bare(left), Expr::EntityState { .. }) && on(left) && on(right)
        }
        Expr::Once { .. } => on(&bare(e).unfolded()),
        Expr::Not(_) | Expr::And(..) | Expr::Or(..) | Expr::Implies(..) | Expr::Choose { .. } => {
            e.children().into_iter().all(on)
        }
        Expr::Call { function, args, .. } => {
            let Some((_, test, _)) = quantifier(&program.functions[*function]) else {
                return false;
            };
            let Some((list, given)) = args.split_first() else {
                return false;
            };
            let owned = |ty: &Ty| matches!(ty, Ty::List(of) if matches!(**of, Ty::EntityRef(_)));
            lists
                && entity_field(list).is_some_and(|(of, _)| named(of))
                && owned(&program.functions[*function].params[0].ty)
                && given.iter().all(on)
                && matches!(&program.functions[test].body[..], [FnStmt::Return(e)] if decided(program, e, false))
        }
        _ => false,
    }
}

/// What is known where an expression stands.
struct Here<'s> {
    /// The root; `None` in a function called, which has none.
    state: Option<&'s State>,
    params: &'s [Known],
    slots: &'s [Known],
    /// The fields of the root that are owned lists.
    lists: &'s [usize],
}

impl<'p> Making<'p> {
    pub fn of(program: &'p Program) -> Making<'p> {
        let entity = |ty: &Ty| match ty {
            Ty::List(of) => match &**of {
                Ty::EntityRef(name) => Some(name.clone()),
                _ => None,
            },
            _ => None,
        };
        let fields = |name: &str| {
            let of_entity = program.entities.iter().find(|e| e.name == name);
            of_entity.map(|e| &e.fields).unwrap_or_else(|| {
                let aggregate = program.aggregates.iter().find(|a| a.name == name);
                &aggregate.expect("bodies of a declaration").fields
            })
        };
        let mut making = Making {
            program,
            asked: None,
            gives: (program.functions.iter())
                .map(|f| Gives {
                    plain: true,
                    keeps: vec![false; f.params.len()],
                })
                .collect(),
            owned: (program.bodies.iter())
                .map(|b| {
                    let fields = fields(&b.owner);
                    let lists = (b.lists.iter())
                        .map(|f| (*f, entity(&fields[*f].ty).expect("an owned list")))
                        .collect();
                    (b.owner.as_str(), lists)
                })
                .collect(),
            literals: HashMap::new(),
            quantifiers: (program.functions.iter().enumerate())
                .filter_map(|(k, f)| Some((k, quantifier(f)?)))
                .collect(),
        };
        for bodies in &program.bodies {
            let mut literals = Vec::new();
            for create in bodies.constructors(program) {
                let mut made = Vec::new();
                made_in(&bodies.owner, &create.body, &mut made);
                for one in made {
                    if let Expr::Entity { fields, start, .. } = one {
                        let name = create.name.rsplit('.').next().unwrap_or_default();
                        let literal = making.literal(&bodies.owner, fields, start);
                        literals.push((name, literal));
                    }
                }
            }
            making.literals.insert(&bodies.owner, literals);
        }
        loop {
            let gives: Vec<Gives> = (program.functions.iter())
                .map(|f| making.gives_of(f))
                .collect();
            if gives == making.gives {
                break;
            }
            making.gives = gives;
        }
        // A constructor puts together what it is given and nothing more:
        // no expression an author writes changes an entity.
        assert!(
            (program.bodies.iter())
                .all(|b| { (b.constructors(program)).all(|c| making.plain(c, &|_| true)) })
        );
        making
    }

    /// The same where only the dimensions in `asked` are followed.
    pub fn asking(&self, asked: &Parts) -> Making<'p> {
        Making {
            asked: Some(asked.clone()),
            ..self.clone()
        }
    }

    /// The `states` of each dimension of `entity`, as far as they are followed.
    fn shown(&self, entity: &str, states: &[Vec<usize>]) -> Vec<Vec<usize>> {
        let asked = |dim: usize| match &self.asked {
            Some(parts) => parts.contains(&Part::State(entity.to_string(), dim)),
            None => true,
        };
        (states.iter().enumerate())
            .map(|(dim, states)| match asked(dim) {
                true => states.clone(),
                false => vec![HIDDEN],
            })
            .collect()
    }

    /// Whether what `function` returns may have an entity that one of the
    /// arguments `given` tells of has.
    pub fn hands_on(&self, function: usize, mut given: impl Iterator<Item = bool>) -> bool {
        let gives = &self.gives[function];
        !gives.plain
            || gives
                .keeps
                .iter()
                .any(|keeps| given.next() == Some(true) && *keeps)
    }

    pub fn owned(&self, name: &str) -> &[Owned] {
        self.owned.get(name).map_or(&[], |lists| lists)
    }

    fn literal(&self, entity: &str, fields: &[Expr], start: &[Expr]) -> Literal {
        Literal {
            states: start.iter().map(Expr::states).collect(),
            sizes: (self.owned(entity).iter())
                .map(|(f, _)| match bare(&fields[*f]) {
                    Expr::List { items, .. } => Some(items.len()),
                    _ => None,
                })
                .collect(),
        }
    }

    /// The states an entity made outside an aggregate may be in, one by one.
    pub fn starts(&self, entity: &str) -> Vec<Tags> {
        let mut seen: HashSet<Tags> = HashSet::new();
        (self.ways(entity).iter())
            .flat_map(|states| choices(states))
            .filter(|tags| seen.insert(tags.clone()))
            .collect()
    }

    /// The same by the literals that make one: for each, the states of every
    /// dimension.
    pub fn ways(&self, entity: &str) -> Vec<Vec<Vec<usize>>> {
        let mut out: Vec<Vec<Vec<usize>>> = Vec::new();
        for (_, literal) in self.literals.get(entity).into_iter().flatten() {
            let states = self.shown(entity, &literal.states);
            if !out.contains(&states) {
                out.push(states);
            }
        }
        out
    }

    /// The name of the constructor `create` of [`By::Create`].
    pub fn constructor(&self, entity: &str, create: usize) -> &'p str {
        self.literals[entity][create].0
    }

    /// What the root `name` may be when it is made outside: by literal, its
    /// states and the entities in its lists; with `few`, one by one with at
    /// most that many in a list.
    fn born(
        &self,
        name: &str,
        kinds: &[Rc<Kinds>],
        few: Option<usize>,
    ) -> Vec<(usize, Tags, Vec<Counts>)> {
        let mut out = Vec::new();
        for (k, (_, literal)) in self.literals[name].iter().enumerate() {
            let counts: Vec<Vec<Counts>> = (self.owned(name).iter().zip(&literal.sizes).zip(kinds))
                .map(|(((_, entity), size), kinds)| {
                    let starts = self.starts(entity);
                    match (few, size) {
                        (None, size) => start_counts(kinds, &starts, *size),
                        (Some(few), Some(size)) if *size > few => Vec::new(),
                        (Some(_), Some(size)) => start_counts(kinds, &starts, Some(*size)),
                        (Some(few), None) => (0..=few)
                            .flat_map(|size| start_counts(kinds, &starts, Some(size)))
                            .collect(),
                    }
                })
                .collect();
            let lists = choices(&counts);
            for tags in choices(&self.shown(name, &literal.states)) {
                out.extend(lists.iter().map(|lists| (k, tags.clone(), lists.clone())));
            }
        }
        out
    }

    /// What `f` does with entities, by what the functions it calls do.
    fn gives_of(&self, f: &Function) -> Gives {
        Gives {
            plain: self.plain(f, &|_| true),
            keeps: (0..f.params.len())
                .map(|p| !self.plain(f, &|q| q != p))
                .collect(),
        }
    }

    /// Whether `f` gives a value made outside when the parameters `param`
    /// were.
    fn plain(&self, f: &Function, param: &dyn Fn(usize) -> bool) -> bool {
        let param = |p: usize| param(p) || self.data(&f.params[p].ty);
        let param = &param;
        let mut strange = HashSet::new();
        loop {
            let slot = |k: usize| !strange.contains(&k);
            let mut found = Vec::new();
            let mut plain = true;
            each(&f.body, &mut |s| match s {
                FnStmt::Return(e) => plain &= self.outside(e, param, &slot),
                FnStmt::Let { slot: k, value } if !self.outside(value, param, &slot) => {
                    found.push(*k);
                }
                _ => {}
            });
            let before = strange.len();
            strange.extend(found);
            if strange.len() == before {
                return plain;
            }
        }
    }

    /// The fields of the aggregate or entity `name`, and its states.
    pub fn fields(&self, name: &str) -> &'p [Field] {
        let of = self.program.aggregates.iter().find(|a| a.name == name);
        let entity = || self.program.entities.iter().find(|e| e.name == name);
        of.map(|a| &a.fields[..])
            .or_else(|| Some(&entity()?.fields[..]))
            .expect("a declaration")
    }

    pub fn dims(&self, name: &str) -> &'p [Dimension] {
        let of = self.program.aggregates.iter().find(|a| a.name == name);
        let entity = || self.program.entities.iter().find(|e| e.name == name);
        of.map(|a| &a.dims[..])
            .or_else(|| Some(&entity()?.dims[..]))
            .expect("a declaration")
    }

    /// The type of what `e` reads, when `e` reads a part of another value.
    fn part<'e>(&'e self, e: &'e Expr) -> Option<&'e Ty> {
        let program = self.program;
        Some(match e {
            Expr::Field { value, field, .. } => &program.values[*value].fields[*field].ty,
            Expr::AggregateField {
                aggregate: owner,
                field,
                ..
            }
            | Expr::EntityField {
                entity: owner,
                field,
                ..
            } => &self.fields(owner)[*field].ty,
            Expr::StateField {
                entity,
                dim,
                state,
                index,
                ..
            } => &self.dims(entity)[*dim].states[*state].fields[*index].ty,
            Expr::ListAt { element, .. } => element,
            Expr::Call { function, .. } => &program.functions[*function].result,
            _ => return None,
        })
    }

    /// Whether no value of type `ty` has an entity in it.
    fn data(&self, ty: &Ty) -> bool {
        within(self.program, ty, &|_| true).is_none()
    }

    /// Whether `e` makes its value outside the root: of nothing but values
    /// made there, and with no change of an entity.
    pub fn outside(
        &self,
        e: &Expr,
        param: &dyn Fn(usize) -> bool,
        slot: &dyn Fn(usize) -> bool,
    ) -> bool {
        let sub = |e: &Expr| self.outside(e, param, slot);
        // A value without an entity in it, whatever it was read from.
        if self.part(e).is_some_and(|ty| self.data(ty)) {
            return true;
        }
        match e {
            Expr::Param(p) => param(*p),
            Expr::Let(k) => slot(*k),
            Expr::Bool(_)
            | Expr::Int(_)
            | Expr::Text(_)
            | Expr::Dec(_)
            | Expr::None { .. }
            | Expr::Neg { .. }
            | Expr::Arith { .. }
            | Expr::Order { .. }
            | Expr::TextBefore { .. }
            | Expr::Equal { .. }
            | Expr::Not(_)
            | Expr::Length(_)
            | Expr::Trim(_)
            | Expr::ListCount(_)
            | Expr::And(..)
            | Expr::Or(..)
            | Expr::Implies(..)
            | Expr::Remainder(..)
            | Expr::IsInt(_)
            | Expr::ToInt(..)
            | Expr::Join(_)
            | Expr::IsNone(_)
            | Expr::IsCase { .. }
            | Expr::Distinct { .. }
            | Expr::EntityState { .. }
            | Expr::ListFind { .. }
            | Expr::ListAll { .. }
            | Expr::ForEvery { .. } => true,
            Expr::EntityWith { .. } | Expr::EntityMove { .. } | Expr::ListUpdate { .. } => false,
            Expr::ListAt { of, .. } | Expr::ListRemoveAt { of, .. } => sub(of),
            Expr::Choose {
                then, otherwise, ..
            } => sub(then) && sub(otherwise),
            Expr::Call { function, args, .. } => {
                let gives = &self.gives[*function];
                gives.plain && (gives.keeps.iter().zip(args)).all(|(keeps, arg)| !keeps || sub(arg))
            }
            Expr::Entity {
                entity,
                fields,
                start,
                ..
            } => {
                let literal = self.literal(entity, fields, start);
                (self.literals.get(entity.as_str()))
                    .is_some_and(|known| known.iter().any(|(_, l)| *l == literal))
                    && fields.iter().all(sub)
                    && start.iter().all(sub)
            }
            Expr::ListMap { of, item, .. } | Expr::Once { of, item, .. } => {
                let of = sub(of);
                self.outside(item, &|p| if p == 0 { of } else { param(p - 1) }, slot)
            }
            _ => e.children().into_iter().all(sub),
        }
    }

    /// What is known of the value of `e`.
    fn eval(&self, here: &Here<'_>, e: &Expr) -> Known {
        let sub = |e: &Expr| self.eval(here, e);
        let list = |e: &Expr| {
            let (of, field) = entity_field(e)?;
            if sub(of) != Known::Root {
                return None;
            }
            Some((here.state?, here.lists.iter().position(|f| *f == field)?))
        };
        let tags = |e: &Expr| self.tags(here, &sub(e));
        match e {
            Expr::Bool(b) => Known::Bool(*b),
            Expr::Int(n) => Known::Int(*n),
            Expr::At { of, .. } => sub(of),
            Expr::Param(p) => here.params.get(*p).cloned().unwrap_or(Known::Nothing),
            Expr::Let(k) => here.slots.get(*k).cloned().unwrap_or(Known::Nothing),
            Expr::Not(e) => opposite(sub(e)),
            Expr::And(a, b) => both(sub(a), sub(b)),
            Expr::Or(a, b) => either(sub(a), sub(b)),
            Expr::Implies(a, b) => either(opposite(sub(a)), sub(b)),
            Expr::Equal { left, right, .. } => match (sub(left), sub(right)) {
                (Known::Int(a), Known::Int(b)) => Known::Bool(a == b),
                (Known::Bool(a), Known::Bool(b)) => Known::Bool(a == b),
                (open @ Known::Open(..), _) | (_, open @ Known::Open(..)) => open,
                _ => Known::Nothing,
            },
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => match sub(cond) {
                Known::Bool(true) => sub(then),
                Known::Bool(false) => sub(otherwise),
                open @ Known::Open(..) => open,
                _ => {
                    let (a, b) = (sub(then), sub(otherwise));
                    if a == b { a } else { Known::Nothing }
                }
            },
            Expr::EntityState { of, dim, .. } => match tags(of) {
                Some(tags) if tags[*dim] != HIDDEN => Known::Int(tags[*dim] as i64),
                _ => Known::Nothing,
            },
            // Setting fields moves nothing.
            Expr::EntityWith { of, .. } => tags(of).map_or(Known::Nothing, Known::Entity),
            Expr::EntityMove {
                of, dim, target, ..
            } => match tags(of) {
                Some(mut tags) => {
                    move_to(&mut tags, *dim, *target);
                    Known::Entity(tags)
                }
                None => Known::Nothing,
            },
            Expr::Once { .. } => sub(&e.unfolded()),
            Expr::ListAll { of, item, .. } => match list(of) {
                Some((state, l)) => over(
                    true,
                    l,
                    state.present(l).into_iter().map(|(t, there)| {
                        let mut params = vec![Known::Entity(t.clone())];
                        params.extend_from_slice(here.params);
                        let here = Here {
                            params: &params,
                            ..*here
                        };
                        (t, there, self.eval(&here, item))
                    }),
                ),
                None => Known::Nothing,
            },
            Expr::Call { function, args, .. } => {
                let Some((of, given)) = args.split_first() else {
                    return Known::Nothing;
                };
                match (self.quantifiers.get(function), list(of)) {
                    (Some(_), Some((state, l))) => {
                        // The root is an entity to what is called.
                        let seen = |e: &Expr| match sub(e) {
                            Known::Root => Known::Entity(state.tags.clone()),
                            other => other,
                        };
                        let given: Vec<Known> = given.iter().map(seen).collect();
                        self.quantified(*function, (l, state.present(l)), &given)
                    }
                    _ => Known::Nothing,
                }
            }
            Expr::ListAt { of, position, .. } => match (list(of), sub(position)) {
                (Some((state, l)), Known::Position(j)) => match &state.foci[j] {
                    Some(focus) if focus.list == l => Known::Entity(focus.tags.clone()),
                    _ => Known::Nothing,
                },
                _ => Known::Nothing,
            },
            _ => Known::Nothing,
        }
    }

    /// `all` or `any`, the function `function`, over the entities of an
    /// owned list ([`State::present`]).
    fn quantified(
        &self,
        function: usize,
        (list, present): (usize, Vec<(Tags, bool)>),
        given: &[Known],
    ) -> Known {
        let (every, test, held) = self.quantifiers[&function];
        let [FnStmt::Return(test)] = &self.program.functions[test].body[..] else {
            return Known::Nothing;
        };
        let held: Vec<Known> = (held.iter())
            .map(|e| match bare(e) {
                Expr::Param(k) => given.get(k - 1).cloned().unwrap_or(Known::Nothing).apart(),
                _ => Known::Nothing,
            })
            .collect();
        over(
            every,
            list,
            present.into_iter().map(|(t, there)| {
                let mut params = vec![Known::Entity(t.clone())];
                params.extend(held.iter().cloned());
                let here = Here {
                    state: None,
                    params: &params,
                    slots: &[],
                    lists: &[],
                };
                (t, there, self.eval(&here, test).apart())
            }),
        )
    }

    /// The states an entity with this value is known to be in.
    fn tags(&self, here: &Here<'_>, value: &Known) -> Option<Tags> {
        match value {
            Known::Root => here.state.map(|s| s.tags.clone()),
            Known::Entity(tags) | Known::Born(tags) => Some(tags.clone()),
            _ => None,
        }
    }
}

impl State {
    /// The combinations of states entities of owned list `l` may be in, and
    /// whether one is there for sure.
    pub fn present(&self, l: usize) -> Vec<(Tags, bool)> {
        let mut out: BTreeMap<Tags, bool> = BTreeMap::new();
        for (tags, number) in self.lists[l].rest.iter().chain(self.lists[l].done.iter()) {
            *out.entry(tags).or_default() |= number & NONE == 0;
        }
        for focus in self.foci.iter().flatten().filter(|f| f.list == l) {
            out.insert(focus.tags.clone(), true);
        }
        out.into_iter().collect()
    }

    /// How many entities are in owned list `l`, where at most two are
    /// ([`Checker::few`]).
    fn size(&self, l: usize) -> usize {
        let Entities { rest, done } = &self.lists[l];
        let each = rest.iter().chain(done.iter());
        let there: usize = each.map(|(_, n)| if n == ONE { 1 } else { 2 }).sum();
        there + (self.foci.iter().flatten().filter(|f| f.list == l)).count()
    }

    /// The state in parts: where no entity in the states `tags` is in owned
    /// list `l`, and where one is.
    fn split(&self, l: usize, tags: &Tags) -> impl Iterator<Item = State> {
        let Entities { rest, done } = &self.lists[l];
        let (rest, done) = (rest.number(tags), done.number(tags));
        let some = ONE | MORE;
        [
            (rest & NONE, done & NONE),
            (rest & some, done),
            (rest & NONE, done & some),
        ]
        .into_iter()
        .filter(|(rest, done)| *rest != 0 && *done != 0)
        .map(move |(rest, done)| {
            let mut part = self.clone();
            part.lists[l].rest.set(tags, rest);
            part.lists[l].done.set(tags, done);
            part
        })
    }

    /// The numbers of two states that are the same but for those.
    fn numbers<'s>(&'s self, other: &'s State) -> impl Iterator<Item = (&'s Counts, &'s Counts)> {
        (self.lists.iter().zip(&other.lists))
            .flat_map(|(a, b)| [(&a.rest, &b.rest), (&a.done, &b.done)])
    }

    /// Whether `other`, the same but for numbers, is all this one is.
    fn within(&self, other: &State) -> bool {
        self.numbers(other).all(|(a, b)| a.within(b))
    }

    /// This one and `other`, the same but for numbers, as one state, where
    /// that says neither more nor less: they differ in one number.
    fn join(&self, other: &State) -> Option<State> {
        let mut found = None;
        for (k, (a, b)) in self.numbers(other).enumerate() {
            if let Some(counts) = a.differs(b).ok()?
                && found.replace((k, counts)).is_some()
            {
                return None;
            }
        }
        let (k, counts) = found?;
        let mut both = self.clone();
        *both.lists[k / 2].counts(k % 2 == 1) = counts;
        Some(both)
    }

    /// This one and `other`, the same but for numbers, as one state that may
    /// say less than the two.
    fn or(&self, other: &State) -> State {
        let mut both = self.clone();
        for (mine, other) in both.lists.iter_mut().zip(&other.lists) {
            mine.rest = mine.rest.or(&other.rest);
            mine.done = mine.done.or(&other.done);
        }
        both
    }

    fn set_slot(&mut self, slot: usize, value: Known) {
        if self.slots.len() <= slot {
            self.slots.resize(slot + 1, Known::Nothing);
        }
        self.slots[slot] = value;
    }

    fn forget(&mut self, value: &Known) {
        for slot in &mut self.slots {
            if slot == value {
                *slot = Known::Nothing;
            }
        }
    }

    /// An entity in states `tags` comes into focus, leaving the
    /// others as `left`.
    fn enter(&mut self, list: usize, done: bool, tags: &Tags, left: Counts) -> usize {
        let free = self.foci.iter().position(Option::is_none);
        let j = free.unwrap_or(self.foci.len());
        *self.lists[list].counts(done) = left;
        let focus = Some(Focus {
            list,
            tags: tags.clone(),
            done,
        });
        match free {
            Some(j) => self.foci[j] = focus,
            None => self.foci.push(focus),
        }
        self.forget(&Known::Position(j));
        j
    }

    /// The entity in focus `j` goes back among the others.
    fn leave(&mut self, j: usize) {
        if let Some(focus) = self.foci[j].take() {
            let counts = self.lists[focus.list].counts(focus.done);
            counts.add(&focus.tags, ONE);
        }
    }

    /// Every entity of `list` that may be the one looked for: its position
    /// in `slot`. `few` is as for [`without_one`].
    fn picks(&self, list: usize, slot: usize, few: bool) -> Vec<State> {
        let mut out = Vec::new();
        for (j, focus) in self.foci.iter().enumerate() {
            if focus.as_ref().is_some_and(|f| f.list == list) {
                let mut next = self.clone();
                next.set_slot(slot, Known::Position(j));
                out.push(next);
            }
        }
        for done in [false, true] {
            let counts = match done {
                true => &self.lists[list].done,
                false => &self.lists[list].rest,
            };
            for (tags, _) in counts.iter() {
                let mut next = self.clone();
                let j = next.enter(list, done, &tags, without_one(counts, &tags, few));
                next.set_slot(slot, Known::Position(j));
                out.push(next);
            }
        }
        out
    }

    /// The next round of the loop over `list`: any entity it is not done
    /// with.
    fn rounds(&self, list: usize, slot: usize, few: bool) -> Vec<State> {
        let mut out = self.picks(list, slot, few);
        out.retain_mut(|next| {
            let Known::Position(j) = next.slots[slot] else {
                unreachable!("a position was put there")
            };
            let focus = next.foci[j].as_mut().expect("in focus");
            !std::mem::replace(&mut focus.done, true)
        });
        out
    }

    /// Forgets every slot that is not in `live`: what is no longer read
    /// makes no difference, so states that differ in it are one.
    fn keep(&mut self, live: &Slots) {
        for (slot, known) in self.slots.iter_mut().enumerate() {
            if !live.contains(&slot) {
                *known = Known::Nothing;
            }
        }
        self.tidy();
        self.trim();
    }

    /// What says nothing at the end is left out, so that equal states are
    /// written the same.
    fn trim(&mut self) {
        while self.slots.last() == Some(&Known::Nothing) {
            self.slots.pop();
        }
        while self.foci.last() == Some(&None) {
            self.foci.pop();
        }
    }

    /// Every entity in focus that no slot names goes back among the others.
    fn tidy(&mut self) {
        for j in 0..self.foci.len() {
            if !self.slots.contains(&Known::Position(j)) {
                self.leave(j);
            }
        }
    }

    /// The state between actions.
    fn rest(mut self) -> State {
        self.slots.clear();
        self.tidy();
        self.foci.clear();
        self.walked.clear();
        self
    }

    fn unwalked(&self, list: usize) -> bool {
        self.lists[list].done.is_none()
            && !self.foci.iter().flatten().any(|f| f.list == list && f.done)
    }

    /// Whether the loop over `list` may be done with every entity.
    fn walked(&self, list: usize) -> bool {
        self.lists[list].rest.may_be_none()
            && !self
                .foci
                .iter()
                .flatten()
                .any(|f| f.list == list && !f.done)
    }
}

/// Whether `e` is a change of the root's own, in one way or another.
fn changes_root(e: &Expr) -> bool {
    match bare(e) {
        Expr::Choose {
            then, otherwise, ..
        } => changes_root(then) && changes_root(otherwise),
        Expr::EntityMove { .. } | Expr::EntityWith { .. } => true,
        _ => false,
    }
}

/// How a loop walks.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Walk {
    /// Over integers that are no positions of an owned list.
    Free,
    /// Over an owned list that a loop around it walks: any entity.
    Any(usize),
    /// Over an owned list: each entity once.
    Once(usize),
}

/// The checker gave up: there are more ways to go than it tries, or a body
/// has something it cannot follow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lost {
    Long,
    Unread,
}

/// A body as the checker runs it.
pub struct Act {
    pub body: Vec<FnStmt>,
    pub params: Vec<Ty>,
    pub slots: Vec<Ty>,
    /// Every choice of what may be known of its arguments, after its
    /// aggregate.
    pub givens: Vec<Vec<Known>>,
    /// Whether it changes nothing that is followed.
    pub idle: bool,
}

/// The ways a block may end.
#[derive(Default)]
struct Ends {
    next: Vec<State>,
    returned: Vec<(State, Known)>,
}

/// Runs bodies with one root.
pub struct Checker<'m, 'p> {
    pub making: &'m Making<'p>,
    /// The entity or aggregate the root is.
    pub root: &'p str,
    lists: Vec<usize>,
    /// Per owned list.
    kinds: Vec<Rc<Kinds>>,
    born: Vec<(usize, Tags, Vec<Counts>)>,
    /// Whether the root is one entity of an aggregate, so that one made
    /// outside may take its place.
    tracked: bool,
    /// How many lines it runs before it gives up.
    pub fuel: usize,
    /// At most this many entities in a list, each known one by one: the
    /// states found are then only some, and each is one that the calls that
    /// gave it leave.
    few: Option<usize>,
    /// Per loop over an owned list, by its place: what a round makes of its
    /// entity (`Checker::each`).
    each: HashMap<(*const FnStmt, Vec<Known>, State), Option<Ways>>,
    /// The slots read of what an action leaves.
    kept: Slots,
    /// Per block, by its place, and the slots read after it: [`live`].
    live: HashMap<(*const FnStmt, Slots), Rc<[Slots]>>,
    passed: Passed,
}

type Slots = BTreeSet<usize>;

/// The states one run of a body has been in, per statement and per loop
/// between its rounds, by the statement's place. What follows from a state
/// there is always the same, so it is worked out once, however many loops
/// come by it.
#[derive(Default)]
struct Passed {
    before: HashMap<*const FnStmt, States>,
    between: HashMap<(*const FnStmt, Walk, Vec<usize>), States>,
}

/// How many states that differ in nothing but numbers are kept as they are.
/// Where there are more, two become one that says less: which entities are
/// there at the same time matters to few of so many.
const MANY: usize = 32;

/// States, as few as say the same.
#[derive(Default)]
struct States {
    /// By [`States::alike`].
    alike: HashMap<State, Vec<State>>,
    /// Two that differ in one number stay two.
    apart: bool,
}

impl States {
    fn new(apart: bool) -> States {
        States {
            apart,
            ..States::default()
        }
    }

    /// What a state is without its numbers; with them where each is apart.
    fn alike(&self, state: &State) -> State {
        if self.apart {
            return state.clone();
        }
        State {
            tags: state.tags.clone(),
            lists: Vec::new(),
            foci: state.foci.clone(),
            slots: state.slots.clone(),
            walked: state.walked.clone(),
        }
    }

    /// Adds a state, together with those it can be one with. `None` when
    /// it was there.
    fn add(&mut self, mut state: State) -> Option<State> {
        let alike = self.alike.entry(self.alike(&state)).or_default();
        if alike.iter().any(|known| state.within(known)) {
            return None;
        }
        if self.apart {
            alike.push(state.clone());
            return Some(state);
        }
        loop {
            alike.retain(|known| !known.within(&state));
            match alike.iter().find_map(|known| state.join(known)) {
                Some(both) => state = both,
                None => match (alike.len() >= MANY).then(|| alike.swap_remove(0)) {
                    Some(known) => state = state.or(&known),
                    None => break,
                },
            }
        }
        alike.push(state.clone());
        Some(state)
    }

    /// The state that `state`, which was added, is part of by now.
    fn whole(&self, state: &State) -> Option<&State> {
        let alike = self.alike.get(&self.alike(state))?;
        alike.iter().find(|known| state.within(known))
    }

    /// Whether `state`, which was added, is not part of one added later.
    fn has(&self, state: &State) -> bool {
        let alike = self.alike.get(&self.alike(state));
        alike.is_some_and(|alike| alike.contains(state))
    }
}

/// What a round may leave its entity in.
type Ways = Rc<[Tags]>;

/// The same states, as few as can be, with what is known of the slots `live`.
fn fewest(states: Vec<State>, live: &Slots, apart: bool) -> Vec<State> {
    let mut all = States::new(apart);
    let mut out: Vec<State> = (states.into_iter())
        .filter_map(|mut state| {
            state.keep(live);
            all.add(state)
        })
        .collect();
    if out.len() > 1 {
        out.retain(|state| all.has(state));
    }
    out
}

impl<'m, 'p> Checker<'m, 'p> {
    pub fn new(
        making: &'m Making<'p>,
        root: &'p str,
        tracked: bool,
        fuel: usize,
        few: Option<usize>,
    ) -> Self {
        let kinds: Vec<_> = (making.owned(root).iter()).map(|_| Rc::default()).collect();
        Checker {
            making,
            root,
            lists: making.owned(root).iter().map(|(f, _)| *f).collect(),
            born: making.born(root, &kinds, few),
            kinds,
            tracked,
            fuel,
            few,
            each: HashMap::new(),
            kept: if tracked {
                [track::ENTITY, track::THERE, track::at(0)].into()
            } else {
                [0].into()
            },
            live: HashMap::new(),
            passed: Passed::default(),
        }
    }

    /// Takes the fuel for a line run from `states`: more where there are many
    /// combinations of states.
    fn spend(&mut self, states: &[State]) -> Result<(), Lost> {
        let known = |s: &State| {
            s.lists
                .iter()
                .map(|l| l.rest.size() + l.done.size())
                .sum::<usize>()
        };
        let cost = states.iter().map(|s| 1 + known(s) / 64).sum();
        self.fuel = self.fuel.checked_sub(cost).ok_or(Lost::Long)?;
        Ok(())
    }

    /// The states of a root just made, with the constructor (an index into
    /// its literals).
    fn first(&self) -> Vec<(usize, State)> {
        (self.born.iter())
            .map(|(create, tags, lists)| {
                let state = State {
                    tags: tags.clone(),
                    lists: (lists.iter())
                        .map(|rest| Entities {
                            rest: rest.clone(),
                            done: Counts::none(rest.kinds()),
                        })
                        .collect(),
                    ..State::default()
                };
                (*create, state)
            })
            .collect()
    }

    fn here<'s>(&'s self, state: &'s State, params: &'s [Known]) -> Here<'s> {
        Here {
            state: Some(state),
            params,
            slots: &state.slots,
            lists: &self.lists,
        }
    }

    fn eval(&self, state: &State, params: &[Known], e: &Expr) -> Known {
        self.making.eval(&self.here(state, params), e)
    }

    /// `state` in parts, in each of which it is known who is there as far as
    /// `e` depends on it, with what is known of `e`.
    fn parts(&self, state: State, params: &[Known], e: &Expr) -> Vec<(State, Known)> {
        match self.eval(&state, params, e) {
            Known::Open(list, tags) => (state.split(list, &tags))
                .flat_map(|part| self.parts(part, params, e))
                .collect(),
            known => vec![(state, known)],
        }
    }

    /// Of an invariant, read on the root as parameter 0: whether it is false
    /// in some of `state`, and whether it is in all of it.
    pub fn broken(&self, state: &State, rule: &Expr) -> (bool, bool) {
        let parts = self.parts(state.clone(), &[Known::Root], rule);
        let mut each = parts.iter().map(|(_, known)| *known == Known::Bool(false));
        (each.clone().any(|b| b), each.all(|b| b))
    }

    /// The same of a rule of the entities of owned list `list`: whether it is
    /// false of one that may be there, and whether of one that is.
    pub fn broken_in(&self, state: &State, list: usize, rule: &Expr) -> (bool, bool) {
        let mut out = (false, false);
        for (tags, there) in state.present(list) {
            let here = Here {
                state: None,
                params: &[Known::Entity(tags)],
                slots: &[],
                lists: &[],
            };
            if self.making.eval(&here, rule) == Known::Bool(false) {
                out = (true, out.1 || there);
            }
        }
        out
    }

    /// The entity `e` gives when it is made outside the root.
    fn made(&self, act: &Act, state: &State, params: &[Known], e: &Expr) -> Option<Option<String>> {
        let known = |of: &[Known], k: usize| of.get(k).is_some_and(Known::is_made);
        let outside = self
            .making
            .outside(e, &|p| known(params, p), &|k| known(&state.slots, k));
        outside.then(|| match self.ty(act, e) {
            Some(Ty::EntityRef(name)) => Some(name),
            _ => None,
        })
    }

    /// The type of an expression, where it may be an entity or hold one.
    fn ty(&self, act: &Act, e: &Expr) -> Option<Ty> {
        let program = self.making.program;
        let fields = |entity: &str| {
            let entities = program.entities.iter().map(|e| (&e.name, &e.fields));
            let aggregates = program.aggregates.iter().map(|a| (&a.name, &a.fields));
            entities.chain(aggregates).find(|(n, _)| *n == entity)
        };
        let inner = |ty: Ty| match ty {
            Ty::List(of) | Ty::Option(of) => Some(*of),
            _ => None,
        };
        match e {
            Expr::Param(p) => act.params.get(*p).cloned(),
            Expr::Let(k) => act.slots.get(*k).cloned(),
            Expr::At { of, .. } => self.ty(act, of),
            Expr::Field { value, field, .. } => {
                Some(program.values[*value].fields[*field].ty.clone())
            }
            Expr::EntityField { entity, field, .. }
            | Expr::AggregateField {
                aggregate: entity,
                field,
                ..
            } => Some(fields(entity)?.1[*field].ty.clone()),
            Expr::Entity { entity, .. }
            | Expr::EntityWith { entity, .. }
            | Expr::EntityMove { entity, .. } => Some(Ty::EntityRef(entity.clone())),
            Expr::List { element, .. } | Expr::ListAppend { element, .. } => {
                Some(Ty::List(Box::new(element.clone())))
            }
            Expr::ListAt { element, .. } => Some(element.clone()),
            Expr::ListRemoveAt { of, .. } => self.ty(act, of),
            Expr::Some(e) => Some(Ty::Option(Box::new(self.ty(act, e)?))),
            Expr::None { of } => Some(Ty::Option(Box::new(of.clone()))),
            Expr::Held(e) => inner(self.ty(act, e)?),
            Expr::Else { of, keep, .. } => {
                let of = self.ty(act, of)?;
                if *keep { Some(of) } else { inner(of) }
            }
            Expr::Call { function, .. } => Some(program.functions[*function].result.clone()),
            Expr::Choose { then, .. } => self.ty(act, then),
            Expr::Once { .. } => self.ty(act, &e.unfolded()),
            Expr::CaseOf { of, case, .. } => match self.ty(act, of)? {
                Ty::Choice(name) => {
                    let choice = program.choices.iter().find(|c| c.name == name)?;
                    Some(choice.cases[*case].clone())
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// What is known of a value, with whether it was made outside the root.
    fn value(&self, act: &Act, state: &State, params: &[Known], e: &Expr) -> Known {
        match self.eval(state, params, e) {
            Known::Nothing => match self.made(act, state, params, e) {
                Some(_) => Known::Made,
                None => Known::Nothing,
            },
            Known::Entity(tags) => match self.made(act, state, params, e) {
                Some(Some(_)) => Known::Born(tags),
                _ => Known::Entity(tags),
            },
            known => known,
        }
    }

    /// The owned list `e` is.
    fn list(&self, state: &State, params: &[Known], e: &Expr) -> Option<usize> {
        let (of, field) = entity_field(e)?;
        if self.eval(state, params, of) != Known::Root {
            return None;
        }
        self.lists.iter().position(|f| *f == field)
    }

    /// `let slot = value`: every state it may give.
    fn assign(
        &self,
        act: &Act,
        mut state: State,
        params: &[Known],
        slot: usize,
        value: &Expr,
    ) -> Result<Vec<State>, Lost> {
        let root = |e: &Expr| self.eval(&state, params, e) == Known::Root;
        let value = bare(value);
        match value {
            // One of several new values of the root.
            Expr::Choose {
                cond,
                then,
                otherwise,
            } if slot == 0 && changes_root(value) => {
                let mut out = Vec::new();
                for (state, known) in self.parts(state, params, cond) {
                    for (e, not) in [(then, false), (otherwise, true)] {
                        if known == Known::Bool(not) {
                            continue;
                        }
                        for new in self.assign(act, state.clone(), params, slot, e)? {
                            if !out.contains(&new) {
                                out.push(new);
                            }
                        }
                    }
                }
                return Ok(out);
            }
            Expr::ListFind { of, .. } => {
                if let Some(l) = self.list(&state, params, of) {
                    let mut out = state.picks(l, slot, self.few.is_some());
                    state.set_slot(slot, Known::Int(-1));
                    out.insert(0, state);
                    return Ok(out);
                }
            }
            Expr::EntityMove {
                of, dim, target, ..
            } if root(of) => {
                move_to(&mut state.tags, *dim, *target);
                state.forget(&Known::Root);
                state.set_slot(slot, Known::Root);
                return Ok(vec![state]);
            }
            Expr::EntityWith { of, fields, .. } if root(of) => {
                let mut out = self.with(act, state, params, fields)?;
                for state in &mut out {
                    state.forget(&Known::Root);
                    state.set_slot(slot, Known::Root);
                }
                return Ok(out);
            }
            _ => {}
        }
        // The entity followed is another one from here on.
        if slot == 0
            && self.tracked
            && self.made(act, &state, params, value) == Some(Some(self.root.to_string()))
        {
            if !state.walked.is_empty() {
                return Err(Lost::Unread);
            }
            let here = self.here(&state, params);
            let tags = self.making.tags(&here, &self.eval(&state, params, value));
            return Ok((self.first().into_iter())
                .filter(|(_, first)| tags.as_ref().is_none_or(|t| *t == first.tags))
                .map(|(_, mut first)| {
                    first.slots = (state.slots.iter())
                        .map(|k| match k {
                            Known::Root | Known::Position(_) => Known::Nothing,
                            k => k.clone(),
                        })
                        .collect();
                    first.set_slot(0, Known::Root);
                    first
                })
                .collect());
        }
        Ok((self.parts(state, params, value).into_iter())
            .map(|(mut state, _)| {
                let known = self.value(act, &state, params, value);
                state.set_slot(slot, known);
                state
            })
            .collect())
    }

    /// The root with fields set: no owned list, or one change of one.
    fn with(
        &self,
        act: &Act,
        mut state: State,
        params: &[Known],
        fields: &[(usize, Expr)],
    ) -> Result<Vec<State>, Lost> {
        let owned = |f: usize| self.lists.iter().position(|l| *l == f);
        let Some(field) = fields.iter().find_map(|(f, _)| owned(*f)) else {
            return Ok(vec![state]);
        };
        let [(_, change)] = fields else {
            return Err(Lost::Unread);
        };
        let same = |of: &Expr| self.list(&state, params, of) == Some(field);
        let in_parts = |list: usize, tags: &Tags| {
            let mut out = Vec::new();
            for part in state.split(list, tags) {
                out.extend(self.with(act, part, params, fields)?);
            }
            Ok(out)
        };
        match bare(change) {
            Expr::ListUpdate { of, position, item } if same(of) => {
                let Known::Position(j) = self.eval(&state, params, position) else {
                    return Err(Lost::Unread);
                };
                let focus = state.foci[j].as_ref().filter(|f| f.list == field);
                let mut inner = vec![Known::Entity(focus.ok_or(Lost::Unread)?.tags.clone())];
                inner.extend_from_slice(params);
                let mut ways = Vec::new();
                self.ways(&state, &inner, item, &mut ways);
                let mut out: Vec<State> = Vec::new();
                for known in &ways {
                    if let Known::Open(list, tags) = known {
                        return in_parts(*list, tags);
                    }
                    let tags = (self.making.tags(&self.here(&state, &inner), known))
                        .ok_or(Lost::Unread)?;
                    let mut state = state.clone();
                    state.foci[j].as_mut().expect("in focus").tags = tags;
                    if !out.contains(&state) {
                        out.push(state);
                    }
                }
                Ok(out)
            }
            Expr::ListAppend { of, item, .. } if same(of) && !state.walked.contains(&field) => {
                if self.few.is_some_and(|few| state.size(field) >= few) {
                    return Ok(Vec::new());
                }
                let known = self.eval(&state, params, item);
                if let Known::Open(list, tags) = &known {
                    return in_parts(*list, tags);
                }
                let starts = match self.making.tags(&self.here(&state, params), &known) {
                    Some(tags) => vec![tags],
                    None => {
                        let entity = &self.making.owned(self.root)[field].1;
                        if self.made(act, &state, params, item) != Some(Some(entity.clone())) {
                            return Err(Lost::Unread);
                        }
                        self.making.starts(entity)
                    }
                };
                Ok((starts.into_iter())
                    .map(|tags| {
                        let mut state = state.clone();
                        state.lists[field].rest.add(&tags, ONE);
                        state
                    })
                    .collect())
            }
            Expr::ListRemoveAt { of, position, .. }
                if same(of) && !state.walked.contains(&field) =>
            {
                let Known::Position(j) = self.eval(&state, params, position) else {
                    return Err(Lost::Unread);
                };
                if state.foci[j].as_ref().is_none_or(|f| f.list != field) {
                    return Err(Lost::Unread);
                }
                // The others may have moved up.
                for other in 0..state.foci.len() {
                    let there = state.foci[other].as_ref();
                    if other != j && there.is_some_and(|f| f.list == field) {
                        state.leave(other);
                    }
                }
                state.foci[j] = None;
                Ok(vec![state])
            }
            _ => Err(Lost::Unread),
        }
    }

    /// What is known of each new value that the entity `e` may be, where it is
    /// one of several and not known which.
    fn ways(&self, state: &State, params: &[Known], e: &Expr, out: &mut Vec<Known>) {
        match (bare(e), self.eval(state, params, e)) {
            (
                Expr::Choose {
                    then, otherwise, ..
                },
                Known::Nothing,
            ) => {
                self.ways(state, params, then, out);
                self.ways(state, params, otherwise, out);
            }
            (_, known) => out.push(known),
        }
    }

    /// The slots read from each statement of `body` on.
    fn live(&mut self, body: &[FnStmt], after: &Slots) -> Result<Rc<[Slots]>, Lost> {
        let key = (body.as_ptr(), after.clone());
        if let Some(known) = self.live.get(&key) {
            return Ok(known.clone());
        }
        let found: Rc<[Slots]> = live(body, after, &self.kept).ok_or(Lost::Unread)?.into();
        self.live.insert(key, found.clone());
        Ok(found)
    }

    /// Every way `body` may end from `start`, on its own.
    fn whole(
        &mut self,
        act: &Act,
        start: State,
        params: &[Known],
        body: &[FnStmt],
        after: &Slots,
    ) -> Result<Ends, Lost> {
        let around = std::mem::take(&mut self.passed);
        let ends = self.block(act, vec![start], params, body, after);
        self.passed = around;
        ends
    }

    /// Every way `body` may end that was not found yet, from each of `states`, where the slots
    /// `after` are read after it.
    fn block(
        &mut self,
        act: &Act,
        states: Vec<State>,
        params: &[Known],
        body: &[FnStmt],
        after: &Slots,
    ) -> Result<Ends, Lost> {
        let live = self.live(body, after)?;
        let mut out = Ends {
            next: states,
            returned: Vec::new(),
        };
        for (at, s) in body.iter().enumerate() {
            let mut states = fewest(std::mem::take(&mut out.next), &live[at], self.few.is_some());
            let passed =
                (self.passed.before.entry(s)).or_insert_with(|| States::new(self.few.is_some()));
            states = (states.into_iter())
                .filter_map(|state| passed.add(state))
                .collect();
            self.spend(&states)?;
            match s {
                FnStmt::Let { slot, value } => {
                    for state in states {
                        out.next
                            .extend(self.assign(act, state, params, *slot, value)?);
                    }
                }
                FnStmt::Return(e) => {
                    for state in states {
                        out.returned.extend(self.parts(state, params, e));
                    }
                    break;
                }
                // The proofs say where one of these does not hold: here the
                // run goes on.
                FnStmt::Check { need, .. } if matches!(need.what, Needed::Kept { .. }) => {
                    out.next.extend(states);
                }
                FnStmt::Check { cond, .. } => {
                    for state in states {
                        let parts = self.parts(state, params, cond).into_iter();
                        let kept = parts.filter(|(_, known)| *known != Known::Bool(false));
                        out.next.extend(kept.map(|(state, _)| state));
                    }
                }
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let mut yes = Vec::new();
                    let mut no = Vec::new();
                    for state in states {
                        for (state, known) in self.parts(state, params, cond) {
                            match known {
                                Known::Bool(true) => yes.push(state),
                                Known::Bool(false) => no.push(state),
                                _ => {
                                    yes.push(state.clone());
                                    no.push(state);
                                }
                            }
                        }
                    }
                    for (states, branch) in [(yes, then), (no, otherwise)] {
                        let ends = self.block(act, states, params, branch, &live[at + 1])?;
                        out.next.extend(ends.next);
                        out.returned.extend(ends.returned);
                    }
                }
                FnStmt::Match { arms, .. } => {
                    for arm in arms {
                        let ends = self.block(act, states.clone(), params, arm, &live[at + 1])?;
                        out.next.extend(ends.next);
                        out.returned.extend(ends.returned);
                    }
                }
                FnStmt::For { slot, body, .. } => {
                    // A round is followed by another or by what comes after.
                    let mut after = live[at + 1].clone();
                    after.append(&mut self.live(body, &live[at + 1])?[0].clone());
                    after.remove(slot);
                    let ends = self.looped(act, states, params, s, &after)?;
                    out.next.extend(ends.next);
                    out.returned.extend(ends.returned);
                }
                // What a command does is not in the body of an action.
                _ => return Err(Lost::Unread),
            }
        }
        out.next = fewest(out.next, after, self.few.is_some());
        Ok(out)
    }

    /// What a round of the loop over `list` may make of an entity in states
    /// `tags`, when that is all it does and it reads no other entity of the
    /// list.
    fn each(
        &mut self,
        act: &Act,
        state: &State,
        params: &[Known],
        (list, slot): (usize, usize),
        tags: &Tags,
        (body, after): (&[FnStmt], &Slots),
    ) -> Result<Option<Ways>, Lost> {
        // The only entity of the list.
        let mut only = state.clone();
        only.lists[list] = Entities::none(&self.kinds[list]);
        for focus in &mut only.foci {
            focus.take_if(|f| f.list == list);
        }
        only.keep(after);
        let j = only.enter(list, true, tags, Counts::none(&self.kinds[list]));
        only.set_slot(slot, Known::Position(j));
        let key = (body.as_ptr(), params.to_vec(), only);
        if let Some(known) = self.each.get(&key) {
            return Ok(known.clone());
        }
        // The entity is looked at when the round is over.
        let mut after = after.clone();
        after.insert(slot);
        let ends = self.whole(act, key.2.clone(), params, body, &after)?;
        let mut ways: Option<Vec<Tags>> = ends.returned.is_empty().then(Vec::new);
        for mut state in ends.next {
            let there = state.foci.get(j).and_then(Option::as_ref);
            let tags = there.map(|f| f.tags.clone());
            let same = |state: &mut State, tags: &Tags| {
                let focus = state.foci[j].as_mut().expect("in focus");
                focus.tags.clone_from(tags);
                state.set_slot(slot, Known::Position(j));
                *state == key.2
            };
            let before = &key.2.foci[j].as_ref().expect("in focus").tags;
            ways = match (ways, tags) {
                (Some(mut ways), Some(tags)) if same(&mut state, before) => {
                    if !ways.contains(&tags) {
                        ways.push(tags);
                    }
                    Some(ways)
                }
                _ => None,
            };
        }
        let ways: Option<Ways> = ways.map(Rc::from);
        self.each.insert(key, ways.clone());
        Ok(ways)
    }

    /// A loop over the owned list `list` whose rounds have nothing to do
    /// with each other: what one round makes of an entity in each of the
    /// states there says what the loop makes of them all, in any order.
    /// `None` when they do have.
    fn apart(
        &mut self,
        act: &Act,
        state: &State,
        params: &[Known],
        (list, slot): (usize, usize),
        body: &[FnStmt],
        after: &Slots,
    ) -> Result<Option<Vec<State>>, Lost> {
        if self.few.is_some() || !alone(self.root, self.lists[list], slot, body) {
            return Ok(None);
        }
        let mut start = state.clone();
        start.walked.push(list);
        let rest = &state.lists[list].rest;
        let mut kinds: Vec<(Option<usize>, Tags, Number)> =
            rest.iter().map(|(tags, many)| (None, tags, many)).collect();
        for (j, focus) in state.foci.iter().enumerate() {
            if let Some(focus) = focus.as_ref().filter(|f| f.list == list) {
                kinds.push((Some(j), focus.tags.clone(), ONE));
            }
        }
        let mut first = state.clone();
        first.lists[list].rest.take();
        let mut states = vec![first];
        for (j, tags, many) in kinds {
            let Some(ways) = self.each(act, &start, params, (list, slot), &tags, (body, after))?
            else {
                return Ok(None);
            };
            let mut next = Vec::new();
            for state in &states {
                for numbers in spread(many, ways.len()) {
                    let mut state = state.clone();
                    for (tags, number) in ways.iter().zip(numbers).filter(|(_, n)| *n != NONE) {
                        match &mut j.and_then(|j| state.foci[j].as_mut()) {
                            Some(focus) => focus.tags.clone_from(tags),
                            None => state.lists[list].rest.add(tags, number),
                        }
                    }
                    next.push(state);
                }
            }
            let mut all = States::default();
            states = next.into_iter().filter_map(|s| all.add(s)).collect();
            states.retain(|state| all.has(state));
            self.spend(&states)?;
        }
        Ok(Some(states))
    }

    /// A loop from each of `states`.
    fn looped(
        &mut self,
        act: &Act,
        states: Vec<State>,
        params: &[Known],
        s: &FnStmt,
        after: &Slots,
    ) -> Result<Ends, Lost> {
        let FnStmt::For {
            slot,
            from,
            to,
            body,
            ..
        } = s
        else {
            return Err(Lost::Unread);
        };
        let mut out = Ends::default();
        // Those that walk alike go together: a state two of them come to is
        // gone on from once.
        let mut alike: Vec<(Walk, Vec<usize>, Vec<State>)> = Vec::new();
        for state in states {
            let walk = match walks(from, to).and_then(|l| self.list(&state, params, l)) {
                Some(l) if state.walked.contains(&l) => Walk::Any(l),
                Some(l) if state.unwalked(l) => Walk::Once(l),
                _ => Walk::Free,
            };
            if let Walk::Once(l) = walk
                && let Some(next) = self.apart(act, &state, params, (l, *slot), body, after)?
            {
                out.next.extend(next);
                continue;
            }
            let mut found = alike.iter_mut();
            match found.find(|(w, around, _)| *w == walk && *around == state.walked) {
                Some((_, _, states)) => states.push(state),
                None => alike.push((walk, state.walked.clone(), vec![state])),
            }
        }
        for (walk, around, states) in alike {
            let ends = self.rounds(act, (s, walk, around), states, params, (*slot, body), after)?;
            out.next.extend(ends.next);
            out.returned.extend(ends.returned);
        }
        Ok(out)
    }

    /// Those of `states` no round of the loop at `place` has ended in yet.
    fn unseen(
        &mut self,
        place: &(*const FnStmt, Walk, Vec<usize>),
        states: Vec<State>,
        after: &Slots,
    ) -> Vec<State> {
        let apart = self.few.is_some();
        let seen = (self.passed.between.entry(place.clone())).or_insert_with(|| States::new(apart));
        (fewest(states, after, apart).into_iter())
            .filter_map(|state| seen.add(state))
            .collect()
    }

    /// The rounds of a loop, until none gives a state that was not seen.
    fn rounds(
        &mut self,
        act: &Act,
        (s, walk, around): (&FnStmt, Walk, Vec<usize>),
        mut states: Vec<State>,
        params: &[Known],
        (slot, body): (usize, &[FnStmt]),
        after: &Slots,
    ) -> Result<Ends, Lost> {
        if let Walk::Once(l) = walk {
            for state in &mut states {
                state.walked.push(l);
            }
        }
        let mut out = Ends::default();
        let place = (std::ptr::from_ref(s), walk, around.clone());
        // Every state found is gone on from at the same time, so that a loop
        // inside finds what they have in common once.
        let mut todo = self.unseen(&place, states, after);
        while !todo.is_empty() {
            self.spend(&todo)?;
            let mut starts = Vec::new();
            for state in &todo {
                match walk {
                    Walk::Free => {
                        let mut next = state.clone();
                        next.set_slot(slot, Known::Made);
                        starts.push(next);
                    }
                    Walk::Any(l) => starts.extend(state.picks(l, slot, self.few.is_some())),
                    Walk::Once(l) => starts.extend(state.rounds(l, slot, self.few.is_some())),
                }
            }
            for mut end in std::mem::take(&mut todo) {
                if let Walk::Once(l) = walk {
                    if !end.walked(l) {
                        continue;
                    }
                    let list = &mut end.lists[l];
                    list.rest = list.done.take();
                    for focus in end.foci.iter_mut().flatten() {
                        focus.done &= focus.list != l;
                    }
                    end.walked.clone_from(&around);
                }
                out.next.push(end);
            }
            let ends = self.block(act, starts, params, body, after)?;
            out.returned.extend(ends.returned);
            todo = self.unseen(&place, ends.next, after);
        }
        Ok(out)
    }
}

/// How the root got in a state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum By {
    /// The constructor of a literal of it ([`Making::constructor`]).
    Create(usize),
    /// An action, from the state (an index into the nodes); from none where
    /// the root was not there before it.
    Action(usize, Option<usize>),
}

/// A state found, and what gave it.
pub struct Node {
    /// The states of the aggregate, where the root is an entity of it.
    around: Tags,
    pub state: State,
    pub by: By,
}

/// Every state the root can be in between actions.
pub struct Found {
    pub nodes: Vec<Node>,
    /// Per action, whether it can succeed.
    pub live: Vec<bool>,
    /// Why there may be more, where the search gave up.
    pub lost: Option<Lost>,
    /// There may be more, but all that was wanted is there.
    pub enough: bool,
}

impl Found {
    /// `name`, what was followed, when there may be more of it.
    pub fn partly<'p>(&self, name: &'p str) -> Vec<&'p str> {
        let more = self.enough || self.lost.is_some();
        more.then_some(name).into_iter().collect()
    }
}

/// What a search is for: it may end when it has all of it.
#[derive(Default, Clone)]
pub struct Wanted {
    pub seen: BTreeSet<Seen>,
    /// The actions, by their places, that are to succeed.
    pub live: Vec<usize>,
    /// How many lines it may go on for after that.
    pub more: usize,
}

/// A state of a dimension, of the root or (by its place) of an entity in one
/// of its lists.
pub type Seen = (Option<usize>, usize, usize);

struct Search<'g> {
    /// What is no step of a run.
    refuse: &'g dyn Fn(&[Node], By) -> bool,
    apart: bool,
    nodes: Vec<Node>,
    places: HashMap<(Tags, State), usize>,
    /// The nodes to go on from: the one that says the most first, so that the
    /// others are part of what it gives. Before those the last one that showed
    /// something new, as what comes next often hangs on that. One by one in the
    /// order found, so that the shortest way to a state is the one kept.
    todo: BinaryHeap<(usize, u32, Reverse<usize>)>,
    /// Per states of the aggregate around the root.
    found: HashMap<Tags, States>,
    /// Every state of a dimension that was found, but one by one.
    seen: BTreeSet<Seen>,
    /// The states that break a rule, with what gave them.
    ends: HashSet<(Tags, State, (bool, usize))>,
}

impl<'g> Search<'g> {
    fn new(apart: bool, refuse: &'g dyn Fn(&[Node], By) -> bool) -> Search<'g> {
        Search {
            refuse,
            apart,
            nodes: Vec::new(),
            places: HashMap::new(),
            todo: BinaryHeap::new(),
            found: HashMap::new(),
            seen: BTreeSet::new(),
            ends: HashSet::new(),
        }
    }

    /// Whether `state` has a state of a dimension that no other had.
    fn shows_new(&mut self, state: &State) -> bool {
        let before = self.seen.len();
        let mut see = |list: Option<usize>, tags: &Tags| {
            let known = tags.iter().enumerate().filter(|(_, s)| **s != HIDDEN);
            self.seen.extend(known.map(|(dim, s)| (list, dim, *s)));
        };
        see(None, &state.tags);
        for list in 0..state.lists.len() {
            for (tags, _) in state.present(list) {
                see(Some(list), &tags);
            }
        }
        self.seen.len() > before
    }

    /// Whether all of `wanted` was found, where `live` are the actions that
    /// succeed.
    fn has_all(&self, wanted: &Wanted, live: &[bool]) -> bool {
        wanted.live.iter().all(|k| live[*k]) && wanted.seen.is_subset(&self.seen)
    }

    /// Adds a state. Where it shows something new, or its action did
    /// (`first`), the place of its node.
    fn push(&mut self, around: Tags, state: State, by: By, first: bool) -> Option<usize> {
        if (self.refuse)(&self.nodes, by) {
            return None;
        }
        let apart = self.apart;
        let found = (self.found.entry(around.clone())).or_insert_with(|| States::new(apart));
        let state = found.add(state)?;
        let at = self.nodes.len();
        let (weight, new) = match self.apart {
            true => (0, false),
            false => (
                state.lists.iter().map(|l| l.rest.weight()).sum(),
                self.shows_new(&state) || first,
            ),
        };
        self.todo
            .push((if new { at + 1 } else { 0 }, weight, Reverse(at)));
        (self.places).insert((around.clone(), state.clone()), at);
        self.nodes.push(Node { around, state, by });
        new.then_some(at)
    }

    /// Adds what breaks a rule once per action that gives it: each has a run of
    /// its own to show.
    fn breaks(&mut self, around: Tags, state: State, by: By) {
        let step = |by: By| match by {
            By::Create(k) => (true, k),
            By::Action(k, _) => (false, k),
        };
        if !(self.refuse)(&self.nodes, by)
            && self.ends.insert((around.clone(), state.clone(), step(by)))
        {
            self.nodes.push(Node { around, state, by });
        }
    }

    /// Goes on from the node `at` once more, after the others.
    fn again(&mut self, at: usize) {
        let state = &self.nodes[at].state;
        let weight = state.lists.iter().map(|l| l.rest.weight()).sum();
        self.todo.push((0, weight, Reverse(at)));
    }

    /// The node that `state`, a node found before, became part of, if it did. It is
    /// gone on from in its place: most of what follows is found at once.
    fn grown(&self, around: &Tags, state: &State) -> Option<(usize, State)> {
        if self.apart {
            return None;
        }
        let whole = (self.found[around].whole(state)).filter(|whole| *whole != state)?;
        let at = self.places.get(&(around.clone(), whole.clone()))?;
        Some((*at, whole.clone()))
    }

    /// The next node to go on from, which is no part of a later one.
    fn next(&mut self) -> Option<(usize, Tags, State)> {
        while let Some((_, _, Reverse(at))) = self.todo.pop() {
            let Node { around, state, .. } = &self.nodes[at];
            if self.found[around].has(state) {
                return Some((at, around.clone(), state.clone()));
            }
        }
        None
    }
}

/// How far a search is with what it is for.
struct Goal<'g> {
    left: Option<&'g Wanted>,
    /// The lines that are left for others, as all that was wanted was found.
    spare: usize,
}

impl<'g> Goal<'g> {
    fn new(left: Option<&'g Wanted>) -> Goal<'g> {
        Goal { left, spare: 0 }
    }

    /// Whether the search is over, as it has all. Where it may go on, that is
    /// for a part of `fuel` only.
    fn met(&mut self, search: &Search<'_>, live: &[bool], fuel: &mut usize) -> bool {
        let Some(all) = self.left.take_if(|all| search.has_all(all, live)) else {
            return false;
        };
        self.spare = fuel.saturating_sub(all.more);
        *fuel -= self.spare;
        all.more == 0
    }
}

/// Which ways a search leaves out.
pub struct Guide<'g, 'm, 'p> {
    /// Whether a state is not gone on from.
    pub stop: &'g dyn Fn(&Checker<'m, 'p>, &State) -> bool,
    /// Whether what gives a state, after the nodes found so far, is no step of
    /// a run.
    pub refuse: &'g dyn Fn(&[Node], By) -> bool,
    pub wanted: Option<&'g Wanted>,
}

impl<'m, 'p> Checker<'m, 'p> {
    /// Every state of an aggregate: from its constructors on, what `acts`
    /// make of it. `ends` are the deletions, which leave none. What it found
    /// before it gives up is found all the same.
    pub fn explore(&mut self, acts: &[Act], ends: &[Act], guide: &Guide<'_, 'm, 'p>) -> Found {
        let mut search = Search::new(self.few.is_some(), guide.refuse);
        let (mut lost, mut enough) = (None, false);
        for (create, first) in self.first() {
            search.push(Vec::new(), first, By::Create(create), false);
        }
        let mut live = vec![false; acts.len() + ends.len()];
        let mut goal = Goal::new(guide.wanted);
        while let Some((at, _, from)) = search.next() {
            if (guide.stop)(self, &from) {
                continue;
            }
            let done = self.leads(acts, ends, (at, from), &mut live, (&mut search, guide));
            if let Err(why) = done {
                lost = Some(why);
                break;
            }
            if goal.met(&search, &live, &mut self.fuel) {
                enough = true;
                break;
            }
        }
        self.fuel += goal.spare;
        Found {
            nodes: search.nodes,
            live,
            lost,
            enough,
        }
    }

    /// What the actions and deletions make of the aggregate in state `from`,
    /// the node `at`, or in what that became part of meanwhile.
    fn leads(
        &mut self,
        acts: &[Act],
        ends: &[Act],
        (mut at, mut from): (usize, State),
        live: &mut [bool],
        (search, guide): (&mut Search<'_>, &Guide<'_, 'm, 'p>),
    ) -> Result<(), Lost> {
        for (k, act) in acts.iter().chain(ends).enumerate() {
            // Whether it can succeed is all there is to know of these.
            let ends = k >= acts.len();
            if live[k] && (ends || act.idle) {
                continue;
            }
            if let Some(grown) = search.grown(&Vec::new(), &from) {
                (at, from) = grown;
            }
            for given in &act.givens {
                let mut params = vec![Known::Entity(from.tags.clone())];
                params.extend_from_slice(given);
                let mut start = from.clone();
                start.slots = vec![Known::Root];
                // The first line puts the aggregate in slot 0.
                let made = (self.whole(act, start, &params, &act.body[1..], &Slots::new()))?;
                let mut new = None;
                for (state, value) in made.returned {
                    let first = !std::mem::replace(&mut live[k], true);
                    if ends {
                        break;
                    }
                    if value != Known::Root {
                        return Err(Lost::Unread);
                    }
                    let by = By::Action(k, Some(at));
                    let first = first && !act.idle;
                    let state = state.rest();
                    if (guide.stop)(self, &state) {
                        search.breaks(Vec::new(), state, by);
                        continue;
                    }
                    new = search.push(Vec::new(), state, by, first).or(new);
                }
                // The actions after it go on from what is new, so that one
                // time through them all may show most of what there is.
                if let Some(new) = new {
                    search.again(at);
                    (at, from) = (new, search.nodes[new].state.clone());
                    break;
                }
            }
        }
        Ok(())
    }

    /// Every state one entity of an aggregate can be in, wherever it is
    /// owned: `acts` are the actions as [`crate::track`] rewrites them,
    /// `starts` the states the aggregate starts in and `all` those it can
    /// be in.
    pub fn follow(
        &mut self,
        acts: &[Act],
        starts: &[Tags],
        all: &[Tags],
        guide: &Guide<'_, 'm, 'p>,
    ) -> Found {
        let mut search = Search::new(self.few.is_some(), guide.refuse);
        let (mut lost, mut enough) = (None, false);
        let mut goal = Goal::new(guide.wanted);
        for around in starts {
            for (create, first) in self.first() {
                search.push(around.clone(), first, By::Create(create), false);
            }
        }
        // It may be put there by any action.
        let gone = State {
            lists: self.kinds.iter().map(Entities::none).collect(),
            ..State::default()
        };
        for around in all {
            let done = self.steps(acts, around, gone.clone(), None, all, (&mut search, guide));
            if let Err(why) = done {
                lost = Some(why);
                break;
            }
        }
        while lost.is_none()
            && !enough
            && let Some((at, around, from)) = search.next()
        {
            if (guide.stop)(self, &from) {
                continue;
            }
            let done = self.steps(acts, &around, from, Some(at), all, (&mut search, guide));
            lost = done.err();
            enough = lost.is_none() && goal.met(&search, &[], &mut self.fuel);
        }
        self.fuel += goal.spare;
        Found {
            nodes: search.nodes,
            live: Vec::new(),
            lost,
            enough,
        }
    }

    fn steps(
        &mut self,
        acts: &[Act],
        around: &Tags,
        mut from: State,
        mut before: Option<usize>,
        all: &[Tags],
        (search, guide): (&mut Search<'_>, &Guide<'_, 'm, 'p>),
    ) -> Result<(), Lost> {
        let mut around = around.clone();
        for (k, act) in acts.iter().enumerate().filter(|(_, act)| !act.idle) {
            if before.is_some()
                && let Some((at, grown)) = search.grown(&around, &from)
            {
                (before, from) = (Some(at), grown);
            }
            for given in &act.givens {
                let mut params = vec![Known::Entity(around.clone())];
                params.extend_from_slice(given);
                let mut start = from.clone();
                let there = before.is_some();
                start.set_slot(
                    track::ENTITY,
                    if there { Known::Root } else { Known::Nothing },
                );
                start.set_slot(track::THERE, Known::Bool(there));
                start.set_slot(track::at(0), Known::Entity(around.clone()));
                let made = (self.whole(act, start, &params, &act.body, &Slots::new()))?;
                let mut new = None;
                for (state, value) in made.returned {
                    match value {
                        Known::Root => {}
                        Known::Bool(false) => continue,
                        _ => return Err(Lost::Unread),
                    }
                    let after = match state.slots.get(track::at(0)) {
                        Some(Known::Entity(tags)) => std::slice::from_ref(tags),
                        _ => all,
                    };
                    let after = after.to_vec();
                    let state = state.rest();
                    let stops = (guide.stop)(self, &state);
                    for around in after {
                        let by = By::Action(k, before);
                        if stops {
                            search.breaks(around, state.clone(), by);
                            continue;
                        }
                        new = search.push(around, state.clone(), by, false).or(new);
                    }
                }
                // As in `leads`.
                if let (Some(new), Some(at)) = (new, before) {
                    search.again(at);
                    let node = &search.nodes[new];
                    (around, from) = (node.around.clone(), node.state.clone());
                    before = Some(new);
                    break;
                }
            }
        }
        Ok(())
    }
}
