//! Following one entity through the body of an action (SPEC.md §7.14.10).
//!
//! An invariant of an entity is checked as an aggregate's is: by the states
//! the entity can get in. The body of an action is rewritten so that one
//! entity of the aggregate, wherever it is owned, is in a let slot of its
//! own. It is the one with given identities along a path of owned lists, so
//! which one it is never changes; it may not be there yet, or no longer.
//! All the body did before it still does, in other slots, so the state
//! checker reads the rewritten body with that entity as its root and needs
//! no rules for depth.
//!
//! Slot `k` of the body is in [`at`]`(k)`; `here(k)` says that the position
//! in slot `k` is the entity's, or that of the entity around it at that
//! level, and `seen(k)` that the loop in slot `k` has been at it.

use crate::core::Ty;
use crate::run::{Expr, FnStmt, Need, Needed, Places};
use crate::states::{entity_field, walks};
use std::collections::HashSet;

/// The slot of the entity followed.
pub const ENTITY: usize = 0;
/// The slot that says whether it is there.
pub const THERE: usize = 1;

fn seen(k: usize) -> usize {
    3 * k + 2
}

pub fn at(k: usize) -> usize {
    3 * k + 3
}

fn here(k: usize) -> usize {
    3 * k + 4
}

/// The types of the slots of the rewritten body, from those of the body.
pub fn slot_types(entity: Ty, slots: &[Ty]) -> Vec<Ty> {
    let mut out = vec![entity, Ty::Bool, Ty::Bool];
    for ty in slots {
        out.extend([ty.clone(), Ty::Bool, Ty::Bool]);
    }
    out
}

/// One step down a path: the field of an owned list, its entity and, of
/// that entity's fields, the identity.
#[derive(Debug, Clone)]
pub struct Down {
    pub field: usize,
    pub entity: String,
    pub key: usize,
}

/// What a rewriting knows.
#[derive(Clone)]
pub struct Track<'t> {
    pub path: &'t [Down],
    /// How many parameters the body has; after them come the identities of
    /// the path.
    pub params: usize,
    /// Of a slot that holds a position in a list of the path, the slots of
    /// the positions around it.
    found: Vec<(usize, Vec<usize>)>,
}

/// What happens to the entity followed: where the condition is true, these
/// slots are written, in order.
type Change = (Expr, Vec<(usize, Expr)>);

fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::At { of, .. } => bare(of),
        e => e,
    }
}

fn not(e: Expr) -> Expr {
    Expr::Not(Box::new(e))
}

fn and(a: Expr, b: Expr) -> Expr {
    Expr::And(Box::new(a), Box::new(b))
}

fn equal(a: Expr, b: Expr) -> Expr {
    Expr::Equal {
        ty: Ty::Int,
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn set(slot: usize, value: Expr) -> FnStmt {
    FnStmt::Let { slot, value }
}

/// Whether the entity the positions `ks` lead to is the one followed, or
/// the one around it at that level.
fn is_here(ks: &[usize]) -> Expr {
    match ks.last() {
        None => Expr::Bool(true),
        Some(k) => Expr::Let(here(*k)),
    }
}

/// Whether a new value of an entity sets this field of it.
fn sets(key: usize, e: &Expr) -> bool {
    match bare(e) {
        Expr::EntityWith { of, fields, .. } => {
            fields.iter().any(|(f, _)| *f == key) || sets(key, of)
        }
        Expr::EntityMove { of, .. } => sets(key, of),
        Expr::Choose {
            then, otherwise, ..
        } => sets(key, then) || sets(key, otherwise),
        _ => false,
    }
}

/// The first of two levels, where there is one.
fn first(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// The first level of the path whose list a new value of an entity on the
/// path takes an entity out of.
fn takes(path: &[Down], e: &Expr) -> Option<usize> {
    let (Some((d, below)), Expr::EntityWith { fields, .. }) = (path.split_first(), bare(e)) else {
        return None;
    };
    (fields.iter().filter(|(f, _)| *f == d.field))
        .map(|(_, change)| match bare(change) {
            Expr::ListRemoveAt { .. } => Some(0),
            Expr::ListUpdate { item, .. } => takes(below, item).map(|level| level + 1),
            _ => None,
        })
        .fold(None, first)
}

/// Every slot a block writes, and the first level of the path whose list it
/// takes an entity out of.
fn writes(path: &[Down], body: &[FnStmt], slots: &mut HashSet<usize>) -> Option<usize> {
    let mut out = None;
    for s in body {
        let taken = match s {
            FnStmt::Let { slot, value } => {
                slots.insert(*slot);
                takes(path, value)
            }
            FnStmt::If {
                then, otherwise, ..
            } => first(writes(path, then, slots), writes(path, otherwise, slots)),
            FnStmt::For { slot, body, .. } => {
                slots.insert(*slot);
                writes(path, body, slots)
            }
            FnStmt::Match { arms, .. } => {
                (arms.iter()).fold(None, |out, a| first(out, writes(path, a, slots)))
            }
            _ => None,
        };
        out = first(out, taken);
    }
    out
}

impl<'t> Track<'t> {
    pub fn new(path: &'t [Down], params: usize) -> Track<'t> {
        Track {
            path,
            params,
            found: Vec::new(),
        }
    }

    fn around(&self, k: usize) -> Option<&Vec<usize>> {
        self.found.iter().find(|(n, _)| *n == k).map(|(_, ks)| ks)
    }

    fn step(&self, level: usize, field: usize) -> bool {
        self.path.get(level).is_some_and(|d| d.field == field)
    }

    /// An entity on the path, by the slots of the positions that lead to it
    /// from the aggregate in slot 0.
    fn chain(&self, e: &Expr) -> Option<Vec<usize>> {
        match bare(e) {
            Expr::Let(0) => Some(Vec::new()),
            Expr::ListAt { of, position, .. } => {
                let mut ks = self.chain_list(of)?;
                let Expr::Let(k) = bare(position) else {
                    return None;
                };
                (self.around(*k)? == &ks).then(|| {
                    ks.push(*k);
                    ks
                })
            }
            _ => None,
        }
    }

    /// An owned list of the path, by the positions that lead to the entity
    /// that has it.
    fn chain_list(&self, e: &Expr) -> Option<Vec<usize>> {
        let (of, field) = entity_field(e)?;
        let ks = self.chain(of)?;
        self.step(ks.len(), field).then_some(ks)
    }

    /// The entity the positions `ks` lead to, in the rewritten body.
    fn at_path(&self, ks: &[usize]) -> Expr {
        ks.iter()
            .enumerate()
            .fold(Expr::Let(at(0)), |of, (level, k)| Expr::ListAt {
                element: Ty::EntityRef(self.path[level].entity.clone()),
                of: Box::new(self.list_of(level, &of)),
                position: Box::new(Expr::Let(at(*k))),
                written: Places::default(),
            })
    }

    /// An expression of the body read in the rewritten one: slots in their
    /// new places, and the entity followed read from its slot. Inside the
    /// change of an item, the last of the positions `ks`, the first
    /// parameters are that item and those around it, inner first.
    fn expr(&self, ks: &[usize], e: &Expr) -> Expr {
        let e = &e.unfolded();
        let moved = e.substitute(
            &|p| match ks.len().checked_sub(p) {
                None | Some(0) => Expr::Param(p - ks.len()),
                Some(level) if level == self.path.len() => Expr::Let(ENTITY),
                Some(level) => self.at_path(&ks[..level]),
            },
            &|k| Expr::Let(at(k)),
        );
        self.follow(e, moved)
    }

    /// `moved` is `e` with its slots in their new places; every read of the
    /// entity followed in it is made one of its slot.
    fn follow(&self, e: &Expr, mut moved: Expr) -> Expr {
        let inside: Vec<Expr> = (e.children().into_iter())
            .zip(moved.children())
            .map(|(e, m)| self.follow(e, m.clone()))
            .collect();
        for (place, made) in moved.children_mut().into_iter().zip(inside) {
            *place = made;
        }
        match (e, self.chain(e)) {
            (Expr::ListAt { .. }, Some(ks)) if ks.len() == self.path.len() => Expr::Choose {
                cond: Box::new(is_here(&ks)),
                then: Box::new(Expr::Let(ENTITY)),
                otherwise: Box::new(moved),
            },
            _ => moved,
        }
    }

    /// The identity of the path at `level`.
    fn key(&self, level: usize) -> Expr {
        Expr::Param(self.params + level)
    }

    fn list_of(&self, level: usize, value: &Expr) -> Expr {
        let owner = match level {
            0 => String::new(),
            n => self.path[n - 1].entity.clone(),
        };
        Expr::EntityField {
            of: Box::new(value.clone()),
            entity: owner,
            field: self.path[level].field,
        }
    }

    /// The position in `list`, of the path at `level`, of the entity with
    /// the path's identity.
    fn find(&self, level: usize, list: Expr) -> Expr {
        let d = &self.path[level];
        Expr::ListFind {
            of: Box::new(list),
            element: Ty::EntityRef(d.entity.clone()),
            field: Some(d.key),
            key: Box::new(self.key(level)),
        }
    }

    /// The entity followed inside `value`, an entity at `level` of the path
    /// that `cond` says has the path's identity: whether it is there, and
    /// what it is.
    fn inside(&self, level: usize, cond: Expr, value: Expr) -> (Expr, Expr) {
        let Some(d) = self.path.get(level) else {
            return (cond, value);
        };
        let list = self.list_of(level, &value);
        let position = self.find(level, list.clone());
        let cond = and(cond, not(equal(position.clone(), Expr::Int(-1))));
        let item = Expr::ListAt {
            element: Ty::EntityRef(d.entity.clone()),
            of: Box::new(list),
            position: Box::new(position),
            written: Places::default(),
        };
        self.inside(level + 1, cond, item)
    }

    /// What a new value `e` of the entity `ks` lead to, a change in as many
    /// others, does to the entity followed; `None` where that is not known.
    fn of_item(&self, ks: &[usize], e: &Expr) -> Option<Vec<Change>> {
        let deep = ks.len();
        let own = |e: &Expr| match bare(e) {
            Expr::Let(0) => deep == 0,
            Expr::Param(0) => deep != 0,
            _ => false,
        };
        // The identity of an entity on the path never changes.
        if deep > 0 && sets(self.path[deep - 1].key, e) {
            return None;
        }
        if deep == self.path.len() {
            return Some(vec![(is_here(ks), vec![(ENTITY, self.expr(ks, e))])]);
        }
        let fields = match bare(e) {
            Expr::EntityMove { of, .. } if own(of) => return Some(Vec::new()),
            // One of several states: nothing of it is in a list.
            Expr::Choose {
                then, otherwise, ..
            } => {
                let still = |e: &Expr| self.of_item(ks, e).is_some_and(|of| of.is_empty());
                return (still(then) && still(otherwise)).then(Vec::new);
            }
            Expr::EntityWith { of, fields, .. } if own(of) => fields,
            _ => return None,
        };
        let field = self.path[deep].field;
        let mut changes = fields.iter().filter(|(f, _)| *f == field);
        let Some((_, change)) = changes.next() else {
            return Some(Vec::new());
        };
        if changes.next().is_some() {
            return None;
        }
        let same = |list: &Expr| entity_field(list).is_some_and(|(of, f)| f == field && own(of));
        let position = |p: &Expr| match bare(p) {
            Expr::Let(k) if self.around(*k).is_some_and(|around| around == ks) => Some(*k),
            _ => None,
        };
        match bare(change) {
            Expr::ListUpdate {
                of,
                position: p,
                item,
            } if same(of) => {
                let mut below = ks.to_vec();
                below.push(position(p)?);
                self.of_item(&below, item)
            }
            Expr::ListAppend { of, item, .. } if same(of) => {
                let item = self.expr(ks, item);
                let d = &self.path[deep];
                let key = Expr::EntityField {
                    of: Box::new(item.clone()),
                    entity: d.entity.clone(),
                    field: d.key,
                };
                let cond = and(
                    and(not(Expr::Let(THERE)), is_here(ks)),
                    equal(key, self.key(deep)),
                );
                let (cond, value) = self.inside(deep + 1, cond, item);
                Some(vec![(
                    cond,
                    vec![(THERE, Expr::Bool(true)), (ENTITY, value)],
                )])
            }
            Expr::ListRemoveAt {
                of, position: p, ..
            } if same(of) => Some(vec![(
                Expr::Let(here(position(p)?)),
                vec![(THERE, Expr::Bool(false))],
            )]),
            _ => None,
        }
    }

    /// Slot `k` is written: a position in it is known no longer.
    fn lose(&mut self, k: usize) {
        self.found.retain(|(n, ks)| *n != k && !ks.contains(&k));
    }

    /// An entity left a list of the path at this level: the entities after
    /// it moved up, so no position in such a list is known any longer, nor
    /// one in a list further down. A position in a list around it still is.
    fn moved(&mut self, taken: Option<usize>) {
        if let Some(level) = taken {
            self.found.retain(|(_, around)| around.len() < level);
        }
    }

    /// What is still known after a block that may have run.
    fn after(&mut self, body: &[FnStmt]) {
        let mut slots = HashSet::new();
        let taken = writes(self.path, body, &mut slots);
        self.moved(taken);
        slots.into_iter().for_each(|k| self.lose(k));
    }

    /// Whether the position in slot `k`, of the list `list` that the
    /// positions `ks` lead to, is the followed entity's: where the entity
    /// is there, for the last level.
    fn is_it(&self, ks: &[usize], list: Expr, k: usize) -> Expr {
        let there = if ks.len() + 1 == self.path.len() {
            and(Expr::Let(THERE), is_here(ks))
        } else {
            is_here(ks)
        };
        let some = not(equal(Expr::Let(at(k)), Expr::Int(-1)));
        let same = equal(Expr::Let(at(k)), self.find(ks.len(), list));
        and(there, and(some, same))
    }

    /// The body of an action, following the entity; `None` where it changes
    /// the aggregate in a way that is not followed.
    pub fn block(&self, body: &[FnStmt]) -> Option<Vec<FnStmt>> {
        let mut now = self.clone();
        let mut out = Vec::new();
        for s in body {
            now.statement(s, &mut out)?;
        }
        Some(out)
    }

    fn statement(&mut self, s: &FnStmt, out: &mut Vec<FnStmt>) -> Option<()> {
        match s {
            FnStmt::Return(e) if matches!(bare(e), Expr::Let(0)) => {
                out.push(FnStmt::Return(Expr::Choose {
                    cond: Box::new(Expr::Let(THERE)),
                    then: Box::new(Expr::Let(ENTITY)),
                    otherwise: Box::new(Expr::Bool(false)),
                }));
            }
            FnStmt::Let { slot: 0, value } => {
                if !matches!(bare(value), Expr::Param(0)) {
                    let site = match value {
                        Expr::At { site, .. } => Some(*site),
                        _ => None,
                    };
                    for (cond, slots) in self.of_item(&[], value)? {
                        let then = (slots.into_iter())
                            .map(|(slot, value)| {
                                // The place of the change, for the reports.
                                let value = match site {
                                    Some(site) => Expr::At {
                                        site,
                                        of: Box::new(value),
                                    },
                                    None => value,
                                };
                                set(slot, value)
                            })
                            .collect();
                        out.push(FnStmt::If {
                            cond,
                            then,
                            otherwise: Vec::new(),
                        });
                    }
                }
                out.push(set(at(0), self.expr(&[], value)));
                self.moved(takes(self.path, value));
            }
            FnStmt::Let { slot, value } => {
                self.lose(*slot);
                out.push(set(at(*slot), self.expr(&[], value)));
                if let Expr::ListFind { of, .. } = bare(value)
                    && let Some(ks) = self.chain_list(of)
                {
                    out.push(FnStmt::If {
                        cond: self.is_it(&ks, self.expr(&[], of), *slot),
                        then: vec![set(here(*slot), Expr::Bool(true))],
                        otherwise: vec![set(here(*slot), Expr::Bool(false))],
                    });
                    self.found.push((*slot, ks));
                }
            }
            // Of the identities the states say nothing.
            FnStmt::Check {
                cond: Expr::Distinct { .. },
                ..
            } => {}
            FnStmt::Check { cond, need } => out.push(FnStmt::Check {
                cond: self.expr(&[], cond),
                need: need.clone(),
            }),
            FnStmt::If {
                cond,
                then,
                otherwise,
            } => {
                out.push(FnStmt::If {
                    cond: self.expr(&[], cond),
                    then: self.block(then)?,
                    otherwise: self.block(otherwise)?,
                });
                self.after(then);
                self.after(otherwise);
            }
            FnStmt::Match { of, arms } => {
                out.push(FnStmt::Match {
                    of: self.expr(&[], of),
                    arms: arms.iter().map(|a| self.block(a)).collect::<Option<_>>()?,
                });
                arms.iter().for_each(|a| self.after(a));
            }
            FnStmt::For {
                slot,
                from,
                to,
                body,
                ..
            } => {
                let around = (self.expr(&[], from), self.expr(&[], to));
                self.after(body);
                self.lose(*slot);
                let list = walks(from, to).and_then(|l| Some((l, self.chain_list(l)?)));
                let looped = |body| FnStmt::For {
                    slot: at(*slot),
                    from: around.0,
                    to: around.1,
                    invariants: Vec::new(),
                    keeps: Vec::new(),
                    written: Default::default(),
                    body,
                };
                let Some((list, ks)) = list else {
                    out.push(looped(self.block(body)?));
                    return Some(());
                };
                let mut within = self.clone();
                within.found.push((*slot, ks.clone()));
                let mut rounds = vec![FnStmt::If {
                    cond: and(
                        not(Expr::Let(seen(*slot))),
                        self.is_it(&ks, self.expr(&[], list), *slot),
                    ),
                    then: vec![
                        set(seen(*slot), Expr::Bool(true)),
                        set(here(*slot), Expr::Bool(true)),
                    ],
                    otherwise: vec![set(here(*slot), Expr::Bool(false))],
                }];
                rounds.extend(within.block(body)?);
                out.push(set(seen(*slot), Expr::Bool(false)));
                out.push(looped(rounds));
                // The loop has been at it when it is there.
                out.push(FnStmt::Check {
                    cond: Expr::Or(
                        Box::new(Expr::Let(seen(*slot))),
                        Box::new(not(and(Expr::Let(THERE), is_here(&ks)))),
                    ),
                    need: Need {
                        of: None,
                        what: Needed::Found,
                        within: None,
                        site: 0,
                    },
                });
            }
            _ => return None,
        }
        Some(())
    }
}
