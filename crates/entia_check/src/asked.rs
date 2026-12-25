//! What a question about states depends on (SPEC.md §7.14.7): the state
//! fields and owned lists it asks about, those that the actions which change
//! one of them ask about, and so on. The state checker follows only these;
//! how the others move changes no answer.

use crate::belongs::each;
use crate::run::{Expr, Function, Program};
use crate::states::{Making, bare};
use std::collections::BTreeSet;

/// One thing a state is made of.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// A dimension of an aggregate or entity.
    State(String, usize),
    /// Which entities are in an owned list, a field of an aggregate or
    /// entity.
    List(String, usize),
}

pub type Parts = BTreeSet<Part>;

/// What a body asks about and what it changes.
#[derive(Debug, Clone, Default)]
pub struct Uses {
    pub reads: Parts,
    pub writes: Parts,
}

impl Uses {
    /// The uses of `body`, and of all it calls.
    pub fn of(making: &Making<'_>, function: &Function) -> Uses {
        let mut uses = Uses::default();
        uses.body(making, function, &mut BTreeSet::new());
        uses
    }

    /// What `e` asks about.
    pub fn reads(making: &Making<'_>, e: &Expr) -> Parts {
        let mut uses = Uses::default();
        uses.expr(making, e, &mut BTreeSet::new());
        uses.reads
    }

    fn body(&mut self, making: &Making<'_>, function: &Function, called: &mut BTreeSet<usize>) {
        each(&function.body, &mut |s| {
            for e in s.exprs() {
                self.expr(making, e, called);
            }
        });
    }

    fn expr(&mut self, making: &Making<'_>, e: &Expr, called: &mut BTreeSet<usize>) {
        let list = |owner: &str, field: usize| {
            let owned = making.owned(owner).iter().any(|(f, _)| *f == field);
            owned.then(|| Part::List(owner.to_string(), field))
        };
        match e {
            Expr::EntityState { entity, dim, .. } => {
                self.reads.insert(Part::State(entity.clone(), *dim));
            }
            Expr::EntityMove { entity, dim, .. } => {
                self.writes.insert(Part::State(entity.clone(), *dim));
            }
            Expr::EntityField {
                entity: owner,
                field,
                ..
            }
            | Expr::AggregateField {
                aggregate: owner,
                field,
                ..
            } => self.reads.extend(list(owner, *field)),
            // An entity that is changed stays where it is.
            Expr::EntityWith { entity, fields, .. } => {
                let set = (fields.iter())
                    .filter(|(_, change)| !matches!(bare(change), Expr::ListUpdate { .. }));
                self.writes
                    .extend(set.filter_map(|(field, _)| list(entity, *field)));
            }
            Expr::Call { function, .. } if called.insert(*function) => {
                self.body(making, &making.program.functions[*function], called);
            }
            _ => {}
        }
        for e in e.children() {
            self.expr(making, e, called);
        }
    }
}

/// `parts` with every list an entity of them may come into: with it come its
/// states.
fn around(program: &Program, making: &Making<'_>, parts: &Parts) -> Parts {
    let mut out = parts.clone();
    loop {
        let before = out.len();
        for bodies in &program.bodies {
            for (field, entity) in making.owned(&bodies.owner) {
                let inside = |p: &Part| match p {
                    Part::State(of, _) | Part::List(of, _) => of == entity,
                };
                if out.iter().any(inside) {
                    out.insert(Part::List(bodies.owner.clone(), *field));
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// What a question about `asked` depends on where `acts` are the actions:
/// all of it, then less and less of it, at last only what it asks itself.
/// What is left out may be anything.
pub fn depends(making: &Making<'_>, acts: &[Uses], asked: &Parts) -> Vec<Parts> {
    let program = making.program;
    let wider = |parts: &Parts| {
        let mut out = parts.clone();
        for act in acts.iter().filter(|a| !a.writes.is_disjoint(parts)) {
            out.extend(act.reads.iter().cloned());
        }
        around(program, making, &out)
    };
    let own = around(program, making, asked);
    let direct = wider(&own);
    let mut all = direct.clone();
    loop {
        let next = wider(&all);
        if next == all {
            break;
        }
        all = next;
    }
    let mut out = vec![all, direct, own];
    out.dedup();
    out
}

/// Those of `all` that no other holds, each once, the smallest first.
pub fn widest(all: impl IntoIterator<Item = Parts>) -> Vec<Parts> {
    let mut out: Vec<Parts> = Vec::new();
    for parts in all {
        if !out.iter().any(|o| parts.is_subset(o)) {
            out.retain(|o| !o.is_subset(&parts));
            out.push(parts);
        }
    }
    out.sort_by_key(Parts::len);
    out
}
