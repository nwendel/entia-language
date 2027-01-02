//! What a loop changes, place by place (SPEC.md §7.46.10): a `var`, or a
//! part of the aggregate an action changes, however deep. Each is read on
//! its own, so what a loop does to one place does not hide what it does to
//! another.

use std::ops::ControlFlow;

use super::*;

/// The entity at the position in let slot `position` of the owned list in
/// field `field`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Step {
    pub(super) field: usize,
    pub(super) position: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Cell {
    Slot(usize),
    /// A part of the entity at `path` in the aggregate or entity in `root`.
    Part {
        root: usize,
        path: Vec<Step>,
        leaf: Leaf,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Leaf {
    Field(usize),
    /// The state of a dimension, with the fields of its states.
    State(usize),
}

/// A part of an entity: `leaf` of it, or of every entity of the owned list
/// in the first field of `lists`, and so on.
struct Part {
    lists: Vec<usize>,
    leaf: Leaf,
}

/// What is known of a place before a round of a loop.
pub(super) enum Before {
    /// Nothing: some value of its type.
    Unknown(Sym),
    /// What it holds after the whole loop, where each round changes only
    /// the entity it is about; else what the rounds before this one left.
    After(Sym),
}

/// What a loop changes of what was declared before it.
pub(super) struct Changes<'a> {
    pub(super) cells: Vec<Cell>,
    /// The cell that is the list the loop walks, where each round changes
    /// only the entity it is about.
    pub(super) walked: Option<usize>,
    /// What the rounds change of the entities of the walked list.
    of_each: Vec<Part>,
    /// The slots that hold a part of another slot before the loop and at the
    /// end of every round: read again after every change of it.
    again: Vec<(usize, &'a Expr)>,
}

/// The place `e` reads: a slot, and the entities on the way.
fn place(e: &Expr) -> Option<(usize, Vec<Step>)> {
    match e {
        Expr::Let(slot) => Some((*slot, Vec::new())),
        Expr::ListAt { of, position, .. } => {
            let Expr::Let(position) = **position else {
                return None;
            };
            let (root, mut path, field) = field_place(of)?;
            path.push(Step { field, position });
            Some((root, path))
        }
        _ => None,
    }
}

/// The place of the field `e` reads.
fn field_place(e: &Expr) -> Option<(usize, Vec<Step>, usize)> {
    match e {
        Expr::EntityField { of, field, .. } | Expr::AggregateField { of, field, .. } => {
            let (root, path) = place(of)?;
            Some((root, path, *field))
        }
        _ => None,
    }
}

/// The list whose items are at the numbers from 0 `to`: the last number is
/// its count less one.
fn walked_list(to: &Expr) -> Option<(usize, Vec<Step>, usize)> {
    match to {
        Expr::Arith {
            op: ArithOp::Sub,
            left,
            right,
            ..
        } if **right == Expr::Int(1) => match &**left {
            Expr::ListCount(list) => field_place(list),
            _ => None,
        },
        _ => None,
    }
}

/// The parts of what is in slot `root` that `new`, its new value, changes;
/// false when `new` is not a change of it.
fn parts_changed(new: &Expr, root: usize, path: &[Step], out: &mut Vec<Cell>) -> bool {
    let cell = |leaf| Cell::Part {
        root,
        path: path.to_vec(),
        leaf,
    };
    match new {
        Expr::At { of, .. } => parts_changed(of, root, path, out),
        Expr::Let(slot) => path.is_empty() && *slot == root,
        Expr::Param(0) => !path.is_empty(),
        Expr::EntityWith { of, fields, .. } => {
            for (field, value) in fields {
                match value {
                    Expr::ListUpdate { position, item, .. }
                        if let Expr::Let(position) = **position =>
                    {
                        let mut inner = path.to_vec();
                        inner.push(Step {
                            field: *field,
                            position,
                        });
                        if !parts_changed(item, root, &inner, out) {
                            return false;
                        }
                    }
                    _ => out.push(cell(Leaf::Field(*field))),
                }
            }
            parts_changed(of, root, path, out)
        }
        Expr::EntityMove { of, dim, .. } => {
            out.push(cell(Leaf::State(*dim)));
            parts_changed(of, root, path, out)
        }
        // Set to the state that a value is.
        Expr::Choose {
            then, otherwise, ..
        } => parts_changed(then, root, path, out) && parts_changed(otherwise, root, path, out),
        _ => false,
    }
}

/// The values a block gives slot `slot`; `None` for one given it otherwise
/// than by a `let`.
pub(super) fn given<'a>(block: &'a [FnStmt], slot: usize, out: &mut Vec<Option<&'a Expr>>) {
    for statement in block {
        match statement {
            FnStmt::Let { slot: s, value } if *s == slot => out.push(Some(value)),
            FnStmt::If {
                then, otherwise, ..
            } => {
                given(then, slot, out);
                given(otherwise, slot, out);
            }
            FnStmt::For { slot: s, body, .. } => {
                if *s == slot {
                    out.push(None);
                }
                given(body, slot, out);
            }
            FnStmt::Match { arms, .. } => arms.iter().for_each(|a| given(a, slot, out)),
            FnStmt::Repeat { body } => given(body, slot, out),
            other => {
                let mut slots = Vec::new();
                assigned(std::slice::from_ref(other), &mut slots);
                if slots.contains(&slot) {
                    out.push(None);
                }
            }
        }
    }
}

/// Whether what a round of `body` leaves in `cell` may be what was there and something
/// added: not where nothing that it is given is worked out from that. So a loop in the
/// body is not read once more to find that out.
fn may_add(body: &[FnStmt], cell: &Cell) -> bool {
    let Cell::Slot(slot) = cell else { return true };
    let mut of_it = HashSet::from([*slot]);
    let reads = |e: &Expr, of: &HashSet<usize>| crate::guess::reads_let(e, &|k| of.contains(&k));
    loop {
        let before = of_it.len();
        crate::guess::every_statement(body, &mut |s| match s {
            FnStmt::Let { slot, value } if reads(value, &of_it) => {
                of_it.insert(*slot);
            }
            _ => {}
        });
        if of_it.len() == before {
            break;
        }
    }
    let mut all = Vec::new();
    given(body, *slot, &mut all);
    (all.iter()).any(|value| value.is_none_or(|value| reads(value, &of_it)))
}

/// Slot `slot` as another name of the place that `reads` reads, below slot
/// `root`: it is one as long as it holds what the place holds.
struct Name<'a> {
    slot: usize,
    reads: &'a Expr,
    root: usize,
    path: Vec<Step>,
}

impl<'a> Name<'a> {
    fn of(slot: usize, reads: &'a Expr) -> Option<Name<'a>> {
        let (root, path) = place(reads)?;
        Some(Name {
            slot,
            reads,
            root,
            path,
        })
    }

    /// Whether it is one after `block`, on every way that comes there, where
    /// `is` says whether it is one before it: a change of the place leaves in
    /// the slot what the place was. Breaks with whether it is one at the
    /// start of every round of the loop with the body `at`, when that is met,
    /// and so also after that loop.
    fn after(&self, block: &[FnStmt], is: bool, at: Option<&[FnStmt]>) -> ControlFlow<bool, bool> {
        block.iter().try_fold(is, |is, statement| {
            ControlFlow::Continue(match statement {
                FnStmt::Let { slot, value } if *slot == self.slot => value == self.reads,
                FnStmt::Let { slot, value } if *slot == self.root => is && self.apart(value),
                FnStmt::If {
                    then, otherwise, ..
                } => self.after(then, is, at)? & self.after(otherwise, is, at)?,
                FnStmt::Match { arms, .. } => {
                    let mut all = true;
                    for arm in arms {
                        all &= self.after(arm, is, at)?;
                    }
                    all
                }
                FnStmt::For { body, .. } | FnStmt::Repeat { body } => {
                    let is = is
                        && !matches!(statement, FnStmt::For { slot, .. } if self.reads_slot(*slot))
                        && self.after(body, true, None) == ControlFlow::Continue(true);
                    if let Some(at) = at {
                        if std::ptr::eq(at, body.as_slice()) {
                            return ControlFlow::Break(is);
                        }
                        self.after(body, is, Some(at))?;
                    }
                    is
                }
                // Nothing comes after it.
                FnStmt::Return(_) | FnStmt::Stop | FnStmt::Fail { .. } => true,
                other => {
                    let mut slots = Vec::new();
                    assigned(std::slice::from_ref(other), &mut slots);
                    is && !slots.iter().any(|s| self.reads_slot(*s))
                }
            })
        })
    }

    /// Whether what is in `slot` is the slot itself, or says where the place
    /// is or what it holds.
    fn reads_slot(&self, slot: usize) -> bool {
        slot == self.slot || slot == self.root || self.path.iter().any(|p| p.position == slot)
    }

    /// Whether `new`, put in the root, is a change of it that leaves the
    /// place as it is: one of a field that is not on the way to it.
    fn apart(&self, new: &Expr) -> bool {
        let mut cells = Vec::new();
        parts_changed(new, self.root, &[], &mut cells)
            && cells.iter().all(|cell| match cell {
                Cell::Slot(_) => false,
                Cell::Part { path, leaf, .. } => {
                    let other_list = (path.iter().zip(&self.path))
                        .any(|(there, here)| there.field != here.field);
                    let other_leaf = self.path.get(path.len()).is_some_and(|here| match leaf {
                        Leaf::Field(field) => *field != here.field,
                        Leaf::State(_) => true,
                    });
                    other_list || other_leaf
                }
            })
    }
}

/// The calls that change the aggregate in slot `slot`, each the aggregate
/// and the action; `None` when something else is put there.
fn acts<'a>(block: &'a [FnStmt], slot: usize, out: &mut Vec<(&'a str, &'a str)>) -> Option<()> {
    block.iter().try_for_each(|statement| match statement {
        FnStmt::Act {
            slot: s,
            aggregate,
            action,
            ..
        } => {
            if *s == slot {
                out.push((aggregate, action));
            }
            Some(())
        }
        // The store takes it as it is.
        FnStmt::Store {
            op: StoreOp::Insert | StoreOp::Save | StoreOp::Delete,
            ..
        } => Some(()),
        FnStmt::If {
            then, otherwise, ..
        } => {
            acts(then, slot, out)?;
            acts(otherwise, slot, out)
        }
        FnStmt::For { body, .. } | FnStmt::Repeat { body } | FnStmt::Try { body, .. } => {
            acts(body, slot, out)
        }
        FnStmt::Match { arms, .. } => arms.iter().try_for_each(|arm| acts(arm, slot, out)),
        other => {
            let mut slots = Vec::new();
            assigned(std::slice::from_ref(other), &mut slots);
            (!slots.contains(&slot)).then_some(())
        }
    })
}

/// Whether a block may fail (SPEC.md §7.15.1).
pub(super) fn checks(block: &[FnStmt]) -> bool {
    inside(block, &|s| matches!(s, FnStmt::Check { .. }))
}

/// Whether some statement of `block`, however deep, is one `is` names.
fn inside(block: &[FnStmt], is: &dyn Fn(&FnStmt) -> bool) -> bool {
    (block.iter()).any(|s| is(s) || s.blocks().iter().any(|b| inside(b, is)))
}

/// Whether a run of `block` may end the body it is in.
pub(super) fn returns(block: &[FnStmt]) -> bool {
    inside(block, &|s| {
        matches!(s, FnStmt::Return(_) | FnStmt::Stop | FnStmt::Fail { .. })
    })
}

/// Whether `block` calls a command.
pub(super) fn calls_command(block: &[FnStmt]) -> bool {
    inside(block, &|s| matches!(s, FnStmt::Command { .. }))
}

/// How a loop whose rounds may return ends: what the round `round` returns,
/// the lists made since the loop began, and what says that a round ran and
/// that it went on to its end.
pub(super) struct Ending {
    pub(super) round: String,
    pub(super) ret: Ret,
    pub(super) since: usize,
    pub(super) reached: Option<(String, String)>,
    /// The loop (`site_of` its body).
    pub(super) of: usize,
    /// That a round returned, and the first that did, once named.
    pub(super) first: Option<(String, String)>,
}

impl Ending {
    pub(super) fn new(
        body: &[FnStmt],
        round: String,
        ret: Ret,
        since: usize,
        reached: Option<(String, String)>,
    ) -> Ending {
        Ending {
            of: site_of(body),
            round,
            ret,
            since,
            reached,
            first: None,
        }
    }
}

/// Names for what a run makes in the rounds of a loop. Each place a loop
/// changes, and how it ended, is read by a reading of its own, and all are
/// of the same run: what one call gave in one round, whether a round ran
/// and which one ended the loop have the same name in every reading.
#[derive(Default, Clone)]
pub(super) struct Shared {
    /// Whether a loop is read so now.
    reading: bool,
    /// By what it is, where it is in the program and the rounds around it.
    names: HashMap<(String, usize, Vec<usize>, usize), String>,
    /// What is around that is read for one round nothing is known of, or
    /// for one call: each such reading has names of its own.
    alone: Vec<usize>,
    /// The rounds being read, the outer first, that may end the body: what
    /// says of one that it went on to its end, and the names that stand for
    /// what the rounds before it left. `None` in a reading of its own.
    pub(super) ends: Vec<Option<(String, Vec<String>)>>,
    /// How often the cells of a loop were read, this one or one inside it.
    readings: usize,
}

/// How often the cells of a loop and of those inside it are read at most before no more is
/// read with what the rounds before left ([`Left`]): each such reading reads the loops
/// inside it again.
const READINGS: usize = 200;

/// Where something is in the program, which is not changed while it is
/// read.
pub(super) fn site_of<T: ?Sized>(of: &T) -> usize {
    std::ptr::from_ref(of).cast::<()>() as usize
}

/// A name that stands for what a place holds before a round: no term of
/// the proof has it, so what a round does is known only where it is gone.
pub(super) const MARK: &str = "|before the round ";

/// The same for a list whose items a round picks.
pub(super) const PICKED: &str = "|picked ";

/// Whether `text` reads what a place held before the round that is read: nothing
/// is known of that yet, and no script can name it.
pub(super) fn of_a_round(text: &str) -> bool {
    text.contains(MARK) || text.contains(PICKED)
}

/// The name of a round, what holds of every round, and what a loop that returns gives.
type RoundFacts = ((String, Vec<String>), Option<Ending>);

/// What is read of one round of a loop: given the slots before and after it,
/// and the name of the round.
type ReadRound<'a, 'p, T> = dyn FnMut(&mut Unit<'p>, [&Env<'p>; 2], &str) -> Option<T> + 'a;

/// What a round is told of the cells before it.
#[derive(Clone, Copy)]
pub(super) struct Left<'a> {
    /// What each holds after the loop, where that is known.
    after: &'a [Option<Sym>],
    /// As `readings` is given it.
    lists: bool,
    /// How many times over what a cell holds may have been read from others before it.
    level: usize,
}

impl<'p> Unit<'p> {
    /// What the loop over `slot` changes.
    pub(super) fn changes<'a>(&self, env: &Env<'p>, parts: &Loop<'a>) -> Changes<'a> {
        let mut slots = Vec::new();
        assigned(parts.body, &mut slots);
        slots.sort();
        slots.dedup();
        let inside = slots.clone();
        // Only what was declared before the loop lives on after it.
        slots.retain(|s| env.lets[*s].is_some());
        let before: &[FnStmt] = env.function.map_or(&[], |f| &f.body);
        let mut out = Changes {
            cells: Vec::new(),
            walked: None,
            of_each: Vec::new(),
            again: Vec::new(),
        };
        for s in slots {
            if !matches!(env.lets[s], Some(Sym::Entity { .. })) {
                out.cells.push(Cell::Slot(s));
                continue;
            }
            let mut values = Vec::new();
            given(parts.body, s, &mut values);
            let values: Option<Vec<&'a Expr>> = values.into_iter().collect();
            let mut found = Vec::new();
            match values.as_deref() {
                Some([first, rest @ ..])
                    if rest.iter().all(|v| v == first)
                        && Name::of(s, first).is_some_and(|name| {
                            // Read again in the order of the slots.
                            name.root < s
                                && env.lets[name.root].is_some()
                                && (name.path.iter()).all(|p| env.lets[p.position].is_some())
                                && name.after(before, false, Some(parts.body))
                                    == ControlFlow::Break(true)
                        }) =>
                {
                    out.again.push((s, first));
                }
                Some(values) if values.iter().all(|v| parts_changed(v, s, &[], &mut found)) => {
                    out.cells.extend(found)
                }
                _ => out.cells.push(Cell::Slot(s)),
            }
        }
        out.settle(parts, &inside);
        out
    }

    /// The entity at `path` in `whole`.
    fn entity_at(&mut self, env: &Env<'p>, whole: Sym, path: &[Step]) -> Sym {
        path.iter().fold(whole, |whole, step| {
            let (list, element) = self.list_of(&whole, step.field);
            let Some(Sym::Int(position)) = env.lets[step.position].clone() else {
                unreachable!("a position is an Int");
            };
            let list = self.positions(&list, &element);
            self.item_at(list, &element, &position)
        })
    }

    fn list_of(&self, whole: &Sym, field: usize) -> (Sym, Ty) {
        let Sym::Entity { entity, fields, .. } = whole else {
            unreachable!("an entity, not {whole:?}");
        };
        let Ty::List(element) = &self.owner(*entity).fields[field].ty else {
            unreachable!("an owned list");
        };
        (fields[field].clone(), element.as_ref().clone())
    }

    /// `whole` with `change` made to the entity at `path`.
    fn entity_changed(
        &mut self,
        env: &Env<'p>,
        mut whole: Sym,
        path: &[Step],
        change: &mut dyn FnMut(&mut Self, &mut Sym),
    ) -> Sym {
        let Some((step, rest)) = path.split_first() else {
            change(self, &mut whole);
            return whole;
        };
        let item = self.entity_at(env, whole.clone(), std::slice::from_ref(step));
        let item = self.entity_changed(env, item, rest, change);
        let (list, element) = self.list_of(&whole, step.field);
        let Some(Sym::Int(position)) = env.lets[step.position].clone() else {
            unreachable!("a position is an Int");
        };
        let count = Self::count(&list);
        let of = self.positions(&list, &element);
        let list = self.derived(count, ListDef::Set { of, position, item });
        if let Sym::Entity { fields, .. } = &mut whole {
            fields[step.field] = list;
        }
        whole
    }

    /// What is in `cell`; the state of a dimension as a value of its index
    /// and the fields of its states.
    pub(super) fn get(&mut self, env: &Env<'p>, cell: &Cell) -> Sym {
        let whole = |s: usize| env.lets[s].clone().expect("declared before the loop");
        let (root, path, leaf) = match cell {
            Cell::Slot(s) => return whole(*s),
            Cell::Part { root, path, leaf } => (*root, path, *leaf),
        };
        let at = self.entity_at(env, whole(root), path);
        self.leaf(&at, leaf)
    }

    fn leaf(&self, of: &Sym, leaf: Leaf) -> Sym {
        let Sym::Entity {
            entity,
            fields,
            tags,
            held,
        } = of
        else {
            unreachable!("a part of an entity, not {of:?}");
        };
        match leaf {
            Leaf::Field(k) => fields[k].clone(),
            Leaf::State(d) => {
                let mut parts = vec![Sym::Int(tags[d].clone())];
                parts.extend_from_slice(&held[self.held_range(*entity, d)]);
                Sym::Record(usize::MAX, parts)
            }
        }
    }

    fn set_leaf(&self, of: &mut Sym, leaf: Leaf, value: &Sym) {
        let Sym::Entity {
            entity,
            fields,
            tags,
            held,
        } = of
        else {
            unreachable!("a part of an entity, not {of:?}");
        };
        match (leaf, value) {
            (Leaf::Field(k), value) => fields[k] = value.clone(),
            (Leaf::State(d), Sym::Record(_, parts)) => {
                let Sym::Int(tag) = &parts[0] else {
                    unreachable!("the index of a state");
                };
                tags[d] = tag.clone();
                let range = self.held_range(*entity, d);
                held.splice(range, parts[1..].iter().cloned());
            }
            (_, other) => unreachable!("the state of a dimension is {other:?}"),
        }
    }

    pub(super) fn held_range(&self, entity: usize, dim: usize) -> std::ops::Range<usize> {
        let owner = self.owner(entity);
        let from = owner.held_at(dim, 0);
        let count: usize = (owner.dims[dim].states.iter())
            .map(|s| s.fields.len())
            .sum();
        from..from + count
    }

    /// Puts `value` in `cell`.
    pub(super) fn put(&mut self, env: &mut Env<'p>, cell: &Cell, value: Sym) {
        let (root, path, leaf) = match cell {
            Cell::Slot(s) => {
                env.lets[*s] = Some(value);
                return;
            }
            Cell::Part { root, path, leaf } => (*root, path, *leaf),
        };
        let whole = env.lets[root].clone().expect("declared before the loop");
        let new = self.entity_changed(env, whole, path, &mut |unit, at| {
            unit.set_leaf(at, leaf, &value);
        });
        env.lets[root] = Some(new);
    }

    /// Reads the slots that hold a part of another again.
    pub(super) fn again(&mut self, env: &mut Env<'p>, changes: &Changes<'_>) {
        for (slot, value) in &changes.again {
            env.lets[*slot] = Some(self.eval(env, value, None));
        }
    }

    /// `sym` with every part a name that stands for it before a round.
    fn marked(&mut self, sym: &Sym) -> Sym {
        self.fresh += 1;
        let name = format!("{MARK}{}|", self.fresh);
        let all = |this: &mut Self, parts: &[Sym]| parts.iter().map(|p| this.marked(p)).collect();
        match sym {
            Sym::Bool(_) => Sym::Bool(name),
            Sym::Int(_) => Sym::Int(name),
            Sym::Dec(_) => Sym::Dec(name),
            Sym::Text(_) => Sym::Text(name),
            Sym::Record(value, parts) => Sym::Record(*value, all(self, parts)),
            Sym::Option { value, .. } => Sym::Option {
                some: name,
                value: Box::new(self.marked(value)),
            },
            Sym::Choice { cases, .. } => Sym::Choice {
                tag: name,
                cases: all(self, cases),
            },
            Sym::List(_) | Sym::Items(..) => {
                self.lists.push(ListDef::Named(
                    name.trim_matches('|').to_string(),
                    Vec::new(),
                ));
                Sym::Items(name, Some(self.lists.len() - 1))
            }
            Sym::Entity {
                entity,
                fields,
                tags,
                held,
            } => Sym::Entity {
                entity: *entity,
                fields: all(self, fields),
                tags: (tags.iter().enumerate())
                    .map(|(d, _)| format!("{} {d}|", name.trim_end_matches('|')))
                    .collect(),
                held: all(self, held),
            },
        }
    }

    /// The walked list before round `round`: the entity the round is about
    /// is as before the loop, since only its own round changes it. Of the
    /// others, what no round changes is as before the loop, and the rest is
    /// what `before` says; without it, names that stand for it.
    fn before_round(
        &mut self,
        list: &Sym,
        element: &Ty,
        round: &str,
        changes: &Changes<'_>,
        before: Option<&Before>,
    ) -> Sym {
        let of = self.positions(list, element);
        let item = self.item_at(of, element, round);
        let parts: Vec<(&[usize], Leaf)> = (changes.of_each.iter())
            .map(|p| (p.lists.as_slice(), p.leaf))
            .collect();
        let others = match before {
            None => self.blended(list, None, element, &parts),
            Some(Before::Unknown(new)) => {
                let new = new.clone();
                self.blended(list, Some(&new), element, &parts)
            }
            Some(Before::After(new)) => {
                let new = self.positions(new, element);
                self.each(list, &mut |unit, q| {
                    let new = unit.item_at(new, element, q);
                    let old = unit.item_at(of, element, q);
                    unit.choose(&format!("(< {q} {round})"), new, old)
                })
            }
        };
        if before.is_some() {
            // The rounds before this one gave its fields what their types
            // allow; they need not have kept its invariants yet.
            let ty = Ty::List(Box::new(element.clone()));
            let outer = std::mem::replace(&mut self.unknown_entities, true);
            self.known_valid(&ty, &others);
            self.unknown_entities = outer;
        }
        let of = self.positions(&others, element);
        self.derived(
            Self::count(list),
            ListDef::Set {
                of,
                position: round.to_string(),
                item,
            },
        )
    }

    /// The list as long as `list` whose item at each position is what
    /// `item` makes for it.
    fn each(&mut self, list: &Sym, item: &mut dyn FnMut(&mut Self, &str) -> Sym) -> Sym {
        let since = self.lists.len();
        self.fresh += 1;
        let round = format!("{MARK}{}|", self.fresh);
        self.bound += 1;
        let item = item(self, &round);
        self.bound -= 1;
        self.tell_wanted();
        self.derived(Self::count(list), ListDef::Walked { round, item, since })
    }

    /// `old`, a list of entities, with `parts` of each as in `new`; without
    /// it, names that stand for them.
    fn blended(
        &mut self,
        old: &Sym,
        new: Option<&Sym>,
        element: &Ty,
        parts: &[(&[usize], Leaf)],
    ) -> Sym {
        let new = new.map(|new| self.positions(new, element));
        let of = self.positions(old, element);
        self.each(old, &mut |unit, q| {
            let mut item = unit.item_at(of, element, q);
            let new = new.map(|new| unit.item_at(new, element, q));
            for (lists, leaf) in parts {
                let new_leaf = |unit: &mut Self, leaf: Leaf, item: &Sym| match &new {
                    Some(new) => unit.leaf(new, leaf),
                    None => {
                        let old = unit.leaf(item, leaf);
                        unit.marked(&old)
                    }
                };
                let (leaf, value) = match lists.split_first() {
                    None => (*leaf, new_leaf(unit, *leaf, &item)),
                    Some((list, _)) => {
                        // Every part inside this list at once.
                        let inside: Vec<(&[usize], Leaf)> = (parts.iter())
                            .filter(|(l, _)| l.first() == Some(list))
                            .map(|(l, leaf)| (&l[1..], *leaf))
                            .collect();
                        let (old, element) = unit.list_of(&item, *list);
                        let new = new.as_ref().map(|new| unit.list_of(new, *list).0);
                        let value = unit.blended(&old, new.as_ref(), &element, &inside);
                        (Leaf::Field(*list), value)
                    }
                };
                unit.set_leaf(&mut item, leaf, &value);
            }
            item
        })
    }

    /// The type of the items of the list in `cell`.
    pub(super) fn element_of(&mut self, env: &Env<'p>, cell: &Cell) -> Ty {
        let Cell::Part {
            root,
            path,
            leaf: Leaf::Field(k),
        } = cell
        else {
            unreachable!("an owned list is a field");
        };
        let whole = env.lets[*root].clone().expect("declared before the loop");
        let at = self.entity_at(env, whole, path);
        self.list_of(&at, *k).1
    }

    /// Puts what every cell holds before a round of the loop, `round`, in
    /// `env`: what `before` says for each cell; without it, names that
    /// stand for it.
    pub(super) fn round_begins(
        &mut self,
        env: &mut Env<'p>,
        changes: &Changes<'_>,
        round: &str,
        before: &[(usize, Before)],
    ) {
        for (k, cell) in changes.cells.iter().enumerate() {
            let old = self.get(env, cell);
            let before = before.iter().find(|(n, _)| *n == k).map(|(_, b)| b);
            let value = match (changes.walked == Some(k), before) {
                (true, _) => {
                    let element = self.element_of(env, cell);
                    self.before_round(&old, &element, round, changes, before)
                }
                (false, None) => self.marked(&old),
                (false, Some(Before::Unknown(value) | Before::After(value))) => value.clone(),
            };
            self.put(env, cell, value);
        }
        self.again(env, changes);
    }

    /// Whether `sym` reads what a place held before the round.
    pub(super) fn reads_before(&self, sym: &Sym) -> bool {
        self.reads_marker(sym, MARK.trim_start_matches('|'), usize::MAX)
    }

    /// Whether the list `list` differs from `before`, what it was before the
    /// round, at `round` only. Each list is looked at once, however many ways of the
    /// round's `if`s lead to it.
    fn only_at(&self, list: usize, before: usize, round: &str) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut next = vec![list];
        while let Some(list) = next.pop() {
            if list == before || !seen.insert(list) {
                continue;
            }
            match &self.lists[list] {
                ListDef::Set { of, position, .. } if position == round => next.push(*of),
                // Where one side is empty the other stands for both.
                ListDef::Choose {
                    then, otherwise, ..
                } if then != otherwise => next.extend([*then, *otherwise]),
                _ => return false,
            }
        }
        true
    }

    /// Reads one round of a loop for every round at once: `read` is given
    /// the slots before and after it, and what a loop that returns gives comes with
    /// it. `None` where that needs a value about which nothing is known.
    fn round<T>(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        (from, to): (&str, &str),
        changes: &Changes<'_>,
        told: Option<Left<'_>>,
        read: &mut ReadRound<'_, 'p, T>,
    ) -> Option<(T, Option<Ending>)> {
        let round = self.each_name();
        let mut inside = env.copy();
        let guards = self.guards.len();
        let start = self.stated();
        let since = self.lists.len();
        // Where the parts of an item are being made, a value about which
        // nothing is known is not one of this round.
        let strict = !self.position.is_empty() || self.bound != self.rounds.len();
        let mark = self.mark();
        self.rounds.push(round.clone());
        self.guards
            .push(format!("(and (<= {from} {round}) (<= {round} {to}))"));
        let reached = self.round_ran(parts.body, &[]);
        inside.lets[parts.slot] = Some(Sym::Int(round.clone()));
        let left = self.left_before(env, parts, (from, &round), changes, told);
        self.round_begins(&mut inside, changes, &round, &left);
        let before = inside.copy();
        let returned = self.block(&mut inside, parts.body, None);
        self.shared.ends.pop();
        let out = read(self, [&before, &inside], &round);
        self.guards.truncate(guards);
        let known = !strict || self.approximate == mark.approximate;
        let kept = self.round_kept(&mark);
        let Some(out) = out.filter(|_| kept && known) else {
            self.take_back(&start);
            return None;
        };
        self.round_stated(&start, &[]);
        let ending = returned.map(|ret| {
            let mut ending = Ending::new(parts.body, round, ret, since, reached);
            self.rounds_end((from, to), &mut ending, &[MARK]);
            ending
        });
        Some((out, ending))
    }

    /// What the rounds from `from` to the one before `round` left in each cell of which
    /// it is known what the loop leaves (`after`): what the same rounds leave when there
    /// are no more of them (SPEC.md §7.46.26). None of them returned, or there is no such round.
    pub(super) fn left_before(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        (from, round): (&str, &str),
        changes: &Changes<'_>,
        told: Option<Left<'_>>,
    ) -> Vec<(usize, Before)> {
        let Some(Left {
            after,
            lists,
            level,
        }) = told
        else {
            return Vec::new();
        };
        let to = format!("(- {round} 1)");
        let passed = self.passed.len();
        let mut left = self.cells_after(env, parts, (from, &to), changes, (lists, level));
        self.passed.truncate(passed);
        if let Some(k) = changes.walked {
            left[k] = after[k].clone();
        }
        (left.into_iter().enumerate())
            .filter_map(|(k, value)| Some((k, Before::After(value?))))
            .filter(|(_, before)| match before {
                Before::After(value) | Before::Unknown(value) => !self.reads_before(value),
            })
            .collect()
    }

    /// Where a round of a loop may end the body, names that say of each
    /// round whether it ran and whether it went on to its end: what the calls in it promise is known only
    /// then. That it ran is one of the conditions of the round. `names` are those
    /// that stand for what the rounds before left, besides [`MARK`].
    pub(super) fn round_ran(
        &mut self,
        body: &[FnStmt],
        names: &[&str],
    ) -> Option<(String, String)> {
        if !returns(body) || !(checks(body) || calls_command(body)) {
            self.shared.ends.push(None);
            return None;
        }
        let term = self.of_round("ran", body);
        self.guards.push(term.clone());
        let went_on = self.of_round("went on", body);
        let names = names.iter().chain(&[MARK]).map(|n| n.to_string());
        (self.shared.ends).push(Some((went_on.clone(), names.collect())));
        Some((term, went_on))
    }

    /// `what` is so of the round of the loop of `body` that is read.
    fn of_round(&mut self, what: &str, body: &[FnStmt]) -> String {
        let name = quoted(&self.shared(what, site_of(body)));
        if !self.funs.has(&name) {
            self.sums.declared(&name, "Bool");
            self.funs.add(name.clone(), self.rounds.len(), "Bool");
        }
        format!("({name} {})", self.rounds.join(" "))
    }

    /// The condition of what follows a statement that ends the body where
    /// `cond` holds. What the rounds before left is no term of the proof:
    /// where `cond` reads it, that the round went on to its end says that
    /// it did not hold.
    pub(super) fn not_ended(&self, cond: &str) -> String {
        match self.shared.ends.last() {
            Some(Some((went_on, names))) if names.iter().any(|n| cond.contains(n)) => {
                went_on.clone()
            }
            _ => format!("(not {cond})"),
        }
    }

    /// States which rounds of a loop ran and which went on to their end: all
    /// where none returned, else those up to the first that did and those
    /// before it.
    pub(super) fn rounds_end(&mut self, range: (&str, &str), ending: &mut Ending, names: &[&str]) {
        let Some((reached, went_on)) = ending.reached.clone() else {
            return;
        };
        let (found, first) = self.first_ending(range, ending, names);
        let round = ending.round.clone();
        let mut says = |op: &str, what: &str| {
            self.state(format!(
                "(forall (({round} Int)) (! (=> (and (<= {} {round}) (<= {round} {}) (or (not \
                 {found}) ({op} {round} {first}))) {what}) :pattern ({what})))",
                range.0, range.1
            ));
        };
        says("<=", &reached);
        // It is asked where the end hangs on the rounds before.
        if names.iter().any(|n| ending.ret.cond.contains(n)) {
            says("<", &went_on);
        }
    }

    /// Whether a round of a loop returned, and the first that did. Where
    /// that hangs on what the rounds before left (`names`), nothing is
    /// known of it.
    fn first_ending(
        &mut self,
        (from, to): (&str, &str),
        ending: &mut Ending,
        names: &[&str],
    ) -> (String, String) {
        if let Some(first) = &ending.first {
            return first.clone();
        }
        let round = &ending.round;
        let cond = &ending.ret.cond;
        let known = !names.iter().any(|n| cond.contains(n));
        let found = match known {
            true => {
                let (range, cond) = turned::over(round, from, to, cond);
                format!("(exists (({round} Int)) (and {range} {cond}))")
            }
            false => {
                self.approximate = true;
                let some = self.shared("some round", ending.of);
                let some = self.constant(&some, "Bool", None);
                and(&format!("(<= {from} {to})"), &some)
            }
        };
        let first = self.shared("found", ending.of);
        let first = self.constant(&first, "Int", None);
        let is_first = match known {
            true => {
                let earlier = self.each_name();
                format!(
                    " {} (forall (({earlier} Int)) (=> (and (<= {from} {earlier}) (< {earlier} \
                     {first})) (not {})))",
                    cond.replace(round, &first),
                    cond.replace(round, &earlier),
                )
            }
            false => String::new(),
        };
        self.state(format!(
            "(=> {found} (and (<= {from} {first}) (<= {first} {to}){is_first}))"
        ));
        ending.first = Some((found.clone(), first.clone()));
        (found, first)
    }

    /// What a loop whose rounds may return gives (SPEC.md §7.43.5): it
    /// returns exactly when some round does, and what the first such round
    /// returns.
    fn ended(&mut self, env: &Env<'p>, range: (&str, &str), mut ending: Ending) -> Ret {
        let since = ending.since;
        let known = !ending.ret.cond.contains(MARK) && !self.reads_before(&ending.ret.value);
        if known && !Self::reads(&ending.ret.value, &ending.round, since) {
            let (round, cond) = (&ending.round, &ending.ret.cond);
            let (range, cond) = turned::over(round, range.0, range.1, cond);
            return Ret {
                cond: format!("(exists (({round} Int)) (and {range} {cond}))"),
                value: ending.ret.value,
            };
        }
        let (found, first) = self.first_ending(range, &mut ending, &[MARK]);
        let value = match known {
            true => self.renamed(ending.ret.value, &ending.round, &first, since),
            false => {
                let function = env.function.expect("a loop is in a function");
                let ty = function.refined.result.as_ref();
                let value = self.opaque(ty.unwrap_or(&function.result), "returned in the loop");
                let failed = self.unknown("Int");
                self.ending(env, value, &failed)
            }
        };
        Ret { cond: found, value }
    }

    /// The list a loop walks, after it (SPEC.md §7.46.10): each round
    /// changes only the entity it is about, so after the loop the entity at
    /// a position is what the round at that position made of it.
    /// [Lean: `Entia.Rounds.walk_items`.]
    fn walk(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        cell: &Cell,
    ) -> Option<Sym> {
        let since = self.lists.len();
        let old = self.get(env, cell);
        let element = self.element_of(env, cell);
        let ((round, item), _) = self.round(
            env,
            parts,
            range,
            changes,
            None,
            &mut |unit, [before, after], round| {
                let new = unit.get(after, cell);
                let list = unit.by_position(&new)?;
                let before = unit.get(before, cell);
                let before = unit.by_position(&before)?;
                if !unit.only_at(list, before, round) {
                    return None;
                }
                let item = unit.item_at(list, &element, round);
                (!unit.reads_before(&item)).then(|| (round.to_string(), item))
            },
        )?;
        Some(self.derived(Self::count(&old), ListDef::Walked { round, item, since }))
    }

    /// Of `cells`, the places some rounds put a value in that hangs on no other round
    /// (SPEC.md §7.46.10): after the loop such a one holds what the last such round
    /// put there, else what it held. The body is read once for all of them, so that
    /// loops in it are read as often whatever number of places changes.
    /// [Lean: `Entia.Rounds.written`.]
    fn written(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        told: Option<Left<'_>>,
        cells: &[usize],
    ) -> Vec<(usize, Sym)> {
        // Each with what it was before the loop, in parts.
        let mut read = Vec::new();
        for &k in cells {
            let old = self.get(env, &changes.cells[k]);
            let mut leaves = Vec::new();
            if terms(&old, &mut leaves).is_some() {
                read.push((k, old, leaves));
            }
        }
        if read.is_empty() {
            return Vec::new();
        }
        type Puts = Vec<(String, Option<String>)>;
        let all = self.round(
            env,
            parts,
            range,
            changes,
            told,
            &mut |unit, [before, after], round| {
                let puts: Vec<Option<Puts>> = (read.iter())
                    .map(|(k, _, leaves)| {
                        let cell = &changes.cells[*k];
                        let mut new = Vec::new();
                        terms(&unit.get(after, cell), &mut new)?;
                        let mut held = Vec::new();
                        terms(&unit.get(before, cell), &mut held)?;
                        if new.len() != leaves.len() || held.len() != leaves.len() {
                            return None;
                        }
                        let put: Option<Vec<_>> = (new.iter().zip(&held))
                            .map(|(term, held)| puts(term, held))
                            .collect();
                        put.filter(|put| put.iter().all(|(cond, _)| !cond.contains(MARK)))
                    })
                    .collect();
                let some = puts.iter().any(Option::is_some);
                some.then(|| (round.to_string(), puts))
            },
        );
        let Some(((round, puts), _)) = all else {
            return Vec::new();
        };
        (read.into_iter().zip(puts))
            .filter_map(|((k, old, leaves), put)| {
                Some((
                    k,
                    self.put_by_rounds(parts, range, &round, (old, leaves), put?),
                ))
            })
            .collect()
    }

    /// What a value that was `old`, in parts `leaves`, is after the rounds of `range`,
    /// each of which gives each part what `put` says.
    fn put_by_rounds(
        &mut self,
        parts: &Loop<'_>,
        range: (&str, &str),
        round: &str,
        (old, leaves): (Sym, Vec<String>),
        put: Vec<(String, Option<String>)>,
    ) -> Sym {
        let (from, to) = range;
        let mut lasts: Vec<(String, String)> = Vec::new();
        let mut found = Vec::new();
        for ((cond, value), old) in put.into_iter().zip(leaves) {
            let Some(value) = value else {
                found.push(old);
                continue;
            };
            let some = format!(
                "(exists (({round} Int)) (and (<= {from} {round}) (<= {round} {to}) {cond}))"
            );
            let value = match (value.contains(round), cond.as_str()) {
                (false, _) => value,
                (true, "true") => value.replace(round, to),
                (true, _) => {
                    let named = lasts.iter().find(|(c, _)| *c == cond);
                    let last = match named {
                        Some((_, last)) => last.clone(),
                        None => {
                            let last =
                                self.last_round(site_of(parts.body), round, range, &cond, &some);
                            lasts.push((cond.clone(), last.clone()));
                            last
                        }
                    };
                    value.replace(round, &last)
                }
            };
            found.push(match cond.as_str() {
                "true" => format!("(ite (<= {from} {to}) {value} {old})"),
                _ => format!("(ite {some} {value} {old})"),
            });
        }
        let mut found = found.into_iter();
        with_terms(&old, &mut || found.next().expect("a term"))
    }

    /// A name for the last round of a loop where `cond` holds; `some` says
    /// that there is one.
    fn last_round(
        &mut self,
        of: usize,
        round: &str,
        (from, to): (&str, &str),
        cond: &str,
        some: &str,
    ) -> String {
        let mut which = cond.replace(round, "a round");
        for (k, around) in self.rounds.iter().enumerate() {
            which = which.replace(around, &format!("round {k}"));
        }
        let last = self.shared_by("last", which, of);
        let last = self.constant(&last, "Int", None);
        let later = self.each_name();
        self.state(format!(
            "(=> {some} (and (<= {from} {last}) (<= {last} {to}) {} (forall (({later} Int)) (=> \
             (and (< {last} {later}) (<= {later} {to})) (not {})))))",
            cond.replace(round, &last),
            cond.replace(round, &later),
        ));
        last
    }

    /// What is so of a loop as a whole: after one that did not fail, every
    /// round passed its checks and what its calls promise holds; and where
    /// its rounds may return, what it gives. What a check reads of the
    /// rounds before it is left out. The answer says whether the loop was
    /// read, and what it gives. `read`: some place it changes was.
    fn passes(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        after: &[Option<Sym>],
        lists: bool,
    ) -> Option<Option<Ret>> {
        let checks = !self.reads_result(None) && checks(parts.body);
        // What its calls promise is stated by each reading that is kept.
        let read = after.iter().any(Option::is_some);
        let promises = !read && calls_command(parts.body);
        if !checks && !returns(parts.body) && !promises {
            return Some(None);
        }
        let from = self.passed.len();
        let one = |unit: &mut Self, told: Option<Left<'_>>| {
            let facts = unit.round(env, parts, range, changes, told, &mut |unit, _, round| {
                let facts = unit.passed.split_off(from);
                Some((round.to_string(), facts))
            });
            unit.passed.truncate(from);
            facts
        };
        let start = self.stated();
        let mut facts = one(self, None);
        // Where that hangs on what the rounds before left, and that is known, the round
        // is read with it.
        let hangs = |unit: &Self, facts: &Option<RoundFacts>| {
            facts.as_ref().is_some_and(|((_, facts), ending)| {
                facts.iter().any(|fact| fact.contains(MARK))
                    || ending.as_ref().is_some_and(|ending| {
                        ending.ret.cond.contains(MARK) || unit.reads_before(&ending.ret.value)
                    })
            })
        };
        if read && self.shared.readings <= READINGS && hangs(self, &facts) {
            self.take_back(&start);
            facts = one(
                self,
                Some(Left {
                    after,
                    lists,
                    level: usize::MAX,
                }),
            );
            if facts.is_none() {
                self.take_back(&start);
                facts = one(self, None);
            }
        }
        let Some(((round, facts), ending)) = facts else {
            self.approximate |= checks;
            return None;
        };
        for fact in facts {
            match fact.contains(MARK) {
                true => self.approximate = true,
                false => self.passed.push(format!("(forall (({round} Int)) {fact})")),
            }
        }
        Some(ending.map(|ending| self.ended(env, range, ending)))
    }

    /// A name for what `what` says of the place `at` of the program: the
    /// same one in every reading of the rounds around it ([`Shared`]).
    pub(super) fn shared(&mut self, what: &str, at: usize) -> String {
        self.shared_by(what, what.to_string(), at)
    }

    /// [`Self::shared`], one for each `which`.
    fn shared_by(&mut self, what: &str, which: String, at: usize) -> String {
        self.fresh += 1;
        let new = format!("{what} {}", self.fresh);
        // The parts of an item are named by the position of that item.
        let whole = self.position.is_empty() && self.bound == self.rounds.len();
        if !whole || !self.shared.reading {
            return new;
        }
        let key = (which, at, self.shared.alone.clone(), self.rounds.len());
        self.shared.names.entry(key).or_insert(new).clone()
    }

    /// Reads one round of a loop about which nothing is known, or the body
    /// of one call.
    pub(super) fn alone<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        self.fresh += 1;
        self.shared.alone.push(self.fresh);
        self.shared.ends.push(None);
        let out = read(self);
        self.shared.ends.pop();
        self.shared.alone.pop();
        out
    }

    /// [`Self::readings`] of a loop, whose names are its own; what they say
    /// more than once is said once.
    pub(super) fn exactly(
        &mut self,
        env: &mut Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        lists: bool,
    ) -> (Vec<Option<Sym>>, Option<Option<Ret>>) {
        if !self.rounds.is_empty() {
            return self.readings(env, parts, range, changes, lists);
        }
        let shared = Shared {
            reading: true,
            ..Shared::default()
        };
        let around = std::mem::replace(&mut self.shared, shared);
        let (extra, round_facts) = (self.extra.len(), self.round_facts.len());
        let mut out = self.readings(env, parts, range, changes, lists);
        // What a round makes of another loop in it may still read what was
        // there before the round: then it is not known after the loop.
        for value in &mut out.0 {
            if value.as_ref().is_some_and(|value| self.reads_before(value)) {
                *value = None;
            }
        }
        self.shared = around;
        for (facts, since) in [
            (&mut self.extra, extra),
            (&mut self.round_facts, round_facts),
        ] {
            let mut said: HashMap<String, usize> = HashMap::new();
            for fact in facts.split_off(since) {
                match said.entry(bound_in_order(&fact.said)) {
                    std::collections::hash_map::Entry::Occupied(at) => {
                        let same = &mut facts[*at.get()];
                        same.learned |= fact.learned;
                        same.settled.extend(fact.settled);
                        same.from = same.from.max(fact.from);
                    }
                    std::collections::hash_map::Entry::Vacant(new) => {
                        new.insert(facts.len());
                        facts.push(fact);
                    }
                }
            }
        }
        out
    }

    /// What every cell holds after the loop, where that is known.
    /// `lists`: also lists the rounds append to and what they put in a
    /// place, not only sums.
    fn readings(
        &mut self,
        env: &mut Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        lists: bool,
    ) -> (Vec<Option<Sym>>, Option<Option<Ret>>) {
        let checked = self.passed.len();
        let out = self.cells_after(env, parts, range, changes, (lists, usize::MAX));
        self.passed.truncate(checked);
        let ended = self.passes(env, parts, range, changes, &out, lists);
        (out, ended)
    }

    /// What every cell holds after the rounds of `range`, where that is known and none of
    /// them returned.
    fn cells_after(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        (lists, most): (bool, usize),
    ) -> Vec<Option<Sym>> {
        let mut out = vec![None; changes.cells.len()];
        if let Some(k) = changes.walked {
            out[k] = self.walk(env, parts, range, changes, &changes.cells[k]);
        }
        self.cells_read(env, parts, range, changes, (lists, None), &mut out);
        // A cell that hangs on what the rounds before left in others is read with what
        // those hold, where that is known.
        for level in 0..most {
            let known = out.iter().flatten().count();
            if known == 0 || known == out.len() || self.shared.readings > READINGS {
                break;
            }
            let after = out.clone();
            let told = Left {
                after: &after,
                lists,
                level,
            };
            self.cells_read(env, parts, range, changes, (lists, Some(told)), &mut out);
            if out.iter().flatten().count() == known {
                break;
            }
        }
        out
    }

    /// Notes in `out` what those cells hold after the rounds of `range` of which it does
    /// not say it.
    fn cells_read(
        &mut self,
        env: &Env<'p>,
        parts: &Loop<'_>,
        range: (&str, &str),
        changes: &Changes<'_>,
        (lists, told): (bool, Option<Left<'_>>),
        out: &mut [Option<Sym>],
    ) {
        self.shared.readings += 1;
        let mut sums = Vec::new();
        let mut appends = Vec::new();
        let mut others = Vec::new();
        for (k, cell) in changes.cells.iter().enumerate() {
            if changes.walked == Some(k) || out[k].is_some() {
                continue;
            }
            match self.get(env, cell) {
                Sym::Int(_) | Sym::Dec(_) if may_add(parts.body, cell) => sums.push(k),
                Sym::List(_) | Sym::Items(..) => appends.push(k),
                _ => others.push(k),
            }
        }
        for (group, added) in [(sums, true), (appends, false)] {
            if group.is_empty() || (!added && !lists) {
                continue;
            }
            let read = |unit: &mut Self, group: &[usize]| {
                let mut other = Vec::new();
                let known = unit.attempt(|unit| match added {
                    true => unit.added(env, parts, range, changes, told, group),
                    false => unit.picked(env, parts, range, changes, (group, told), &mut other),
                });
                (known, other)
            };
            // Together, since one may read the others; the lists that rounds do not append
            // to are left out, and only where no such one is in the way each is read alone.
            let mut left = group.clone();
            let known = loop {
                let (known, other) = read(self, &left);
                let many = left.len();
                left.retain(|k| !other.contains(k));
                if known.is_some() || left.is_empty() {
                    break known;
                }
                if left.len() < many {
                    continue;
                }
                break (many > 1 && !added).then(|| {
                    (left.iter())
                        .filter_map(|k| read(self, &[*k]).0)
                        .flatten()
                        .collect()
                });
            };
            for (k, value) in known.into_iter().flatten() {
                out[k] = Some(value);
            }
            if added {
                others.extend(group.into_iter().filter(|k| out[*k].is_none()));
            }
        }
        if lists {
            for (k, value) in self.written(env, parts, range, changes, told, &others) {
                out[k] = Some(value);
            }
        }
    }

    /// The type of what `cell` holds; `None` for the state of a dimension.
    pub(super) fn cell_type(&mut self, env: &Env<'p>, cell: &Cell) -> Option<Ty> {
        match cell {
            Cell::Slot(s) => {
                let function = env.function.expect("a loop is in a function");
                Some(function.refined.lets[*s].clone())
            }
            Cell::Part {
                root,
                path,
                leaf: Leaf::Field(k),
            } => {
                let whole = env.lets[*root].clone().expect("declared before the loop");
                match self.entity_at(env, whole, path) {
                    Sym::Entity { entity, .. } => Some(self.owner(entity).field_type(*k)),
                    other => unreachable!("a part of an entity, not {other:?}"),
                }
            }
            _ => None,
        }
    }

    /// A value `cell` may hold about which nothing is known but its type;
    /// for the walked list, the others while a round changes its entity.
    pub(super) fn unknown_cell(&mut self, env: &Env<'p>, cell: &Cell, what: &str) -> Sym {
        if let Some(ty) = self.cell_type(env, cell) {
            return self.changing(&ty, what);
        }
        let Sym::Record(_, parts) = self.get(env, cell) else {
            unreachable!("the state of a dimension")
        };
        let Cell::Part {
            root,
            path,
            leaf: Leaf::State(d),
        } = cell
        else {
            unreachable!("the state of a dimension")
        };
        let whole = env.lets[*root].clone().expect("declared before the loop");
        let Sym::Entity { entity, .. } = self.entity_at(env, whole, path) else {
            unreachable!("a part of an entity");
        };
        let owner = self.owner(entity);
        let ty = match entity < self.program.entities.len() {
            true => Ty::EntityRef(owner.name.to_string()),
            false => Ty::Aggregate(owner.name.to_string()),
        };
        // Some state of it: that of some whole one.
        let Sym::Entity { tags, held, .. } = self.changing(&ty, what) else {
            unreachable!("an entity");
        };
        let mut some = vec![Sym::Int(tags[*d].clone())];
        some.extend_from_slice(&held[self.held_range(entity, *d)]);
        debug_assert_eq!(some.len(), parts.len());
        Sym::Record(usize::MAX, some)
    }

    /// `new`, some value of `cell` in or after a loop whose body is `body`:
    /// where the rounds change it only by calls of actions, what none of
    /// those actions changes is as it was.
    pub(super) fn acted_on(
        &mut self,
        env: &Env<'p>,
        cell: &Cell,
        body: &[FnStmt],
        mut new: Sym,
    ) -> Sym {
        let mut called = Vec::new();
        let Cell::Slot(slot) = cell else {
            return new;
        };
        if !matches!(new, Sym::Entity { .. }) || acts(body, *slot, &mut called).is_none() {
            return new;
        }
        let mut changed = Vec::new();
        for (owner, action) in called {
            let body = &self.body_of(owner, action).body;
            let mut values = Vec::new();
            given(body, 0, &mut values);
            for value in values {
                // It starts as the aggregate it is given.
                let known = value.is_some_and(|value| {
                    *value == Expr::Param(0) || parts_changed(value, 0, &[], &mut changed)
                });
                if !known {
                    return new;
                }
            }
        }
        let changed: Vec<Leaf> = (changed.iter())
            .filter_map(|cell| match cell {
                Cell::Part { path, leaf, .. } => {
                    Some(path.first().map_or(*leaf, |step| Leaf::Field(step.field)))
                }
                Cell::Slot(_) => None,
            })
            .collect();
        let old = self.get(env, cell);
        let Sym::Entity { entity, .. } = &old else {
            unreachable!("the aggregate acted on");
        };
        let owner = self.owner(*entity);
        let leaves = (0..owner.fields.len())
            .map(Leaf::Field)
            .chain((0..owner.dims.len()).map(Leaf::State));
        for leaf in leaves.filter(|leaf| !changed.contains(leaf)) {
            let (was, is) = (self.leaf(&old, leaf), self.leaf(&new, leaf));
            // What is known of the new one is known of the old one's part.
            let same = match (leaf, &was, &is) {
                (_, Sym::List(_) | Sym::Items(..), _) => None,
                (Leaf::Field(k), ..) => {
                    let ty = self.owner(*entity).fields[k].ty.clone();
                    Some(self.same(&ty, &was, &is))
                }
                (Leaf::State(_), Sym::Record(_, a), Sym::Record(_, b)) => match (&a[0], &b[0]) {
                    (Sym::Int(a), Sym::Int(b)) => Some(format!("(= {a} {b})")),
                    _ => None,
                },
                _ => None,
            };
            if let Some(same) = same
                && self.bound == 0
                && self.position.is_empty()
            {
                self.learn(same);
            }
            self.set_leaf(&mut new, leaf, &was);
        }
        new
    }

    /// `opaque`, where what is changed need not keep its invariants yet.
    fn changing(&mut self, ty: &Ty, what: &str) -> Sym {
        let outer = std::mem::replace(&mut self.unknown_entities, true);
        let value = self.opaque(ty, what);
        self.unknown_entities = outer;
        value
    }
}

impl Changes<'_> {
    /// One cell for each place. An entity at a position that differs per
    /// round is its whole list, `walked` where that is the list the loop
    /// walks and each round changes only the entity it is about.
    fn settle(&mut self, parts: &Loop<'_>, inside: &[usize]) {
        let walked = match (parts.from, walked_list(parts.to)) {
            (Expr::Int(0), list) => list,
            _ => None,
        };
        let own = Cell::Part {
            root: walked.as_ref().map_or(usize::MAX, |w| w.0),
            path: walked.as_ref().map_or(Vec::new(), |w| w.1.clone()),
            leaf: Leaf::Field(walked.as_ref().map_or(usize::MAX, |w| w.2)),
        };
        let mut only_own = true;
        let mut of_each = Vec::new();
        for cell in &mut self.cells {
            let mut each = None;
            if let Cell::Part { path, leaf, .. } = cell
                && let Some(k) = (path.iter())
                    .position(|p| p.position == parts.slot || inside.contains(&p.position))
            {
                if path[k].position == parts.slot {
                    each = Some(Part {
                        lists: path[k + 1..].iter().map(|p| p.field).collect(),
                        leaf: *leaf,
                    });
                }
                *leaf = Leaf::Field(path[k].field);
                path.truncate(k);
            }
            if *cell == own {
                only_own &= each.is_some();
                of_each.extend(each);
            }
        }
        // A place inside a list that is a place itself is that list.
        let cells = std::mem::take(&mut self.cells);
        for cell in &cells {
            let within = |list: &Cell| match (cell, list) {
                (
                    Cell::Part { root, path, .. },
                    Cell::Part {
                        root: r,
                        path: p,
                        leaf: Leaf::Field(field),
                    },
                ) => {
                    root == r && path.starts_with(p) && {
                        path.get(p.len()).is_some_and(|s| s.field == *field)
                    }
                }
                _ => false,
            };
            match cells.iter().find(|list| within(list)) {
                Some(list) => only_own &= *list != own,
                None if !self.cells.contains(cell) => self.cells.push(cell.clone()),
                None => {}
            }
        }
        self.walked = self.cells.iter().position(|c| only_own && *c == own);
        self.of_each = of_each;
    }
}

/// What a formula says, with the names it binds itself (`each_name`)
/// numbered in the order they stand in it.
fn bound_in_order(said: &str) -> String {
    let mut order: Vec<&str> = Vec::new();
    let mut out = String::with_capacity(said.len());
    let mut rest = said;
    while let Some(at) = rest.find("|each ") {
        let end = at + 1 + rest[at + 1..].find('|').expect("a name ends") + 1;
        let name = &rest[at..end];
        let k = (order.iter().position(|n| *n == name)).unwrap_or_else(|| {
            order.push(name);
            order.len() - 1
        });
        out.push_str(&rest[..at]);
        let _ = write!(out, "|each {k}|");
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

/// The terms of a value, in order; `None` for one with a list.
fn terms(sym: &Sym, out: &mut Vec<String>) -> Option<()> {
    match sym {
        Sym::Bool(t) | Sym::Int(t) | Sym::Dec(t) | Sym::Text(t) => out.push(t.clone()),
        Sym::Record(_, parts) => parts.iter().try_for_each(|p| terms(p, out))?,
        Sym::Option { some, value } => {
            out.push(some.clone());
            terms(value, out)?;
        }
        Sym::Choice { tag, cases } => {
            out.push(tag.clone());
            cases.iter().try_for_each(|c| terms(c, out))?;
        }
        Sym::List(_) | Sym::Items(..) | Sym::Entity { .. } => return None,
    }
    Some(())
}

/// `sym` with its terms replaced, in the order of `terms`.
fn with_terms(sym: &Sym, next: &mut dyn FnMut() -> String) -> Sym {
    match sym {
        Sym::Bool(_) => Sym::Bool(next()),
        Sym::Int(_) => Sym::Int(next()),
        Sym::Dec(_) => Sym::Dec(next()),
        Sym::Text(_) => Sym::Text(next()),
        Sym::Record(value, parts) => {
            Sym::Record(*value, parts.iter().map(|p| with_terms(p, next)).collect())
        }
        Sym::Option { value, .. } => Sym::Option {
            some: next(),
            value: Box::new(with_terms(value, next)),
        },
        Sym::Choice { cases, .. } => Sym::Choice {
            tag: next(),
            cases: cases.iter().map(|c| with_terms(c, next)).collect(),
        },
        other => other.clone(),
    }
}

/// When a round puts a value in a place, and which: `term` is what the
/// place holds after it. `None` when that hangs on what it held.
fn puts(term: &str, held: &str) -> Option<(String, Option<String>)> {
    if term == held {
        return Some(("false".to_string(), None));
    }
    if let Some(["ite", cond, a, b]) = parts(term).as_deref() {
        let ((when, x), (or, y)) = (puts(a, held)?, puts(b, held)?);
        let value = match (x, y) {
            (Some(x), Some(y)) if x != y => Some(format!("(ite {cond} {x} {y})")),
            (x, y) => x.or(y),
        };
        let cond = match (when.as_str(), or.as_str()) {
            ("true", "false") => cond.to_string(),
            ("false", "true") => format!("(not {cond})"),
            (a, b) if a == b => a.to_string(),
            (a, b) => format!("(ite {cond} {a} {b})"),
        };
        return Some((cond, value));
    }
    (!term.contains(MARK)).then(|| ("true".to_string(), Some(term.to_string())))
}
