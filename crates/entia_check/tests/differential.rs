//! Differential test of the state model checker (PLAN.md E2, actions since
//! E3, private actions and calls since E4, owned lists, `if` and `for each`
//! since E5): random Core aggregates, with multi-dimension moves,
//! delete actions, several start states, private actions and acyclic calls,
//! owned lists changed by key, `append`, `remove` and `for each`, and branches
//! are checked by the Rust checker and, when `ENTIA_REF` names the
//! Lean reference program (`proofs/.lake/build/bin/entia-ref`), by the Lean
//! checker too; the results must be identical. `scripts/check.sh` sets
//! `ENTIA_REF`. Without it, only implementation-independent properties of
//! the Rust results are checked.

use entia_check::core::{
    Action, AggregateDecl, Create, Dimension, Invariant, Move, OwnedList, Program, State, Stmt,
    TagExpr,
};
use entia_check::lower::{each_limits, lower};
use entia_check::model::{AggregateResult, check_aggregate};
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::io::Write;
use std::process::{Command, Stdio};

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

/// What a generated body may still change, so that every branch path
/// changes a dimension and an owned list at most once (SPEC.md §7.12.3).
#[derive(Clone)]
struct Free {
    dims: Vec<usize>,
    lists: Vec<usize>,
}

/// The shape of the aggregate being generated.
struct Shape {
    sizes: Vec<usize>,
    /// Per owned list, the sizes of the line dimensions.
    lists: Vec<Vec<usize>>,
}

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn states(&mut self, size: usize) -> Vec<usize> {
        let mut out: Vec<usize> = (0..size).filter(|_| self.below(2) == 0).collect();
        if out.is_empty() {
            out.push(self.below(size));
        }
        out
    }

    /// A tag expression; `line`: inside a `for each` over that list, so
    /// loop-line atoms are allowed.
    fn expr(&mut self, shape: &Shape, depth: usize, line: Option<usize>) -> TagExpr {
        let choice = if depth == 0 {
            self.below(3)
        } else {
            self.below(8)
        };
        match choice {
            0 | 3 => {
                let d = self.below(shape.sizes.len());
                TagExpr::Is(d, self.states(shape.sizes[d]))
            }
            1 if !shape.lists.is_empty() => {
                let l = self.below(shape.lists.len());
                if shape.lists[l].is_empty() {
                    return TagExpr::Lit(true);
                }
                let d = self.below(shape.lists[l].len());
                let states = self.states(shape.lists[l][d]);
                if self.below(2) == 0 {
                    TagExpr::All(l, d, states)
                } else {
                    TagExpr::Any(l, d, states)
                }
            }
            2 if line.is_some() => {
                let l = line.unwrap();
                // A condition on the loop entity's own lists (SPEC.md
                // §7.14.10): opaque here, one of four atoms.
                if self.below(2) == 0 {
                    return TagExpr::Sub(self.below(2) == 0, 0, 0, vec![self.below(2)]);
                }
                if shape.lists[l].is_empty() {
                    return TagExpr::Lit(false);
                }
                let d = self.below(shape.lists[l].len());
                TagExpr::Line(d, self.states(shape.lists[l][d]))
            }
            4 => TagExpr::Not(Box::new(self.expr(shape, depth - 1, line))),
            5 => TagExpr::And(
                Box::new(self.expr(shape, depth - 1, line)),
                Box::new(self.expr(shape, depth - 1, line)),
            ),
            6 => TagExpr::Or(
                Box::new(self.expr(shape, depth - 1, line)),
                Box::new(self.expr(shape, depth - 1, line)),
            ),
            // An invariant written inside the entity (SPEC.md §7.14.8).
            7 if shape.lists.iter().any(|l| !l.is_empty()) => {
                let l = self.below(shape.lists.len());
                if shape.lists[l].is_empty() {
                    return TagExpr::Lit(true);
                }
                TagExpr::Each(l, Box::new(self.own(&shape.lists[l], 2)))
            }
            _ => TagExpr::Lit(self.below(4) != 0),
        }
    }

    /// A condition on one entity's own dimensions, of the given sizes.
    fn own(&mut self, sizes: &[usize], depth: usize) -> TagExpr {
        let choice = if depth == 0 { 0 } else { self.below(5) };
        match choice {
            0 | 1 => {
                let d = self.below(sizes.len());
                TagExpr::Is(d, self.states(sizes[d]))
            }
            2 => TagExpr::Not(Box::new(self.own(sizes, depth - 1))),
            3 => TagExpr::And(
                Box::new(self.own(sizes, depth - 1)),
                Box::new(self.own(sizes, depth - 1)),
            ),
            _ => TagExpr::Or(
                Box::new(self.own(sizes, depth - 1)),
                Box::new(self.own(sizes, depth - 1)),
            ),
        }
    }

    fn take(&mut self, from: &mut Vec<usize>) -> usize {
        from.remove(self.below(from.len()))
    }

    /// The body of a `for each` over list `l`: filter moves of line
    /// dimensions not yet moved on this path, and `if`.
    fn each_body(
        &mut self,
        shape: &Shape,
        l: usize,
        free: &mut Vec<usize>,
        depth: usize,
    ) -> Vec<Stmt> {
        let mut out = Vec::new();
        for _ in 0..1 + self.below(2) {
            match self.below(6) {
                0 if depth > 0 => {
                    let mut then = free.clone();
                    let mut otherwise = free.clone();
                    // Often a condition on the loop entity's own lists
                    // alone (SPEC.md §7.14.10).
                    // Or a condition on its data (SPEC.md §7.56).
                    let cond = match self.below(5) {
                        0 => TagExpr::Sub(self.below(2) == 0, 0, 0, vec![self.below(2)]),
                        1 | 2 => TagExpr::Data(l, self.below(2)),
                        _ => self.expr(shape, 1, Some(l)),
                    };
                    out.push(Stmt::If {
                        cond,
                        then: self.each_body(shape, l, &mut then, depth - 1),
                        otherwise: if self.below(2) == 0 {
                            Vec::new()
                        } else {
                            self.each_body(shape, l, &mut otherwise, depth - 1)
                        },
                    });
                    free.retain(|d| then.contains(d) && otherwise.contains(d));
                }
                _ if !free.is_empty() => {
                    let dim = self.take(free);
                    let size = shape.lists[l][dim];
                    out.push(Stmt::Move(Move {
                        dim,
                        sources: self.states(size),
                        target: self.below(size),
                    }));
                }
                _ => {}
            }
        }
        out
    }

    /// The members of a change action's body or of a branch of an `if`.
    fn body(&mut self, shape: &Shape, free: &mut Free, depth: usize) -> Vec<Stmt> {
        let mut out = Vec::new();
        let count = [1, 1, 2, 2, 3, 0][self.below(6)];
        for _ in 0..count {
            match self.below(10) {
                0 | 1 if depth > 0 => {
                    let mut then = free.clone();
                    let mut otherwise = free.clone();
                    out.push(Stmt::If {
                        cond: self.expr(shape, 2, None),
                        then: self.body(shape, &mut then, depth - 1),
                        otherwise: if self.below(2) == 0 {
                            Vec::new()
                        } else {
                            self.body(shape, &mut otherwise, depth - 1)
                        },
                    });
                    free.dims
                        .retain(|d| then.dims.contains(d) && otherwise.dims.contains(d));
                    free.lists
                        .retain(|l| then.lists.contains(l) && otherwise.lists.contains(l));
                }
                3..=5 if !free.lists.is_empty() => {
                    let l = self.take(&mut free.lists);
                    let mut dims: Vec<usize> = (0..shape.lists[l].len()).collect();
                    match self.below(6) {
                        0 => out.push(Stmt::Append(l)),
                        1 => out.push(Stmt::Remove(l)),
                        2 | 3 => out.push(Stmt::ForEach {
                            list: l,
                            body: self.each_body(shape, l, &mut dims, 2),
                        }),
                        _ => {
                            // Members that address one line by key.
                            for _ in 0..1 + self.below(2) {
                                if self.below(4) == 0 {
                                    out.push(Stmt::Touch(l));
                                } else if !dims.is_empty() {
                                    let dim = self.take(&mut dims);
                                    let size = shape.lists[l][dim];
                                    out.push(Stmt::Line {
                                        list: l,
                                        dim,
                                        sources: self.states(size),
                                        target: self.below(size),
                                    });
                                }
                            }
                        }
                    }
                }
                _ if !free.dims.is_empty() => {
                    let dim = self.take(&mut free.dims);
                    out.push(Stmt::Move(Move {
                        dim,
                        sources: self.states(shape.sizes[dim]),
                        target: self.below(shape.sizes[dim]),
                    }));
                }
                _ => {}
            }
        }
        out
    }

    fn aggregate(&mut self, n: usize) -> AggregateDecl {
        let sizes: Vec<usize> = (0..1 + self.below(3)).map(|_| 1 + self.below(4)).collect();
        // At most six line tags in all, so the state space stays small.
        let lists: Vec<Vec<usize>> = match self.below(8) {
            0 | 1 => vec![],
            2 | 3 => vec![vec![1 + self.below(3)]],
            4 => vec![vec![2, 1 + self.below(3)]],
            5 => vec![vec![3], vec![1 + self.below(3)]],
            6 => vec![vec![2, 2], vec![1 + self.below(2)]],
            _ => vec![vec![]],
        };
        let shape = Shape { sizes, lists };
        let dimensions = |prefix: &str, sizes: &[usize]| -> Vec<Dimension> {
            sizes
                .iter()
                .enumerate()
                .map(|(i, &s)| Dimension {
                    name: format!("{prefix}{i}"),
                    states: (0..s)
                        .map(|j| State {
                            name: format!("S{j}"),
                            fields: vec![],
                        })
                        .collect(),
                })
                .collect()
        };
        let all = Free {
            dims: (0..shape.sizes.len()).collect(),
            lists: (0..shape.lists.len()).collect(),
        };
        // What every action's own body leaves unchanged.
        let mut left: Vec<Free> = Vec::new();
        let mut actions: Vec<Action> = (0..self.below(8))
            .map(|k| {
                let guard = if self.below(2) == 0 {
                    TagExpr::Lit(true)
                } else {
                    self.expr(&shape, 2, None)
                };
                let delete = self.below(6) == 0;
                let mut free = all.clone();
                let body = if delete {
                    Vec::new()
                } else {
                    self.body(&shape, &mut free, 2)
                };
                left.push(free);
                Action {
                    name: format!("a{k}"),
                    delete,
                    private: !delete && self.below(3) == 0,
                    guard,
                    body,
                }
            })
            .collect();
        // Calls go to private actions later in the list (no cycles) whose
        // expansion changes other dimensions and lists (E0222 holds for the
        // expansion).
        for k in (0..actions.len()).rev() {
            if actions[k].delete {
                continue;
            }
            for callee in k + 1..actions.len() {
                let disjoint = all
                    .dims
                    .iter()
                    .all(|d| left[k].dims.contains(d) || left[callee].dims.contains(d))
                    && all
                        .lists
                        .iter()
                        .all(|l| left[k].lists.contains(l) || left[callee].lists.contains(l));
                if actions[callee].private && self.below(3) != 0 && disjoint {
                    let at = self.below(actions[k].body.len() + 1);
                    actions[k].body.insert(at, Stmt::Call(callee));
                    let theirs = left[callee].clone();
                    left[k].dims.retain(|d| theirs.dims.contains(d));
                    left[k].lists.retain(|l| theirs.lists.contains(l));
                }
            }
        }
        let creates = (0..[0, 0, 1, 2, 3][self.below(5)])
            .map(|c| Create {
                name: format!("new{c}"),
                start: shape.sizes.iter().map(|&s| self.below(s)).collect(),
            })
            .collect();
        let invariants = (0..self.below(4))
            .map(|i| Invariant {
                name: format!("inv{i}"),
                // Half of them exclude one corner of the state space, which
                // takes some steps to reach.
                expr: if self.below(2) == 0 {
                    self.expr(&shape, 3, None)
                } else {
                    let d = self.below(shape.sizes.len());
                    let corner = TagExpr::Is(d, vec![shape.sizes[d] - 1]);
                    let other = self.expr(&shape, 0, None);
                    TagExpr::Not(Box::new(TagExpr::And(Box::new(corner), Box::new(other))))
                },
            })
            .collect();
        AggregateDecl {
            name: format!("E{n}"),
            fields: vec![],
            dims: dimensions("d", &shape.sizes),
            lists: shape
                .lists
                .iter()
                .enumerate()
                .map(|(l, sizes)| OwnedList {
                    name: format!("list{l}"),
                    entity: format!("L{l}"),
                    dims: dimensions("s", sizes),
                    // A quarter of the lists have other start states than
                    // the first (SPEC.md §7.1): a non-empty set per
                    // dimension.
                    starts: if self.below(4) == 0 {
                        sizes
                            .iter()
                            .map(|&n| {
                                let set: Vec<usize> =
                                    (0..n).filter(|_| self.below(2) == 0).collect();
                                if set.is_empty() {
                                    vec![self.below(n)]
                                } else {
                                    set
                                }
                            })
                            .collect()
                    } else {
                        sizes.iter().map(|_| vec![0]).collect()
                    },
                    lists: Vec::new(),
                })
                .collect(),
            creates,
            actions,
            invariants,
        }
    }
}

// ---- an independent reading of SPEC.md §7.14.7 ----------------------------
//
// The abstract state is the aggregate's tag followed, per owned list, by one
// capped count (0 none, 1 one, 2 many) per line tag. This executes an action
// on it directly, with no lowering into flat steps.

/// Where the counts of each list start, and its line dimension sizes.
struct Lists {
    base: Vec<usize>,
    sizes: Vec<Vec<usize>>,
    /// Per list, its start tags in increasing order.
    starts: Vec<Vec<usize>>,
}

impl Lists {
    fn of(e: &AggregateDecl) -> Lists {
        let mut base = Vec::new();
        let mut next = e.dims.len();
        let sizes: Vec<Vec<usize>> = e
            .lists
            .iter()
            .map(|l| l.dims.iter().map(|d| d.states.len()).collect())
            .collect();
        for s in &sizes {
            base.push(next);
            next += s.iter().product::<usize>();
        }
        let mut lists = Lists {
            base,
            sizes,
            starts: Vec::new(),
        };
        // A line tag is a start tag when every one of its states is a
        // start state of its dimension.
        lists.starts = e
            .lists
            .iter()
            .enumerate()
            .map(|(l, list)| {
                (0..lists.tags(l))
                    .filter(|&t| {
                        let states = lists.states(l, t);
                        states
                            .iter()
                            .enumerate()
                            .all(|(d, s)| list.starts[d].contains(s))
                    })
                    .collect()
            })
            .collect();
        lists
    }

    fn tags(&self, l: usize) -> usize {
        self.sizes[l].iter().product()
    }

    /// The states of a tag, one per line dimension (the first dimension is
    /// the most significant digit).
    fn states(&self, l: usize, tag: usize) -> Vec<usize> {
        let mut out = vec![0; self.sizes[l].len()];
        let mut rest = tag;
        for d in (0..out.len()).rev() {
            out[d] = rest % self.sizes[l][d];
            rest /= self.sizes[l][d];
        }
        out
    }

    fn tag(&self, l: usize, states: &[usize]) -> usize {
        states
            .iter()
            .zip(&self.sizes[l])
            .fold(0, |acc, (s, size)| acc * size + s)
    }
}

/// What a condition on the loop entity's own lists answers for one entity
/// (SPEC.md §7.14.10).
type Oracle<'a> = &'a dyn Fn(&TagExpr) -> bool;

/// `line`: the list and the states of the loop's line, and what it answers
/// on its own lists.
fn holds(
    lists: &Lists,
    e: &TagExpr,
    state: &[usize],
    line: Option<(usize, &[usize], Oracle<'_>)>,
) -> bool {
    let present = |l: usize| {
        (0..lists.tags(l))
            .filter(|&t| state[lists.base[l] + t] > 0)
            .map(|t| lists.states(l, t))
            .collect::<Vec<_>>()
    };
    match e {
        TagExpr::Is(d, states) => states.contains(&state[*d]),
        TagExpr::Not(a) => !holds(lists, a, state, line),
        TagExpr::And(a, b) => holds(lists, a, state, line) && holds(lists, b, state, line),
        TagExpr::Or(a, b) => holds(lists, a, state, line) || holds(lists, b, state, line),
        TagExpr::Lit(b) => *b,
        TagExpr::All(l, d, states) => present(*l).iter().all(|t| states.contains(&t[*d])),
        TagExpr::Any(l, d, states) => present(*l).iter().any(|t| states.contains(&t[*d])),
        TagExpr::Each(l, p) => present(*l).iter().all(|t| p.eval(t)),
        TagExpr::Line(d, states) => line.is_some_and(|(_, t, _)| states.contains(&t[*d])),
        TagExpr::Sub(..) | TagExpr::Data(..) => line.is_some_and(|(_, _, answer)| answer(e)),
        // Not generated: the bodies here have no part on data outside a loop.
        TagExpr::Value(_) => false,
    }
}

/// What one run of a body does to an owned list.
enum ListOp<'a> {
    /// The moves of the one line addressed by key.
    ByKey(Vec<(usize, &'a [usize], usize)>),
    Append,
    Remove,
    Each(&'a [Stmt]),
}

/// The changes of a body in `state`, calls pasted in; `None` when a callee's
/// guard is false.
fn collect<'a>(
    e: &'a AggregateDecl,
    lists: &Lists,
    body: &'a [Stmt],
    state: &[usize],
    moves: &mut Vec<&'a Move>,
    ops: &mut Vec<(usize, ListOp<'a>)>,
) -> Option<()> {
    for stmt in body {
        match stmt {
            Stmt::Move(m) => moves.push(m),
            Stmt::Call(k) => {
                let callee = &e.actions[*k];
                if !holds(lists, &callee.guard, state, None) {
                    return None;
                }
                collect(e, lists, &callee.body, state, moves, ops)?;
            }
            Stmt::Line {
                list,
                dim,
                sources,
                target,
            } => match ops.iter_mut().find(|(l, _)| l == list) {
                Some((_, ListOp::ByKey(line))) => line.push((*dim, sources, *target)),
                Some(_) => panic!("generated a list changed twice"),
                None => ops.push((*list, ListOp::ByKey(vec![(*dim, sources, *target)]))),
            },
            Stmt::Touch(list) => {
                if !ops.iter().any(|(l, _)| l == list) {
                    ops.push((*list, ListOp::ByKey(Vec::new())));
                }
            }
            Stmt::Append(l) => ops.push((*l, ListOp::Append)),
            Stmt::Remove(l) => ops.push((*l, ListOp::Remove)),
            Stmt::ForEach { list, body } => ops.push((*list, ListOp::Each(body))),
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let branch = if holds(lists, cond, state, None) {
                    then
                } else {
                    otherwise
                };
                collect(e, lists, branch, state, moves, ops)?;
            }
        }
    }
    Some(())
}

/// The conditions on the loop entity's own lists and data in a `for each`
/// body.
fn subs(body: &[Stmt], out: &mut Vec<TagExpr>) {
    fn of(e: &TagExpr, out: &mut Vec<TagExpr>) {
        match e {
            TagExpr::Sub(..) | TagExpr::Data(..) => {
                if !out.contains(e) {
                    out.push(e.clone());
                }
            }
            TagExpr::Not(a) => of(a, out),
            TagExpr::And(a, b) | TagExpr::Or(a, b) => {
                of(a, out);
                of(b, out);
            }
            _ => {}
        }
    }
    for stmt in body {
        if let Stmt::If {
            cond,
            then,
            otherwise,
        } = stmt
        {
            of(cond, out);
            subs(then, out);
            subs(otherwise, out);
        }
    }
}

/// One line through a `for each` body: its new states.
fn map_line(
    lists: &Lists,
    l: usize,
    body: &[Stmt],
    state: &[usize],
    before: &[usize],
    answer: Oracle<'_>,
    after: &mut Vec<usize>,
) -> Option<()> {
    for stmt in body {
        match stmt {
            Stmt::Move(m) => {
                if m.sources.contains(&before[m.dim]) {
                    after[m.dim] = m.target;
                }
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let branch = if holds(lists, cond, state, Some((l, before, answer))) {
                    then
                } else {
                    otherwise
                };
                map_line(lists, l, branch, state, before, answer, after)?;
            }
            other => panic!("generated {other:?} inside for each"),
        }
    }
    Some(())
}

fn less(count: usize) -> Vec<usize> {
    match count {
        1 => vec![0],
        // From many, one or many are left.
        _ => vec![1, 2],
    }
}

/// Every state public action `k` can lead to from `state` (a delete action
/// leads nowhere); `None` when it is not enabled there.
fn successors(
    e: &AggregateDecl,
    lists: &Lists,
    state: &[usize],
    k: usize,
) -> Option<Vec<Vec<usize>>> {
    let action = &e.actions[k];
    if action.private || !holds(lists, &action.guard, state, None) {
        return None;
    }
    if action.delete {
        return Some(Vec::new());
    }
    let (mut moves, mut ops) = (Vec::new(), Vec::new());
    collect(e, lists, &action.body, state, &mut moves, &mut ops)?;
    let mut next = state.to_vec();
    for m in moves {
        if !m.sources.contains(&state[m.dim]) {
            return None;
        }
        next[m.dim] = m.target;
    }
    let mut out = vec![next];
    for (l, op) in ops {
        let base = lists.base[l];
        let count = |t: usize| state[base + t];
        // The ways this list can end up: its new counts.
        let mut ways: Vec<Vec<usize>> = Vec::new();
        let counts: Vec<usize> = (0..lists.tags(l)).map(count).collect();
        match op {
            ListOp::Append => {
                for &t in &lists.starts[l] {
                    let mut c = counts.clone();
                    c[t] = (c[t] + 1).min(2);
                    ways.push(c);
                }
            }
            ListOp::Remove => {
                for t in (0..lists.tags(l)).filter(|&t| count(t) > 0) {
                    for left in less(count(t)) {
                        let mut c = counts.clone();
                        c[t] = left;
                        ways.push(c);
                    }
                }
            }
            ListOp::ByKey(line) => {
                for s in (0..lists.tags(l)).filter(|&t| count(t) > 0) {
                    let before = lists.states(l, s);
                    if !line
                        .iter()
                        .all(|(d, sources, _)| sources.contains(&before[*d]))
                    {
                        continue;
                    }
                    let mut after = before.clone();
                    for (d, _, target) in &line {
                        after[*d] = *target;
                    }
                    let t = lists.tag(l, &after);
                    if t == s {
                        ways.push(counts.clone());
                        continue;
                    }
                    for left in less(count(s)) {
                        let mut c = counts.clone();
                        c[s] = left;
                        c[t] = (c[t] + 1).min(2);
                        ways.push(c);
                    }
                }
            }
            ListOp::Each(body) => {
                // Each entity answers the conditions on its own lists its
                // own way: per present tag, the tags its entities may end
                // in, and how many go each way (one entity: one way; many:
                // any capped counts that make many).
                let mut atoms = Vec::new();
                subs(body, &mut atoms);
                let mut sums: Vec<Vec<usize>> = vec![vec![0; counts.len()]];
                for s in (0..lists.tags(l)).filter(|&t| count(t) > 0) {
                    let before = lists.states(l, s);
                    let mut ends: Vec<usize> = Vec::new();
                    for mask in 0..1usize << atoms.len() {
                        let answer = |x: &TagExpr| {
                            atoms
                                .iter()
                                .position(|a| a == x)
                                .is_some_and(|k| mask >> k & 1 == 1)
                        };
                        let mut after = before.clone();
                        if map_line(lists, l, body, state, &before, &answer, &mut after).is_some() {
                            let t = lists.tag(l, &after);
                            if !ends.contains(&t) {
                                ends.push(t);
                            }
                        }
                    }
                    if ends.is_empty() {
                        return None;
                    }
                    let splits: Vec<Vec<usize>> = (0..3usize.pow(ends.len() as u32))
                        .map(|mut n| {
                            (0..ends.len())
                                .map(|_| {
                                    let k = n % 3;
                                    n /= 3;
                                    k
                                })
                                .collect::<Vec<usize>>()
                        })
                        .filter(|split| {
                            let total: usize = split.iter().sum();
                            if count(s) == 1 {
                                total == 1
                            } else {
                                total >= 2
                            }
                        })
                        .collect();
                    sums = sums
                        .iter()
                        .flat_map(|c| {
                            splits.iter().map(|split| {
                                let mut c = c.clone();
                                for (&t, &k) in ends.iter().zip(split) {
                                    c[t] += k;
                                }
                                c
                            })
                        })
                        .collect();
                }
                for c in sums {
                    let c: Vec<usize> = c.into_iter().map(|k| k.min(2)).collect();
                    if !ways.contains(&c) {
                        ways.push(c);
                    }
                }
            }
        }
        out = out
            .iter()
            .flat_map(|next| {
                ways.iter().map(move |c| {
                    let mut next = next.clone();
                    next[base..base + c.len()].copy_from_slice(c);
                    next
                })
            })
            .collect();
    }
    Some(out)
}

fn initials(e: &AggregateDecl, lists: &Lists) -> Vec<Vec<usize>> {
    let total = lists
        .base
        .last()
        .map_or(e.dims.len(), |b| b + lists.tags(lists.base.len() - 1));
    if e.creates.is_empty() {
        return vec![vec![0; total]];
    }
    let mut out = Vec::new();
    for c in &e.creates {
        // Every list starts with none, one or many lines in each start tag.
        let mut starts = vec![{
            let mut s = c.start.clone();
            s.resize(total, 0);
            s
        }];
        for (l, &base) in lists.base.iter().enumerate() {
            for &t in &lists.starts[l] {
                starts = starts
                    .iter()
                    .flat_map(|s| {
                        (0..3).map(move |count| {
                            let mut s = s.clone();
                            s[base + t] = count;
                            s
                        })
                    })
                    .collect();
            }
        }
        out.extend(starts);
    }
    out
}

/// Every reachable state with its distance from the initial states, and the
/// actions that are enabled somewhere, by plain BFS.
fn explore(e: &AggregateDecl, lists: &Lists) -> (HashMap<Vec<usize>, usize>, BTreeSet<usize>) {
    let mut seen = HashMap::new();
    let mut live = BTreeSet::new();
    let mut queue = VecDeque::new();
    for start in initials(e, lists) {
        if !seen.contains_key(&start) {
            seen.insert(start.clone(), 0);
            queue.push_back((start, 0));
        }
    }
    while let Some((state, distance)) = queue.pop_front() {
        for k in 0..e.actions.len() {
            let Some(all) = successors(e, lists, &state, k) else {
                continue;
            };
            if e.actions[k].delete || !all.is_empty() {
                live.insert(k);
            }
            for next in all {
                if !seen.contains_key(&next) {
                    seen.insert(next.clone(), distance + 1);
                    queue.push_back((next, distance + 1));
                }
            }
        }
    }
    (seen, live)
}

/// Implementation-independent properties of one result.
fn check_properties(e: &AggregateDecl, r: &AggregateResult) {
    let lists = Lists::of(e);
    let (reachable, live) = explore(e, &lists);
    let lowered = lower(e);
    let reported: Vec<usize> = r.violations.iter().map(|v| v.invariant).collect();
    for (i, inv) in e.invariants.iter().enumerate() {
        let shortest = reachable
            .iter()
            .filter(|(s, _)| !holds(&lists, &inv.expr, s, None))
            .map(|(_, d)| *d)
            .min();
        assert_eq!(reported.contains(&i), shortest.is_some(), "{e:?}");
        if let Some(v) = r.violations.iter().find(|v| v.invariant == i) {
            // The path replays: every step is one the action can take.
            let mut state = initials(e, &lists)[v.start].clone();
            for &(k, variant) in &v.path {
                let step = lowered
                    .steps
                    .iter()
                    .find(|s| s.origin == k && s.variant == variant)
                    .expect("path names a step");
                assert!(step.enabled(&state), "path takes enabled steps: {e:?}");
                let next = step.fire(&state);
                let allowed = successors(e, &lists, &state, k).expect("action is enabled");
                assert!(
                    allowed.contains(&next),
                    "step is one the action takes: {e:?}"
                );
                state = next;
            }
            assert!(
                !holds(&lists, &inv.expr, &state, None),
                "path ends in a violation: {e:?}"
            );
            assert_eq!(Some(v.path.len()), shortest, "path is shortest: {e:?}");
        }
    }
    let dead: Vec<usize> = (0..e.actions.len())
        .filter(|k| !e.actions[*k].private && !live.contains(k))
        .collect();
    assert_eq!(r.dead, dead, "dead actions: {e:?}");
    let mut unreachable = Vec::new();
    for (d, dim) in e.dims.iter().enumerate() {
        for s in 0..dim.states.len() {
            if !reachable.keys().any(|state| state[d] == s) {
                unreachable.push((d, s));
            }
        }
    }
    assert_eq!(r.unreachable, unreachable, "unreachable states: {e:?}");
    let mut unreachable_entities = Vec::new();
    for l in 0..e.lists.len() {
        for (d, &size) in lists.sizes[l].iter().enumerate() {
            for s in 0..size {
                let reached = reachable.keys().any(|state| {
                    (0..lists.tags(l))
                        .any(|t| state[lists.base[l] + t] > 0 && lists.states(l, t)[d] == s)
                });
                if !reached {
                    unreachable_entities.push((l, d, s));
                }
            }
        }
    }
    assert_eq!(
        r.unreachable_entities, unreachable_entities,
        "unreachable line states: {e:?}"
    );
    let mut sorted = reported.clone();
    sorted.sort();
    assert_eq!(reported, sorted, "violations in declaration order");
}

/// How often `f` holds for a statement of a body, at any depth.
fn count(body: &[Stmt], f: &dyn Fn(&Stmt) -> bool) -> usize {
    body.iter()
        .map(|s| {
            usize::from(f(s))
                + match s {
                    Stmt::If {
                        then, otherwise, ..
                    } => count(then, f) + count(otherwise, f),
                    Stmt::ForEach { body, .. } => count(body, f),
                    _ => 0,
                }
        })
        .sum()
}

#[test]
fn rust_and_reference_checkers_agree() {
    let mut rng = Rng(0x00C0_FFEE_1234_5678);
    // The front end rejects a `for each` past the class limit (SPEC.md
    // §7.14.10), so those are not checked.
    let aggregates: Vec<AggregateDecl> = (0..1500)
        .map(|n| rng.aggregate(n))
        .filter(|e| each_limits(e).is_empty())
        .collect();
    assert!(aggregates.len() > 1400, "{}", aggregates.len());
    let rust: Vec<AggregateResult> = aggregates.iter().map(check_aggregate).collect();
    for (e, r) in aggregates.iter().zip(&rust) {
        check_properties(e, r);
    }
    // Guard against a vacuous generator.
    let violations: usize = rust.iter().map(|r| r.violations.len()).sum();
    let dead: usize = rust.iter().map(|r| r.dead.len()).sum();
    let unreachable: usize = rust.iter().map(|r| r.unreachable.len()).sum();
    let unreachable_entities: usize = rust.iter().map(|r| r.unreachable_entities.len()).sum();
    let long: usize = rust
        .iter()
        .flat_map(|r| &r.violations)
        .filter(|v| !v.path.is_empty())
        .count();
    let longer: usize = rust
        .iter()
        .flat_map(|r| &r.violations)
        .filter(|v| v.path.len() > 1)
        .count();
    assert!(longer > 3, "{longer}");
    // Lists whose new entities may start in other states than the first,
    // with an `append` to them (SPEC.md §7.1, §7.14.3).
    let other_starts = aggregates
        .iter()
        .filter(|e| {
            e.lists.iter().enumerate().any(|(l, list)| {
                list.starts.iter().any(|s| s != &vec![0])
                    && e.actions
                        .iter()
                        .any(|a| count(&a.body, &|s| matches!(s, Stmt::Append(k) if *k == l)) > 0)
            })
        })
        .count();
    assert!(other_starts > 20, "{other_starts}");
    let all = |f: &dyn Fn(&Stmt) -> bool| -> usize {
        aggregates
            .iter()
            .flat_map(|e| &e.actions)
            .map(|a| count(&a.body, f))
            .sum()
    };
    let seen = [
        violations,
        dead,
        unreachable,
        unreachable_entities,
        long,
        all(&|s| matches!(s, Stmt::Call(_))),
        all(&|s| matches!(s, Stmt::Line { .. })),
        all(&|s| matches!(s, Stmt::Append(_))),
        all(&|s| matches!(s, Stmt::Remove(_))),
        all(&|s| matches!(s, Stmt::ForEach { .. })),
        all(&|s| matches!(s, Stmt::If { .. })),
        // Conditions on the loop entity's own lists (SPEC.md §7.14.10).
        all(&|s| {
            let mut atoms = Vec::new();
            matches!(s, Stmt::ForEach { body, .. } if { subs(body, &mut atoms); !atoms.is_empty() })
        }), // Conditions on the loop entity's data (SPEC.md §7.56).
        all(&|s| {
            let mut atoms = Vec::new();
            matches!(s, Stmt::ForEach { body, .. } if {
                subs(body, &mut atoms);
                atoms.iter().any(|a| matches!(a, TagExpr::Data(..)))
            })
        }),
    ];
    assert!(seen.iter().all(|&n| n > 50), "{seen:?}");
    let Ok(reference) = std::env::var("ENTIA_REF") else {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean reference");
        return;
    };
    let program = Program {
        values: vec![],
        entities: vec![],
        aggregates: aggregates.clone(),
        levels: vec![],
    };
    let mut child = Command::new(&reference)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("runs the reference checker");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(&program).unwrap())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "reference checker failed");
    let lean: Vec<AggregateResult> = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(lean.len(), rust.len());
    for ((e, r), l) in aggregates.iter().zip(&rust).zip(&lean) {
        assert_eq!(r, l, "checkers disagree on {e:?}");
    }
}
