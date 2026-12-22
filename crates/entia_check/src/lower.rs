//! Lowering of an aggregate with owned lines, branches and failures to plain
//! steps over a finite abstract state (SPEC.md §7.14.7, §7.15.4, §11.2).
//!
//! The abstract state gets, per owned list and per line tag, one extra
//! dimension holding a capped count: none, one or many (0, 1, 2). Every
//! public action becomes a list of **steps**: plain actions (moves with
//! source sets, and a guard) over those dimensions, one per way the action
//! can run. A call is pasted in, an `if` splits into its branch paths, a
//! path that reaches `fail` is no step, and each line operation becomes one
//! step per count it can meet. The model checker of §7.6–§7.9 then runs
//! unchanged on the steps.
//!
//! `proofs/Entia/Core/Lines.lean` defines the same lowering; the two are
//! compared by the conformance suite and the differential test, so the
//! order of the steps is part of the definition.

use crate::core::{AggregateDecl, Move, Stmt, TagExpr};

/// The count dimensions of one owned list: one per line tag, starting at
/// `base`. A tag is the tuple of the line's states, numbered with the first
/// line dimension as the most significant digit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListLayout {
    pub base: usize,
    /// The number of states of each line dimension.
    pub sizes: Vec<usize>,
    /// The number of line tags: the product of `sizes`.
    pub tags: usize,
    /// The start tags: the tags whose every state is marked `start`
    /// (SPEC.md §7.1), in increasing order. A new line has one of them.
    pub starts: Vec<usize>,
}

impl ListLayout {
    fn weight(&self, dim: usize) -> usize {
        self.sizes[dim + 1..].iter().product()
    }

    /// The state of line dimension `dim` in `tag`.
    pub fn digit(&self, tag: usize, dim: usize) -> usize {
        match self.sizes.get(dim) {
            Some(&size) if size > 0 => (tag / self.weight(dim)) % size,
            _ => 0,
        }
    }

    /// The tag of a line in `states`, one per line dimension.
    pub fn tag_of(&self, states: &[usize]) -> usize {
        (0..self.sizes.len())
            .map(|d| states.get(d).copied().unwrap_or(0) * self.weight(d))
            .sum()
    }

    /// The count blocks a new aggregate may start this list with: none, one
    /// or many lines in each start tag and none in any other, in the
    /// lexicographic order of `vectors` (SPEC.md §7.14.7).
    pub fn initial_blocks(&self) -> Vec<Vec<usize>> {
        vectors(self.tags)
            .into_iter()
            .filter(|b| (0..self.tags).all(|t| self.starts.contains(&t) || b[t] == 0))
            .collect()
    }

    /// `tag` with line dimension `dim` set to `state`.
    pub fn with_digit(&self, tag: usize, dim: usize, state: usize) -> usize {
        if dim >= self.sizes.len() {
            return tag;
        }
        let weight = self.weight(dim);
        tag - self.digit(tag, dim) * weight + state * weight
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layout {
    /// The number of aggregate dimensions; count dimensions follow them.
    pub dims: usize,
    pub lists: Vec<ListLayout>,
}

impl Layout {
    pub fn of(e: &AggregateDecl) -> Layout {
        let mut base = e.dims.len();
        let lists = e
            .lists
            .iter()
            .map(|l| {
                let sizes: Vec<usize> = l.dims.iter().map(|d| d.states.len()).collect();
                let tags = sizes.iter().product();
                let mut layout = ListLayout {
                    base,
                    sizes,
                    tags,
                    starts: Vec::new(),
                };
                layout.starts = tuples(&l.starts).iter().map(|x| layout.tag_of(x)).collect();
                base += tags;
                layout
            })
            .collect();
        Layout {
            dims: e.dims.len(),
            lists,
        }
    }

    /// The number of dimensions of the lowered aggregate.
    pub fn total(&self) -> usize {
        self.dims + self.lists.iter().map(|l| l.tags).sum::<usize>()
    }
}

/// What a step does, for counterexamples (SPEC.md §7.14.7). `via` holds the
/// private actions that brought the change in, outermost first.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Note {
    /// A move of an aggregate dimension.
    Move {
        dim: usize,
        target: usize,
        via: Vec<usize>,
    },
    /// A move of a line dimension: of the one line a key names (`from` is
    /// its state), or of each line in one of the `from` states.
    Line {
        list: usize,
        dim: usize,
        from: Vec<usize>,
        to: usize,
        each: bool,
        via: Vec<usize>,
    },
    Append {
        list: usize,
        via: Vec<usize>,
    },
    /// The removal of one line with this tag.
    Remove {
        list: usize,
        tag: usize,
        via: Vec<usize>,
    },
}

/// One step of the lowered aggregate: variant `variant` of action `origin`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub origin: usize,
    pub variant: usize,
    pub delete: bool,
    pub moves: Vec<Move>,
    pub guard: TagExpr,
    pub notes: Vec<Note>,
}

impl Step {
    /// SPEC.md §7.12.5 (and §7.12.7 for delete actions).
    pub fn enabled(&self, state: &[usize]) -> bool {
        self.moves.iter().all(|m| m.sources.contains(&state[m.dim])) && self.guard.eval(state)
    }

    /// The successor state of a change step.
    pub fn fire(&self, state: &[usize]) -> Vec<usize> {
        let mut next = state.to_vec();
        for m in &self.moves {
            next[m.dim] = m.target;
        }
        next
    }
}

/// The lowered aggregate (SPEC.md §11.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lowered {
    pub layout: Layout,
    /// The number of states of every dimension, count dimensions included.
    pub sizes: Vec<usize>,
    /// The initial states: per `new` action, one per combination of counts
    /// of the owned lists' start tags (none, one, many; the last list varies
    /// fastest), or the all-zero state without `new` actions.
    pub initials: Vec<Vec<usize>>,
    pub steps: Vec<Step>,
    pub invariants: Vec<TagExpr>,
}

/// Every choice of one element from each list, the first list varying
/// slowest (`tuples` in `proofs/Entia/Core/Lines.lean`).
pub fn tuples(lists: &[Vec<usize>]) -> Vec<Vec<usize>> {
    match lists.split_first() {
        None => vec![Vec::new()],
        Some((first, rest)) => {
            let rest = tuples(rest);
            first
                .iter()
                .flat_map(|&x| {
                    rest.iter().map(move |r| {
                        let mut w = vec![x];
                        w.extend(r);
                        w
                    })
                })
                .collect()
        }
    }
}

/// Every list of `n` capped counts, in lexicographic order.
pub fn vectors(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        out = (0..3)
            .flat_map(|x| {
                out.iter().map(move |v| {
                    let mut w = vec![x];
                    w.extend(v);
                    w
                })
            })
            .collect();
    }
    out
}

fn mv(dim: usize, sources: &[usize], target: usize) -> Move {
    Move {
        dim,
        sources: sources.to_vec(),
        target,
    }
}

/// A tag expression over the lowered dimensions: `all` and `any` become
/// tests of the count dimensions (SPEC.md §7.14.5).
pub fn lower_expr(layout: &Layout, e: &TagExpr) -> TagExpr {
    let go = |e: &TagExpr| Box::new(lower_expr(layout, e));
    let tags = |l: usize, d: usize, states: &[usize], inside: bool| -> Vec<usize> {
        layout.lists.get(l).map_or(Vec::new(), |list| {
            (0..list.tags)
                .filter(|&t| states.contains(&list.digit(t, d)) == inside)
                .map(|t| list.base + t)
                .collect()
        })
    };
    match e {
        TagExpr::Is(d, states) => TagExpr::Is(*d, states.clone()),
        TagExpr::Not(a) => TagExpr::Not(go(a)),
        TagExpr::And(a, b) => TagExpr::And(go(a), go(b)),
        TagExpr::Or(a, b) => TagExpr::Or(go(a), go(b)),
        TagExpr::Lit(b) => TagExpr::Lit(*b),
        // No line outside the states.
        TagExpr::All(l, d, states) => tags(*l, *d, states, false)
            .into_iter()
            .fold(TagExpr::Lit(true), |acc, dim| {
                TagExpr::And(Box::new(acc), Box::new(TagExpr::Is(dim, vec![0])))
            }),
        // Some line in the states.
        TagExpr::Any(l, d, states) => tags(*l, *d, states, true)
            .into_iter()
            .fold(TagExpr::Lit(false), |acc, dim| {
                TagExpr::Or(Box::new(acc), Box::new(TagExpr::Is(dim, vec![1, 2])))
            }),
        // No entity with a tag that breaks the condition.
        TagExpr::Each(l, p) => layout.lists.get(*l).map_or(TagExpr::Lit(true), |list| {
            (0..list.tags)
                .filter(|&t| {
                    let states: Vec<usize> =
                        (0..list.sizes.len()).map(|d| list.digit(t, d)).collect();
                    !p.eval(&states)
                })
                .fold(TagExpr::Lit(true), |acc, t| {
                    TagExpr::And(Box::new(acc), Box::new(TagExpr::Is(list.base + t, vec![0])))
                })
        }),
        TagExpr::Line(..) | TagExpr::Sub(..) | TagExpr::Data(..) | TagExpr::Value(..) => {
            TagExpr::Lit(false)
        }
    }
}

/// A member of a body after calls are pasted in and branches are chosen.
enum Leaf<'a> {
    Require(TagExpr),
    Move(&'a Move, Vec<usize>),
    Line {
        list: usize,
        dim: usize,
        sources: &'a [usize],
        target: usize,
        via: Vec<usize>,
    },
    Touch(usize),
    Append(usize, Vec<usize>),
    Remove(usize, Vec<usize>),
    Each {
        list: usize,
        body: &'a [Stmt],
        via: Vec<usize>,
    },
}

impl Leaf<'_> {
    fn copy(&self) -> Self {
        match self {
            Leaf::Require(g) => Leaf::Require(g.clone()),
            Leaf::Move(m, via) => Leaf::Move(m, via.clone()),
            Leaf::Line {
                list,
                dim,
                sources,
                target,
                via,
            } => Leaf::Line {
                list: *list,
                dim: *dim,
                sources,
                target: *target,
                via: via.clone(),
            },
            Leaf::Touch(l) => Leaf::Touch(*l),
            Leaf::Append(l, via) => Leaf::Append(*l, via.clone()),
            Leaf::Remove(l, via) => Leaf::Remove(*l, via.clone()),
            Leaf::Each { list, body, via } => Leaf::Each {
                list: *list,
                body,
                via: via.clone(),
            },
        }
    }
}

struct Lowering<'a> {
    aggregate: &'a AggregateDecl,
    layout: Layout,
}

impl<'a> Lowering<'a> {
    /// The branch paths of a body (SPEC.md §7.14.6): one list of leaves per
    /// way through its `if`s that does not reach `fail`. Calls at the top
    /// level of a body are pasted in (SPEC.md §7.13.3), `fuel` deep.
    fn paths(&self, body: &'a [Stmt], via: &[usize], fuel: usize, top: bool) -> Vec<Vec<Leaf<'a>>> {
        let mut acc: Vec<Vec<Leaf<'a>>> = vec![Vec::new()];
        for stmt in body {
            let options = self.paths_of(stmt, via, fuel, top);
            acc = acc
                .iter()
                .flat_map(|p| {
                    options
                        .iter()
                        .map(move |q| p.iter().chain(q.iter()).map(Leaf::copy).collect())
                })
                .collect();
        }
        acc
    }

    fn paths_of(
        &self,
        stmt: &'a Stmt,
        via: &[usize],
        fuel: usize,
        top: bool,
    ) -> Vec<Vec<Leaf<'a>>> {
        let one = |leaf: Leaf<'a>| vec![vec![leaf]];
        let prefixed = |guard: TagExpr, paths: Vec<Vec<Leaf<'a>>>| -> Vec<Vec<Leaf<'a>>> {
            paths
                .into_iter()
                .map(|p| {
                    let mut q = vec![Leaf::Require(guard.clone())];
                    q.extend(p);
                    q
                })
                .collect()
        };
        match stmt {
            Stmt::Move(m) => one(Leaf::Move(m, via.to_vec())),
            Stmt::Call(k) => match self.aggregate.actions.get(*k) {
                Some(callee) if top && fuel > 0 => {
                    let mut inner = via.to_vec();
                    inner.push(*k);
                    prefixed(
                        lower_expr(&self.layout, &callee.guard),
                        self.paths(&callee.body, &inner, fuel - 1, true),
                    )
                }
                _ => vec![Vec::new()],
            },
            Stmt::Line {
                list,
                dim,
                sources,
                target,
            } => one(Leaf::Line {
                list: *list,
                dim: *dim,
                sources,
                target: *target,
                via: via.to_vec(),
            }),
            Stmt::Touch(l) => one(Leaf::Touch(*l)),
            Stmt::Append(l) => one(Leaf::Append(*l, via.to_vec())),
            Stmt::Remove(l) => one(Leaf::Remove(*l, via.to_vec())),
            Stmt::ForEach { list, body } => one(Leaf::Each {
                list: *list,
                body,
                via: via.to_vec(),
            }),
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                // `then` where the condition may hold, `else` where it may
                // fail: with parts on data, both may (SPEC.md §7.7.1).
                let mut out = prefixed(
                    lower_expr(&self.layout, &cond.bound(true)),
                    self.paths(then, via, fuel, false),
                );
                out.extend(prefixed(
                    TagExpr::Not(Box::new(lower_expr(&self.layout, &cond.bound(false)))),
                    self.paths(otherwise, via, fuel, false),
                ));
                out
            }
        }
    }

    /// The pieces of one branch path: every combination of one alternative
    /// per leaf, the first leaf varying slowest.
    fn pieces(&self, path: &[Leaf<'a>]) -> Vec<Piece> {
        let mut acc = vec![Piece::default()];
        let mut by_key_done: Vec<usize> = Vec::new();
        for leaf in path {
            let options: Vec<Piece> = match leaf {
                Leaf::Require(g) => vec![Piece {
                    guards: vec![g.clone()],
                    ..Piece::default()
                }],
                Leaf::Move(m, via) => vec![Piece {
                    moves: vec![(*m).clone()],
                    notes: vec![Note::Move {
                        dim: m.dim,
                        target: m.target,
                        via: via.clone(),
                    }],
                    ..Piece::default()
                }],
                Leaf::Append(l, via) => match self.layout.lists.get(*l) {
                    // One more line, in one of the start tags.
                    Some(list) => list
                        .starts
                        .iter()
                        .flat_map(|&s| {
                            let d = list.base + s;
                            [mv(d, &[0], 1), mv(d, &[1, 2], 2)]
                        })
                        .map(|m| Piece {
                            moves: vec![m],
                            notes: vec![Note::Append {
                                list: *l,
                                via: via.clone(),
                            }],
                            ..Piece::default()
                        })
                        .collect(),
                    None => vec![Piece::default()],
                },
                Leaf::Remove(l, via) => match self.layout.lists.get(*l) {
                    // One line of any tag goes away; from many, one or many
                    // are left.
                    Some(list) => (0..list.tags)
                        .flat_map(|t| {
                            let d = list.base + t;
                            [mv(d, &[1], 0), mv(d, &[2], 1), mv(d, &[2], 2)]
                                .into_iter()
                                .map(move |m| (t, m))
                        })
                        .map(|(t, m)| Piece {
                            moves: vec![m],
                            notes: vec![Note::Remove {
                                list: *l,
                                tag: t,
                                via: via.clone(),
                            }],
                            ..Piece::default()
                        })
                        .collect(),
                    None => vec![Piece::default()],
                },
                Leaf::Line { list, .. } | Leaf::Touch(list) => {
                    if by_key_done.contains(list) {
                        continue;
                    }
                    by_key_done.push(*list);
                    self.by_key(*list, path)
                }
                Leaf::Each { list, body, via } => self.each(*list, body, via),
            };
            acc = acc
                .iter()
                .flat_map(|a| options.iter().map(move |b| a.join(b)))
                .collect();
        }
        acc
    }

    /// The line members of one list along a path address one line
    /// (SPEC.md §7.14.3): a line of any tag that every move's sources
    /// allow moves to the tag with the targets set.
    fn by_key(&self, l: usize, path: &[Leaf<'a>]) -> Vec<Piece> {
        let Some(list) = self.layout.lists.get(l) else {
            return vec![Piece::default()];
        };
        let group: Vec<(usize, &[usize], usize, &Vec<usize>)> = path
            .iter()
            .filter_map(|leaf| match leaf {
                Leaf::Line {
                    list,
                    dim,
                    sources,
                    target,
                    via,
                } if *list == l => Some((*dim, *sources, *target, via)),
                _ => None,
            })
            .collect();
        let mut out = Vec::new();
        for s in 0..list.tags {
            if !group
                .iter()
                .all(|(d, sources, _, _)| sources.contains(&list.digit(s, *d)))
            {
                continue;
            }
            let t = group
                .iter()
                .fold(s, |t, (d, _, target, _)| list.with_digit(t, *d, *target));
            let notes: Vec<Note> = group
                .iter()
                .map(|(d, _, target, via)| Note::Line {
                    list: l,
                    dim: *d,
                    from: vec![list.digit(s, *d)],
                    to: *target,
                    each: false,
                    via: (*via).clone(),
                })
                .collect();
            let (from, to) = (list.base + s, list.base + t);
            if t == s {
                out.push(Piece {
                    moves: Vec::new(),
                    guards: vec![TagExpr::Is(from, vec![1, 2])],
                    notes,
                });
                continue;
            }
            for source in [mv(from, &[1], 0), mv(from, &[2], 1), mv(from, &[2], 2)] {
                for target in [mv(to, &[0], 1), mv(to, &[1, 2], 2)] {
                    out.push(Piece {
                        moves: vec![source.clone(), target],
                        guards: Vec::new(),
                        notes: notes.clone(),
                    });
                }
            }
        }
        out
    }

    /// `for each` (SPEC.md §7.14.4): per truth value of the aggregate-level
    /// atoms in its conditions, the outcomes of each line tag: the tag it
    /// ends in, or `None` for `fail`. A tag has one outcome unless the body
    /// reads the loop entity's own lists (`Sub`, SPEC.md §7.14.10) or its
    /// data (`Data`, §7.56): those
    /// may hold for some entities of a tag and not for others, so the tag
    /// gets one outcome per way they can go. Per variant, one piece for
    /// every capped count of the entities of each touched tag with each of
    /// its outcomes (a **class**), the first class varying slowest.
    fn each(&self, l: usize, body: &[Stmt], via: &[usize]) -> Vec<Piece> {
        let Some(list) = self.layout.lists.get(l) else {
            return vec![Piece::default()];
        };
        let mut notes = Vec::new();
        each_notes(l, body, via, &mut notes);
        let mut out = Vec::new();
        for (atoms, pure) in body_variants(body) {
            let classes = each_classes(list, &pure);
            let mut guards: Vec<TagExpr> =
                atoms.iter().map(|a| lower_expr(&self.layout, a)).collect();
            // A tag whose every way reaches `fail` fails the action: none
            // may be there.
            guards.extend(
                (0..list.tags)
                    .filter(|&t| classes.outcomes[t].iter().all(Option::is_none))
                    .map(|t| TagExpr::Is(list.base + t, vec![0])),
            );
            let counted = classes.counted();
            for counts in vectors(counted.len()) {
                // Entities of a tag that may also go another way are not on
                // a way that fails: the action would fail.
                if counted
                    .iter()
                    .zip(&counts)
                    .any(|(&(t, o), &k)| o.is_none() && k > 0 && classes.can_succeed(t))
                {
                    continue;
                }
                let moves = classes
                    .touched
                    .iter()
                    .map(|&t| {
                        let before: usize = counted
                            .iter()
                            .zip(&counts)
                            .filter(|((u, _), _)| *u == t)
                            .map(|(_, &k)| k)
                            .sum();
                        let after: usize = counted
                            .iter()
                            .zip(&counts)
                            .filter(|((u, o), _)| o.unwrap_or(*u) == t)
                            .map(|(_, &k)| k)
                            .sum();
                        mv(list.base + t, &[before.min(2)], after.min(2))
                    })
                    .collect();
                out.push(Piece {
                    moves,
                    guards: guards.clone(),
                    notes: notes.clone(),
                });
            }
        }
        out
    }
}

/// The outcomes of a `for each` body per line tag (`Lines.lean`,
/// `eachClasses`).
struct Classes {
    /// Per tag, its outcomes: the tag a line ends in, or `None` for `fail`,
    /// without repeats, in the order of the first assignment of the `Sub`
    /// atoms that gives each (assignments in increasing order of their
    /// bits, the first atom the lowest bit).
    outcomes: Vec<Vec<Option<usize>>>,
    /// The tags that may gain or lose lines, in increasing order.
    touched: Vec<usize>,
}

impl Classes {
    /// The classes that get a count: every outcome of every touched tag.
    fn counted(&self) -> Vec<(usize, Option<usize>)> {
        self.touched
            .iter()
            .flat_map(|&t| self.outcomes[t].iter().map(move |&o| (t, o)))
            .collect()
    }

    fn can_succeed(&self, tag: usize) -> bool {
        self.outcomes[tag].iter().any(Option::is_some)
    }
}

fn each_classes(list: &ListLayout, pure: &[Stmt]) -> Classes {
    let mut subs = Vec::new();
    body_subs(pure, &mut subs);
    let outcomes: Vec<Vec<Option<usize>>> = (0..list.tags)
        .map(|t| {
            let mut ways: Vec<Option<usize>> = Vec::new();
            for mask in 0..1usize << subs.len() {
                let oracle = |x: &TagExpr| {
                    subs.iter()
                        .position(|s| s == x)
                        .is_some_and(|k| mask >> k & 1 == 1)
                };
                let way = run(list, pure, t, t, &oracle);
                if !ways.contains(&way) {
                    ways.push(way);
                }
            }
            ways
        })
        .collect();
    let moving = |t: usize| outcomes[t].iter().any(|o| o.is_some_and(|u| u != t));
    let touched = (0..list.tags)
        .filter(|&t| {
            moving(t)
                || (0..list.tags)
                    .any(|u| moving(u) && outcomes[u].iter().any(|o| *o == Some(t) && u != t))
        })
        .collect();
    Classes { outcomes, touched }
}

/// The `Sub` and `Data` atoms of the conditions of a `for each` body, in order,
/// without repeats.
fn body_subs(body: &[Stmt], out: &mut Vec<TagExpr>) {
    for stmt in body {
        if let Stmt::If {
            cond,
            then,
            otherwise,
        } = stmt
        {
            cond.subs(out);
            body_subs(then, out);
            body_subs(otherwise, out);
        }
    }
}

/// The most classes (SPEC.md §11.2) one `for each` may count, and the most
/// distinct conditions on the loop entity's own lists or data (`Sub` and
/// `Data` atoms) it may
/// read: a `for each` has one piece per capped count of each class, so 8
/// keeps it within what 8 entity tags give without such conditions
/// (SPEC.md §7.14.10).
pub const MAX_EACH_CLASSES: usize = 8;

/// The `for each` bodies of an aggregate's actions that go past
/// [`MAX_EACH_CLASSES`], each as its action's index and the number of
/// classes in its largest variant; `None` when it reads more distinct
/// conditions on the loop entity's lists or data than that, which
/// alone would be too many to try.
pub fn each_limits(e: &AggregateDecl) -> Vec<(usize, Option<usize>)> {
    fn walk(layout: &Layout, body: &[Stmt], worst: &mut Option<usize>) {
        for stmt in body {
            match stmt {
                Stmt::ForEach { list, body } => {
                    let mut subs = Vec::new();
                    body_subs(body, &mut subs);
                    if subs.len() > MAX_EACH_CLASSES {
                        *worst = None;
                        return;
                    }
                    if let Some(list) = layout.lists.get(*list) {
                        for (_, pure) in body_variants(body) {
                            let n = each_classes(list, &pure).counted().len();
                            *worst = worst.map(|w| w.max(n));
                        }
                    }
                    walk(layout, body, worst);
                }
                Stmt::If {
                    then, otherwise, ..
                } => {
                    walk(layout, then, worst);
                    walk(layout, otherwise, worst);
                }
                _ => {}
            }
        }
    }
    let layout = Layout::of(e);
    e.actions
        .iter()
        .enumerate()
        .filter_map(|(k, a)| {
            let mut worst = Some(0);
            walk(&layout, &a.body, &mut worst);
            (worst.is_none_or(|w| w > MAX_EACH_CLASSES)).then_some((k, worst))
        })
        .collect()
}

/// One alternative of a leaf, or of a path so far.
#[derive(Debug, Clone, Default)]
struct Piece {
    moves: Vec<Move>,
    guards: Vec<TagExpr>,
    notes: Vec<Note>,
}

impl Piece {
    fn join(&self, other: &Piece) -> Piece {
        let mut out = self.clone();
        out.moves.extend(other.moves.iter().cloned());
        out.guards.extend(other.guards.iter().cloned());
        out.notes.extend(other.notes.iter().cloned());
        out
    }
}

/// The moves a `for each` writes, in body order.
fn each_notes(l: usize, body: &[Stmt], via: &[usize], out: &mut Vec<Note>) {
    for stmt in body {
        match stmt {
            Stmt::Move(m) => out.push(Note::Line {
                list: l,
                dim: m.dim,
                from: m.sources.clone(),
                to: m.target,
                each: true,
                via: via.to_vec(),
            }),
            Stmt::If {
                then, otherwise, ..
            } => {
                each_notes(l, then, via, out);
                each_notes(l, otherwise, via, out);
            }
            _ => {}
        }
    }
}

/// A condition inside `for each`, once per truth value of its aggregate-level
/// atoms (`is`, `all`, `any`; the first atom varies slowest, true first):
/// the atoms as assumed, and the condition with them replaced by literals,
/// which then reads only the loop's line.
fn cond_variants(cond: &TagExpr) -> Vec<(Vec<TagExpr>, TagExpr)> {
    let both = |a: &TagExpr, b: &TagExpr, make: fn(Box<TagExpr>, Box<TagExpr>) -> TagExpr| {
        let right = cond_variants(b);
        cond_variants(a)
            .into_iter()
            .flat_map(|(ga, ca)| {
                right.iter().map(move |(gb, cb)| {
                    let mut g = ga.clone();
                    g.extend(gb.iter().cloned());
                    (g, make(Box::new(ca.clone()), Box::new(cb.clone())))
                })
            })
            .collect()
    };
    match cond {
        TagExpr::Is(..) | TagExpr::All(..) | TagExpr::Any(..) | TagExpr::Each(..) => vec![
            (vec![cond.clone()], TagExpr::Lit(true)),
            (
                vec![TagExpr::Not(Box::new(cond.clone()))],
                TagExpr::Lit(false),
            ),
        ],
        TagExpr::Line(..)
        | TagExpr::Sub(..)
        | TagExpr::Data(..)
        | TagExpr::Value(..)
        | TagExpr::Lit(_) => {
            vec![(Vec::new(), cond.clone())]
        }
        TagExpr::Not(e) => cond_variants(e)
            .into_iter()
            .map(|(g, c)| (g, TagExpr::Not(Box::new(c))))
            .collect(),
        TagExpr::And(a, b) => both(a, b, TagExpr::And),
        TagExpr::Or(a, b) => both(a, b, TagExpr::Or),
    }
}

/// The body of a `for each`, once per truth value of the aggregate-level atoms
/// of its conditions (condition, then branch, else branch, in that order).
fn body_variants(body: &[Stmt]) -> Vec<(Vec<TagExpr>, Vec<Stmt>)> {
    let mut acc: Vec<(Vec<TagExpr>, Vec<Stmt>)> = vec![(Vec::new(), Vec::new())];
    for stmt in body {
        let options: Vec<(Vec<TagExpr>, Stmt)> = match stmt {
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let thens = body_variants(then);
                let elses = body_variants(otherwise);
                let mut out = Vec::new();
                for (gc, c) in cond_variants(cond) {
                    for (ga, a) in &thens {
                        for (gb, b) in &elses {
                            let mut g = gc.clone();
                            g.extend(ga.iter().cloned());
                            g.extend(gb.iter().cloned());
                            out.push((
                                g,
                                Stmt::If {
                                    cond: c.clone(),
                                    then: a.clone(),
                                    otherwise: b.clone(),
                                },
                            ));
                        }
                    }
                }
                out
            }
            other => vec![(Vec::new(), other.clone())],
        };
        acc = acc
            .iter()
            .flat_map(|(g, stmts)| {
                options.iter().map(move |(h, stmt)| {
                    let mut g = g.clone();
                    g.extend(h.iter().cloned());
                    let mut stmts = stmts.clone();
                    stmts.push(stmt.clone());
                    (g, stmts)
                })
            })
            .collect();
    }
    acc
}

/// A condition that reads only the loop's line, on a line with tag `tag`;
/// `oracle` gives the `Sub` and `Data` atoms, which the tag does not decide.
fn eval_line(
    list: &ListLayout,
    cond: &TagExpr,
    tag: usize,
    oracle: &dyn Fn(&TagExpr) -> bool,
) -> bool {
    match cond {
        TagExpr::Line(d, states) => states.contains(&list.digit(tag, *d)),
        TagExpr::Sub(..) | TagExpr::Data(..) | TagExpr::Value(..) => oracle(cond),
        TagExpr::Lit(b) => *b,
        TagExpr::Not(e) => !eval_line(list, e, tag, oracle),
        TagExpr::And(a, b) => eval_line(list, a, tag, oracle) && eval_line(list, b, tag, oracle),
        TagExpr::Or(a, b) => eval_line(list, a, tag, oracle) || eval_line(list, b, tag, oracle),
        TagExpr::Is(..) | TagExpr::All(..) | TagExpr::Any(..) | TagExpr::Each(..) => false,
    }
}

/// What a `for each` body does to a line with tag `tag`: its new tag
/// (`current` so far), or `None` when it reaches `fail`. Every move and
/// condition reads the tag before the step (SPEC.md §7.14.4).
fn run(
    list: &ListLayout,
    body: &[Stmt],
    tag: usize,
    mut current: usize,
    oracle: &dyn Fn(&TagExpr) -> bool,
) -> Option<usize> {
    for stmt in body {
        match stmt {
            Stmt::Move(m) => {
                if m.sources.contains(&list.digit(tag, m.dim)) {
                    current = list.with_digit(current, m.dim, m.target);
                }
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let branch = if eval_line(list, cond, tag, oracle) {
                    then
                } else {
                    otherwise
                };
                current = run(list, branch, tag, current, oracle)?;
            }
            _ => {}
        }
    }
    Some(current)
}

/// Lowers an aggregate (SPEC.md §11.2).
pub fn lower(e: &AggregateDecl) -> Lowered {
    let layout = Layout::of(e);
    let total = layout.total();
    let mut sizes: Vec<usize> = e.dims.iter().map(|d| d.states.len()).collect();
    sizes.resize(total, 3);
    let initials = if e.creates.is_empty() {
        vec![vec![0; total]]
    } else {
        // Per list, its initial blocks; the first list varies slowest.
        let mut counts: Vec<Vec<usize>> = vec![Vec::new()];
        for list in layout.lists.iter().rev() {
            let blocks = list.initial_blocks();
            counts = blocks
                .iter()
                .flat_map(|b| {
                    counts.iter().map(move |rest| {
                        let mut w = b.clone();
                        w.extend(rest);
                        w
                    })
                })
                .collect();
        }
        e.creates
            .iter()
            .flat_map(|c| {
                counts.iter().map(move |counts| {
                    let mut start = c.start.clone();
                    start.extend(counts);
                    start
                })
            })
            .collect()
    };
    let lowering = Lowering {
        aggregate: e,
        layout: layout.clone(),
    };
    let mut steps = Vec::new();
    for (k, a) in e.actions.iter().enumerate() {
        if a.private {
            continue;
        }
        let guard = lower_expr(&layout, &a.guard);
        if a.delete {
            steps.push(Step {
                origin: k,
                variant: 0,
                delete: true,
                moves: Vec::new(),
                guard,
                notes: Vec::new(),
            });
            continue;
        }
        let mut variant = 0;
        for path in lowering.paths(&a.body, &[], e.actions.len(), true) {
            let mut leaves = vec![Leaf::Require(guard.clone())];
            leaves.extend(path);
            for piece in lowering.pieces(&leaves) {
                steps.push(Step {
                    origin: k,
                    variant,
                    delete: false,
                    moves: piece.moves,
                    guard: piece.guards.into_iter().fold(TagExpr::Lit(true), |acc, g| {
                        TagExpr::And(Box::new(acc), Box::new(g))
                    }),
                    notes: piece.notes,
                });
                variant += 1;
            }
        }
    }
    let invariants = e
        .invariants
        .iter()
        .map(|i| lower_expr(&layout, &i.expr))
        .collect();
    Lowered {
        layout,
        sizes,
        initials,
        steps,
        invariants,
    }
}
