//! What the state checker ([`crate::states`]) says of a program (SPEC.md
//! §7.8, §7.9): the states and actions no run gets to, and for an invariant
//! over states that a run breaks, that run, for the proofs to try.

use crate::asked::{self, Part, Parts, Uses};
use crate::belongs::each;
use crate::core::{Dimension, EntityDecl, Ty};
use crate::run::{Avoid, Bodies, Broken, Expr, Function, OwnRule, Program};
use crate::states::{
    Act, By, Checker, Found, Guide, HIDDEN, Known, Lost, Making, Node, Seen, State, Tags, Wanted,
    choices,
};
use crate::track::{self, Down, Track};
use entia_diagnostics::{Code, Diagnostic, Span};
use std::collections::BTreeSet;

/// How many lines the checker runs for the warnings of one aggregate before it
/// gives up, after about ten seconds: then the program is refused.
const FUEL: usize = 10_000_000;
/// The same for the runs that break a rule, which are only to show.
const RUN_FUEL: usize = 1_000_000;

/// What the state checker found.
pub struct Checked {
    /// The warnings, and an error for what is too much to follow.
    pub diagnostics: Vec<Diagnostic>,
    /// Per rule and per constructor or action that breaks it, a run that
    /// does.
    pub broken: Vec<Broken>,
}

/// An aggregate or an entity, as the reports need it.
struct Decl<'p> {
    name: &'p str,
    dims: &'p [Dimension],
    bodies: &'p Bodies,
    /// Per owned list its field and its entity.
    lists: Vec<(&'p str, usize, &'p EntityDecl)>,
}

fn decl<'p>(program: &'p Program, name: &str) -> Decl<'p> {
    let bodies = (program.bodies.iter().find(|b| b.owner == name)).expect("it has bodies");
    let of_entity = (program.entities.iter())
        .find(|e| e.name == name)
        .map(|e| (&e.name, &e.dims, &e.fields));
    let of_aggregate = (program.aggregates.iter())
        .find(|a| a.name == name)
        .map(|a| (&a.name, &a.dims, &a.fields));
    let (name, dims, fields) = of_entity.or(of_aggregate).expect("a declaration");
    let entity = |ty: &Ty| match ty {
        Ty::List(of) => match &**of {
            Ty::EntityRef(name) => program.entities.iter().find(|e| e.name == *name),
            _ => None,
        },
        _ => None,
    };
    Decl {
        name,
        dims,
        lists: (bodies.lists.iter())
            .map(|f| {
                let owned = entity(&fields[*f].ty).expect("an owned list");
                (fields[*f].name.as_str(), *f, owned)
            })
            .collect(),
        bodies,
    }
}

/// States of the dimensions of one declaration: each dimension with a state
/// of it, by their places.
type States = BTreeSet<(usize, usize)>;

/// The states in `all`, each with its dimension; of a dimension that is not
/// followed every one.
fn each_state(dims: &[Dimension], all: impl IntoIterator<Item = (usize, usize)>) -> States {
    let mut out = States::new();
    for (dim, state) in all {
        match state {
            HIDDEN => out.extend((0..dims[dim].states.len()).map(|s| (dim, s))),
            state => _ = out.insert((dim, state)),
        }
    }
    out
}

/// Each state of these, with its dimension.
fn placed<'t>(all: impl IntoIterator<Item = &'t Tags>) -> impl Iterator<Item = (usize, usize)> {
    all.into_iter()
        .flat_map(|tags| tags.iter().copied().enumerate())
}

/// The states that a new `name` may start in.
fn each_start(making: &Making<'_>, name: &str) -> States {
    let ways = making.ways(name);
    let states = (ways.iter())
        .flat_map(|way| way.iter().enumerate())
        .flat_map(|(dim, states)| states.iter().map(move |s| (dim, *s)));
    each_state(making.dims(name), states)
}

/// What the runs of one aggregate get to.
struct Reached<'p> {
    aggregate: &'p str,
    states: States,
    /// Per declaration and owned list of it, the states of the entities
    /// there, wherever the aggregate has them.
    lists: Vec<(&'p str, Vec<States>)>,
    /// The actions and deletions that never succeed.
    dead: Vec<(&'p str, &'p Function)>,
    /// Why there may be more, where the search gave up.
    lost: Option<Lost>,
    /// The declarations that were not followed to the end, as it gave up or had
    /// all that was wanted: of the lists of those there may be more, and of
    /// everything when the aggregate is one.
    partly: Vec<&'p str>,
    /// The declarations whose lists are not followed but only [`written`].
    guessed: Vec<&'p str>,
}

impl<'p> Reached<'p> {
    fn list(&mut self, of: &'p str, list: usize, states: States) {
        let at = self.lists.iter().position(|(name, _)| *name == of);
        let at = at.unwrap_or_else(|| {
            self.lists.push((of, Vec::new()));
            self.lists.len() - 1
        });
        let lists = &mut self.lists[at].1;
        if lists.len() <= list {
            lists.resize(list + 1, States::new());
        }
        lists[list].extend(states);
    }

    /// Adds what `now` found of what a question is about.
    fn find(&mut self, program: &'p Program, now: &Reached<'p>, about: About<'p>) {
        let (of, dim) = match about {
            About::State(of, dim) => (of, dim),
            About::Success(f) if now.dead.iter().any(|(_, d)| d.name == f.name) => return,
            About::Success(f) => return self.dead.retain(|(_, d)| d.name != f.name),
            About::Rule => return,
        };
        let of_dim = |states: &States| -> States {
            (states.iter().filter(|(d, _)| *d == dim).copied()).collect()
        };
        if of == self.aggregate {
            self.states.extend(of_dim(&now.states));
        }
        for (name, lists) in &now.lists {
            if now.guessed.contains(name) {
                continue;
            }
            let owned = decl(program, name).lists;
            for (l, states) in lists.iter().enumerate() {
                if owned[l].2.name == of {
                    self.list(name, l, of_dim(states));
                }
            }
        }
    }

    /// What `other`, found of the same aggregate, says too.
    fn narrow(&mut self, other: Reached<'p>) {
        if other.partly.contains(&self.aggregate) {
            return;
        }
        self.states.retain(|s| other.states.contains(s));
        for (name, lists) in &mut self.lists {
            let same = other.lists.iter().find(|(of, _)| of == name);
            let Some((_, others)) = same.filter(|_| !other.partly.contains(name)) else {
                continue;
            };
            for (mine, other) in lists.iter_mut().zip(others) {
                mine.retain(|s| other.contains(s));
            }
        }
        self.guessed = Vec::new();
        let new = |(_, f): &(&str, &Function)| !self.dead.iter().any(|(_, d)| d.name == f.name);
        let dead: Vec<_> = other.dead.into_iter().filter(new).collect();
        self.dead.extend(dead);
    }
}

/// The states a constructor of `name` sets and those an action of the
/// aggregate `of` moves it to: no other is ever reached (SPEC.md §7.9),
/// however little is known of the runs.
fn written(making: &Making<'_>, of: &Bodies, name: &str) -> States {
    fn moves(name: &str, e: &Expr, out: &mut States) {
        if let Expr::EntityMove {
            entity,
            dim,
            target,
            ..
        } = e
            && entity == name
        {
            out.insert((*dim, *target));
        }
        (e.children().into_iter()).for_each(|e| moves(name, e, out));
    }
    let mut out = each_start(making, name);
    for action in &of.actions {
        each(&action.body, &mut |s| {
            (s.exprs().into_iter()).for_each(|e| moves(name, e, &mut out));
        });
    }
    out
}

/// The states of the entities in every owned list of `of`, a part of the
/// aggregate `aggregate`, by what is [`written`].
fn lists_written<'p>(
    making: &Making<'p>,
    aggregate: &Bodies,
    of: &Decl<'p>,
    out: &mut Reached<'p>,
) {
    for (l, (_, _, entity)) in of.lists.iter().enumerate() {
        out.list(of.name, l, written(making, aggregate, &entity.name));
        let below = decl(making.program, &entity.name);
        lists_written(making, aggregate, &below, out);
    }
}

/// What was found of an aggregate or an entity, with its checker.
struct Explored<'m, 'p> {
    decl: Decl<'p>,
    checker: Checker<'m, 'p>,
    found: Found,
}

impl Explored<'_, '_> {
    /// The states of the entities in owned list `list`.
    fn list(&self, list: usize) -> States {
        let nodes = self.found.nodes.iter();
        let all = nodes.fold(BTreeSet::new(), |mut all, node| {
            all.extend(node.state.present(list).into_iter().map(|(tags, _)| tags));
            all
        });
        each_state(&self.decl.lists[list].2.dims, placed(&all))
    }
}

/// The place of an action or deletion of an aggregate, for a report.
fn place<'p>(bodies: &'p Bodies, function: &'p Function) -> (&'p str, Span) {
    (&function.path, bodies.place(&function.name))
}

/// The entities of the lists of one aggregate.
struct Below<'m, 'p> {
    program: &'p Program,
    making: &'m Making<'p>,
    aggregate: &'p Bodies,
    /// The states the aggregate starts in, and those it can be in.
    starts: Vec<Tags>,
    all: Vec<Tags>,
    /// What each of the actions of the aggregate asks and changes.
    pass: &'m Pass<'m>,
}

impl<'m, 'p> Below<'m, 'p> {
    /// What the entities along the owned lists `way` can be, by following
    /// one of them. `None` when an action does with them what cannot be
    /// followed.
    fn follow(
        &self,
        entity: &'p str,
        way: &[(Down, Ty)],
        (out, fuel): (&Reached<'p>, &mut usize),
    ) -> Option<Explored<'m, 'p>> {
        let path: Vec<Down> = way.iter().map(|(d, _)| d.clone()).collect();
        let mut acts = Vec::new();
        for (function, uses) in self.aggregate.actions.iter().zip(self.pass.uses) {
            let mut act = act(self.making, function, self.pass.idle(uses));
            act.body = Track::new(&path, act.params.len()).block(&act.body)?;
            act.slots = track::slot_types(Ty::EntityRef(entity.to_string()), &act.slots);
            act.params.extend(way.iter().map(|(_, key)| key.clone()));
            for given in &mut act.givens {
                given.resize(act.params.len() - 1, Known::Made);
            }
            acts.push(act);
        }
        let decl = decl(self.program, entity);
        // It may be in another list too, where some of it was found.
        let wanted = self.pass.wanted_of(entity).map(|wanted| {
            let known = |(list, dim, state): &Seen| {
                let lists = out.lists.iter().find(|(name, _)| *name == entity);
                let states = lists.and_then(|(_, lists)| lists.get((*list)?));
                states.is_some_and(|states| states.contains(&(*dim, *state)))
            };
            let mut left = wanted.clone();
            left.seen.retain(|seen| !known(seen));
            left
        });
        let mut checker = Checker::new(self.making, entity, true, *fuel, self.pass.few);
        let stop = |checker: &Checker<'_, '_>, state: &State| {
            self.pass.few.is_some() && broken_now(checker, &rules(self.program, &decl), state)
        };
        let guide = Guide {
            stop: &stop,
            refuse: &|nodes, by| {
                (self.pass).refuses(self.making, self.aggregate, entity, nodes, by)
            },
            wanted: wanted.as_ref(),
        };
        let found = checker.follow(&acts, &self.starts, &self.all, &guide);
        *fuel = checker.fuel;
        Some(Explored {
            decl,
            checker,
            found,
        })
    }

    /// The states of the entities in every owned list of `of`, along `way`,
    /// and in the lists of those. `explored` is what was found of `of`. The
    /// runs that break their rules go to `broken`.
    fn lists(
        &self,
        of: &Decl<'p>,
        explored: &Explored<'_, 'p>,
        way: &mut Vec<(Down, Ty)>,
        out: &mut Reached<'p>,
        (broken, fuel): (&mut Vec<Broken>, &mut usize),
    ) {
        for (l, (_, field, entity)) in of.lists.iter().enumerate() {
            out.list(of.name, l, explored.list(l));
            let below = decl(self.program, &entity.name);
            if below.lists.is_empty() {
                continue;
            }
            let down = Down {
                field: *field,
                entity: entity.name.clone(),
                key: entity.key,
            };
            way.push((down, entity.fields[entity.key].ty.clone()));
            let followed = self.follow(&entity.name, way, (out, fuel));
            match followed {
                Some(followed) => {
                    breaks(self.program, self.making, self.aggregate, &followed, broken);
                    out.lost = out.lost.or(followed.found.lost);
                    out.partly.extend(followed.found.partly(below.name));
                    self.lists(&below, &followed, way, out, (broken, fuel));
                }
                None => {
                    lists_written(self.making, self.aggregate, &below, out);
                    out.guessed.push(below.name);
                    owned_below(self.program, &below, &mut out.guessed);
                }
            }
            way.pop();
        }
    }
}

/// The body of an action, with every choice of the states the entities it
/// is given may be in.
fn act(making: &Making<'_>, function: &Function, idle: bool) -> Act {
    let params: Vec<Ty> = function.params.iter().map(|p| p.ty.clone()).collect();
    let given: Vec<Vec<Known>> = (params.iter().skip(1))
        .map(|ty| match ty {
            Ty::EntityRef(name) => making.starts(name).into_iter().map(Known::Born).collect(),
            _ => vec![Known::Made],
        })
        .collect();
    Act {
        body: function.body.clone(),
        params,
        slots: function.let_types.clone(),
        givens: choices(&given),
        idle,
    }
}

/// The constructor (where it is known, and one is declared) and the actions
/// of the aggregate `of` that lead, by `by` after one of `nodes`, to a state
/// of `root`: the aggregate, or an entity of it.
fn run_to(making: &Making<'_>, of: &Bodies, root: &str, nodes: &[Node], by: By) -> Vec<String> {
    let mut run = Vec::new();
    let mut from = Some(by);
    while let Some(by) = from {
        let named = |step: &str| format!("{}.{step}", of.owner);
        from = match by {
            By::Create(create) => {
                let made = named(making.constructor(root, create));
                if root == of.owner && of.places.iter().any(|(name, _)| *name == made) {
                    run.push(made);
                }
                None
            }
            By::Action(action, before) => {
                run.push(named(&of.actions[action].name));
                before.map(|at| nodes[at].by)
            }
        };
    }
    run.reverse();
    run
}

/// A rule over states of what is followed (`list` is `None`), or of the
/// entities in an owned list of it.
struct Rule<'p> {
    of: &'p str,
    list: Option<usize>,
    rule: &'p OwnRule,
}

impl Rule<'_> {
    /// Whether it is broken in some of `state`, and whether in all of it.
    fn broken(&self, checker: &Checker<'_, '_>, state: &State) -> (bool, bool) {
        match self.list {
            None => checker.broken(state, &self.rule.expr),
            Some(list) => checker.broken_in(state, list, &self.rule.expr),
        }
    }
}

fn rules<'p>(program: &'p Program, of: &Decl<'p>) -> Vec<Rule<'p>> {
    let named = |name: &'p str, list: Option<usize>, bodies: &'p Bodies| {
        let over = bodies.invariants.iter().filter(|rule| !rule.data);
        over.map(move |rule| Rule {
            of: name,
            list,
            rule,
        })
    };
    let below = of.lists.iter().enumerate().flat_map(|(l, (_, _, entity))| {
        named(&entity.name, Some(l), decl(program, &entity.name).bodies)
    });
    named(of.name, None, of.bodies).chain(below).collect()
}

/// Whether two runs break the same rule with the same last step.
fn same_break(a: &Broken, b: &Broken) -> bool {
    (&a.of, &a.rule, a.run.last()) == (&b.of, &b.rule, b.run.last())
}

/// Adds those of `more` that break something none of `all` does.
fn merge(all: &mut Vec<Broken>, more: Vec<Broken>) {
    for one in more {
        if !all.iter().any(|b| same_break(b, &one)) {
            all.push(one);
        }
    }
}

/// Whether a rule is broken in all of `state`.
fn broken_now(checker: &Checker<'_, '_>, rules: &[Rule<'_>], state: &State) -> bool {
    rules.iter().any(|rule| rule.broken(checker, state).1)
}

/// The runs of `aggregate` that break a rule over states of what was
/// followed, or of an entity in one of its lists: per rule and last step the
/// first, of which no step before the last breaks one.
fn breaks(
    program: &Program,
    making: &Making<'_>,
    aggregate: &Bodies,
    of: &Explored<'_, '_>,
    out: &mut Vec<Broken>,
) {
    let known = out.len();
    let nodes = &of.found.nodes;
    let rules = rules(program, &of.decl);
    // Whether every run through a node has broken a rule by then.
    let mut spent: Vec<bool> = Vec::new();
    for node in nodes {
        let before = match node.by {
            By::Action(_, Some(before)) => spent[before],
            _ => false,
        };
        let mut sure = before;
        for one in &rules {
            let (some, all) = one.broken(&of.checker, &node.state);
            sure |= all;
            if !some || before {
                continue;
            }
            let run = run_to(making, aggregate, of.decl.name, nodes, node.by);
            let found = Broken {
                of: one.of.to_string(),
                rule: one.rule.name.clone(),
                run,
            };
            if !out[known..].iter().any(|b| same_break(b, &found)) {
                out.push(found);
            }
        }
        spent.push(sure);
    }
}

/// One time through the runs of an aggregate.
struct Pass<'u> {
    /// What each action of it asks and changes.
    uses: &'u [Uses],
    /// What is followed.
    asked: Parts,
    /// As in [`Checker::new`].
    few: Option<usize>,
    avoid: Avoid,
    /// What it is for, where it may end when that is found: per declaration.
    wanted: Vec<(String, Wanted)>,
}

impl Pass<'_> {
    fn wanted_of(&self, name: &str) -> Option<&Wanted> {
        let mut all = self.wanted.iter().filter(|_| self.few.is_none());
        all.find(|(of, _)| of == name).map(|(_, wanted)| wanted)
    }

    /// Whether what gives a state of `root`, after `nodes`, is what no run
    /// can do.
    fn refuses(
        &self,
        making: &Making<'_>,
        of: &Bodies,
        root: &str,
        nodes: &[Node],
        by: By,
    ) -> bool {
        let Avoid { runs, steps } = &self.avoid;
        if runs.is_empty() {
            return false;
        }
        if let By::Action(action, _) = by {
            let name = &of.actions[action].name;
            let is = |step: &String| step.rsplit('.').next() == Some(name);
            if steps.iter().any(is) {
                return true;
            }
            if !runs.iter().any(|run| run.last().is_some_and(is)) {
                return false;
            }
        }
        runs.contains(&run_to(making, of, root, nodes, by))
    }

    fn idle(&self, uses: &Uses) -> bool {
        uses.writes.is_disjoint(&self.asked)
    }

    /// The runs `broken`, each shorter where one with few entities breaks the
    /// same: one entity in a list is tried first, then two. Without any, as
    /// where there was too much to follow, those with few entities.
    fn shorter(
        &mut self,
        making: &Making<'_>,
        aggregate: &str,
        fuel: &mut usize,
        broken: Vec<Broken>,
    ) -> Vec<Broken> {
        let mut found: Vec<Broken> = Vec::new();
        for few in 1..=2 {
            let short = |b: &Broken| found.iter().any(|f| same_break(f, b));
            if few > 1 && !broken.is_empty() && broken.iter().all(short) {
                break;
            }
            self.few = Some(few);
            merge(&mut found, self.run(making, aggregate, fuel).1);
        }
        merge(&mut found, broken);
        found
    }

    /// What the runs of `aggregate` get to and break, as far as what is
    /// followed tells. It takes at most half of `fuel`.
    fn run<'p>(
        &self,
        making: &Making<'p>,
        aggregate: &str,
        fuel: &mut usize,
    ) -> (Reached<'p>, Vec<Broken>) {
        // Each of the others leaves half for those after it.
        let mut own = match self.few {
            None => *fuel / 2,
            Some(_) => *fuel,
        };
        *fuel -= own;
        let found = self.run_with(making, aggregate, &mut own);
        *fuel += own;
        found
    }

    fn run_with<'p>(
        &self,
        making: &Making<'p>,
        aggregate: &str,
        fuel: &mut usize,
    ) -> (Reached<'p>, Vec<Broken>) {
        let program = making.program;
        let making = &making.asking(&self.asked);
        let own = decl(program, aggregate);
        let bodies = own.bodies;
        let acts: Vec<Act> = (bodies.actions.iter().zip(self.uses))
            .map(|(f, uses)| act(making, f, self.idle(uses)))
            .collect();
        let ends = match self.few {
            None => &bodies.deletions[..],
            Some(_) => &[],
        };
        let ends: Vec<Act> = ends.iter().map(|f| act(making, f, true)).collect();
        let mut checker = Checker::new(making, own.name, false, *fuel, self.few);
        let stop = |checker: &Checker<'_, '_>, state: &State| {
            self.few.is_some() && broken_now(checker, &rules(program, &own), state)
        };
        let guide = Guide {
            stop: &stop,
            refuse: &|nodes, by| self.refuses(making, bodies, own.name, nodes, by),
            wanted: self.wanted_of(own.name),
        };
        let found = checker.explore(&acts, &ends, &guide);
        *fuel = checker.fuel;
        let all = |of: &mut dyn Iterator<Item = &Node>| -> Vec<Tags> {
            let all: BTreeSet<Tags> = of.map(|n| n.state.tags.clone()).collect();
            all.into_iter().collect()
        };
        let made = |n: &&Node| matches!(n.by, By::Create(_));
        let below = Below {
            program,
            making,
            aggregate: bodies,
            starts: all(&mut found.nodes.iter().filter(made)),
            all: all(&mut found.nodes.iter()),
            pass: self,
        };
        let functions = bodies.actions.iter().chain(&bodies.deletions);
        let mut reached = Reached {
            aggregate: own.name,
            states: each_state(own.dims, placed(&below.all)),
            lists: Vec::new(),
            dead: (functions.zip(&found.live))
                .filter(|(_, live)| !**live)
                .map(|(f, _)| (own.name, f))
                .collect(),
            lost: found.lost,
            partly: found.partly(own.name),
            guessed: Vec::new(),
        };
        let explored = Explored {
            decl: own,
            checker,
            found,
        };
        let mut broken = Vec::new();
        breaks(program, making, bodies, &explored, &mut broken);
        let way = &mut Vec::new();
        below.lists(
            &explored.decl,
            &explored,
            way,
            &mut reached,
            (&mut broken, fuel),
        );
        (reached, broken)
    }
}

/// The entities below `of`, wherever they are owned, each once.
fn owned_below<'p>(program: &'p Program, of: &Decl<'p>, out: &mut Vec<&'p str>) {
    for (_, _, entity) in &of.lists {
        if !out.contains(&&entity.name[..]) {
            out.push(&entity.name);
            owned_below(program, &decl(program, &entity.name), out);
        }
    }
}

/// The aggregate and the entities below it.
fn whole<'p>(program: &'p Program, of: &Decl<'p>) -> Vec<Decl<'p>> {
    let mut names = vec![of.name];
    owned_below(program, of, &mut names);
    names.into_iter().map(|name| decl(program, name)).collect()
}

/// What the rules over states of an aggregate and its entities ask.
fn rule_questions(making: &Making<'_>, of: &Decl<'_>) -> Vec<Parts> {
    let rules = (whole(making.program, of).into_iter()).flat_map(|decl| &decl.bodies.invariants);
    (rules.filter(|rule| !rule.data))
        .map(|rule| Uses::reads(making, &rule.expr))
        .collect()
}

/// What a question is about.
#[derive(Clone, Copy)]
enum About<'p> {
    /// Which states of a dimension of the aggregate or an entity of it are
    /// reached.
    State(&'p str, usize),
    /// Whether an action or deletion of the aggregate can succeed.
    Success(&'p Function),
    /// Whether a run breaks a rule over states.
    Rule,
}

/// One thing to find out about an aggregate.
struct Question<'p> {
    about: About<'p>,
    /// All that the answer depends on.
    all: Parts,
    /// What it asks itself.
    own: Parts,
    /// What may still be followed to answer it, the most last.
    open: Vec<Parts>,
}

/// What the warnings and the rules of an aggregate ask: of every state field
/// which states are reached, of every action and deletion whether it can
/// succeed, and of every rule over states whether a run breaks it.
fn questions<'p>(making: &Making<'p>, of: &Decl<'p>, acts: &[Uses]) -> Vec<Question<'p>> {
    let rules = rule_questions(making, of).into_iter();
    let mut out: Vec<(About<'_>, Parts)> = rules.map(|asked| (About::Rule, asked)).collect();
    for decl in whole(making.program, of) {
        out.extend((0..decl.dims.len()).map(|dim| {
            let asked = Parts::from([Part::State(decl.name.to_string(), dim)]);
            (About::State(decl.name, dim), asked)
        }));
    }
    let reads = acts.iter().map(|uses| uses.reads.clone());
    out.extend((of.bodies.actions.iter().map(About::Success)).zip(reads));
    let ends = of.bodies.deletions.iter();
    out.extend(ends.map(|f| (About::Success(f), Uses::of(making, f).reads)));
    (out.into_iter())
        .map(|(about, asked)| {
            let mut open = asked::depends(making, acts, &asked);
            let all = open[0].clone();
            open.reverse();
            let own = open[0].clone();
            Question {
                about,
                all,
                own,
                open,
            }
        })
        .collect()
}

/// The answers for one aggregate.
struct Answers<'p> {
    /// The states and actions that no question ruled out.
    reached: Reached<'p>,
    /// Those that were found, so that no answer can rule them out. What is
    /// in neither is not known.
    found: Reached<'p>,
    questions: Vec<Question<'p>>,
    broken: Vec<Broken>,
}

/// Whether nothing is left to find out of what a question is about.
fn answered(
    program: &Program,
    about: About<'_>,
    reached: &Reached<'_>,
    found: &Reached<'_>,
) -> bool {
    let (of, dim) = match about {
        About::State(of, dim) => (of, dim),
        About::Success(f) => {
            let dead = |by: &Reached<'_>| by.dead.iter().any(|(_, d)| d.name == f.name);
            return dead(reached) || !dead(found);
        }
        About::Rule => return false,
    };
    let all = |states: &States, found: Option<&States>| {
        let mut asked = states.iter().filter(|(d, _)| *d == dim);
        asked.all(|s| found.is_some_and(|found| found.contains(s)))
    };
    (of != reached.aggregate || all(&reached.states, Some(&found.states)))
        && reached.lists.iter().all(|(name, lists)| {
            let known = found.lists.iter().find(|(n, _)| n == name);
            let owned = decl(program, name).lists;
            (lists.iter().zip(owned).enumerate())
                .filter(|(_, (_, (_, _, entity)))| entity.name == of)
                .all(|(l, (states, _))| all(states, known.and_then(|(_, f)| f.get(l))))
        })
}

/// What is still to be found by following `asked` where the aggregate, or an
/// entity of it, `of` is the root: what is not ruled out, nor found before.
/// `known` are the two. The states of an entity are found in the list it is in.
fn wanted(
    of: &Decl<'_>,
    asked: &Parts,
    questions: &[Question<'_>],
    known: (&Reached<'_>, &Reached<'_>),
    rule: bool,
) -> Wanted {
    let (reached, found) = known;
    let mut out = Wanted::default();
    let mut want = |list: Option<usize>, name: &str, states: &States, found: Option<&States>| {
        let followed = |dim: usize| asked.contains(&Part::State(name.to_string(), dim));
        let left = states
            .iter()
            .filter(|s| found.is_none_or(|f| !f.contains(s)));
        out.seen
            .extend((left.filter(|(d, _)| followed(*d))).map(|(d, s)| (list, *d, *s)));
    };
    let aggregate = of.name == reached.aggregate;
    if aggregate {
        want(None, of.name, &reached.states, Some(&found.states));
    }
    let list = |by: &Reached<'_>, l: usize| {
        let lists = by.lists.iter().find(|(name, _)| *name == of.name);
        lists.and_then(|(_, lists)| lists.get(l).cloned())
    };
    for (l, (_, _, entity)) in of.lists.iter().enumerate() {
        if let Some(states) = list(reached, l) {
            want(Some(l), &entity.name, &states, list(found, l).as_ref());
        }
    }
    let functions = of.bodies.actions.iter().chain(&of.bodies.deletions);
    let dead = |by: &Reached<'_>, f: &Function| by.dead.iter().any(|(_, d)| d.name == f.name);
    for (k, f) in functions.enumerate().filter(|_| aggregate) {
        let is = |q: &&Question<'_>| matches!(q.about, About::Success(g) if g.name == f.name);
        let asks = questions.iter().find(is);
        if asks.is_some_and(|q| q.own.is_subset(asked)) && dead(found, f) && !dead(reached, f) {
            out.live.push(k);
        }
    }
    // What is below the lists, and the runs that break a rule, are looked for
    // after that.
    let below = (of.lists.iter()).any(|(_, _, entity)| {
        let of_it = |p: &Part| matches!(p, Part::List(name, _) if *name == entity.name);
        asked.iter().any(of_it)
    });
    out.more = if rule || below { RUN_FUEL } else { 0 };
    out
}

/// Checks one aggregate, and its entities. Each question is answered by
/// following what it depends on, and where that is too much, less of it:
/// what is not reached then is not reached, but the rest may not be either.
fn checked<'p>(making: &Making<'p>, aggregate: &'p str) -> Answers<'p> {
    let program = making.program;
    let own = decl(program, aggregate);
    let uses: Vec<Uses> = (own.bodies.actions.iter())
        .map(|f| Uses::of(making, f))
        .collect();
    let mut reached = Reached {
        aggregate: own.name,
        states: written(making, own.bodies, own.name),
        lists: Vec::new(),
        dead: Vec::new(),
        lost: None,
        partly: Vec::new(),
        guessed: Vec::new(),
    };
    lists_written(making, own.bodies, &own, &mut reached);
    let functions = own.bodies.actions.iter().chain(&own.bodies.deletions);
    let mut found = Reached {
        aggregate: own.name,
        states: States::new(),
        lists: Vec::new(),
        dead: functions.map(|f| (own.name, f)).collect(),
        lost: None,
        partly: Vec::new(),
        guessed: Vec::new(),
    };
    let mut broken: Vec<Broken> = Vec::new();
    let asked_by_rules = rule_questions(making, &own);
    let (mut fuel, mut run_fuel, mut few_fuel) = (FUEL, RUN_FUEL, 5 * RUN_FUEL);
    let mut questions = questions(making, &own, &uses);
    // First each state field on its own, a graph of its states and the moves
    // between them. It is small, and what it rules out need not be looked for.
    let graphs: Vec<Parts> = (questions.iter())
        .filter(|q| matches!(q.about, About::State(..)))
        .map(|q| q.own.clone())
        .collect();
    let next = |questions: &[Question<'_>]| {
        asked::widest(questions.iter().filter_map(|q| q.open.last().cloned()))
    };
    let mut round = asked::widest(graphs.iter().cloned());
    if round.is_empty() {
        round = next(&questions);
    }
    while !round.is_empty() {
        for asked in round {
            let rule = asked_by_rules.iter().any(|r| r.is_subset(&asked));
            let wanted = |of: &Decl<'_>| {
                let known = (&reached, &found);
                (
                    of.name.to_string(),
                    wanted(of, &asked, &questions, known, rule),
                )
            };
            let wanted = whole(program, &own).iter().map(wanted).collect();
            let mut pass = Pass {
                uses: &uses,
                asked,
                few: None,
                avoid: Avoid::default(),
                wanted,
            };
            let warns = |q: &&Question<'_>| !matches!(q.about, About::Rule);
            let mut warned = questions.iter().filter(warns);
            let fuel = if graphs.contains(&pass.asked) {
                &mut { 2 * FUEL }
            } else if warned.any(|q| q.open.last() == Some(&pass.asked)) {
                &mut fuel
            } else {
                &mut run_fuel
            };
            let (now, breaks) = pass.run(making, aggregate, fuel);
            for q in questions.iter().filter(|q| q.all.is_subset(&pass.asked)) {
                found.find(program, &now, q.about);
            }
            let lost = now.lost.is_some();
            reached.narrow(now);
            for q in &mut questions {
                q.open.retain(|p| match lost {
                    true => *p != pass.asked,
                    false => !p.is_subset(&pass.asked),
                });
                if answered(program, q.about, &reached, &found) {
                    q.open.clear();
                }
            }
            if !breaks.is_empty() || (lost && rule) {
                merge(
                    &mut broken,
                    pass.shorter(making, aggregate, &mut few_fuel, breaks),
                );
            }
        }
        round = next(&questions);
    }
    Answers {
        reached,
        found,
        questions,
        broken,
    }
}

/// Another run than `first` that breaks the same rule with the same last step,
/// without what `avoid` says no run can do.
pub fn other(program: &Program, first: &Broken, avoid: &Avoid) -> Option<Vec<String>> {
    let program = &program.unfolded();
    let making = Making::of(program);
    let (aggregate, _) = first.run.last()?.rsplit_once('.')?;
    let own = decl(program, aggregate);
    let uses: Vec<Uses> = (own.bodies.actions.iter())
        .map(|f| Uses::of(&making, f))
        .collect();
    let rules = &decl(program, &first.of).bodies.invariants;
    let rule = rules.iter().find(|rule| rule.name == first.rule)?;
    let asked = Uses::reads(&making, &rule.expr);
    let mut pass = Pass {
        uses: &uses,
        asked: asked::depends(&making, &uses, &asked).swap_remove(0),
        few: None,
        avoid: avoid.clone(),
        wanted: Vec::new(),
    };
    [Some(1), Some(2), None].into_iter().find_map(|few| {
        pass.few = few;
        let (_, found) = pass.run(&making, aggregate, &mut { RUN_FUEL });
        let found = found.into_iter().find(|b| same_break(b, first));
        found.map(|b| b.run)
    })
}

/// Checks every aggregate of an accepted program, and its entities.
pub fn check(program: &Program) -> Checked {
    let program = &program.unfolded();
    let making = Making::of(program);
    let names = program.aggregates.iter().map(|a| &a.name[..]);
    let mut answers: Vec<Answers<'_>> = names.map(|name| checked(&making, name)).collect();
    let broken = (answers.iter_mut()).flat_map(|one| std::mem::take(&mut one.broken));
    Checked {
        broken: broken.collect(),
        diagnostics: unreached(program, &answers),
    }
}

/// `parts` as an error names them.
fn parts_named(program: &Program, parts: &Parts) -> String {
    const SHOWN: usize = 6;
    let name = |part: &Part| match part {
        Part::State(of, dim) => format!("`{of}.{}`", decl(program, of).dims[*dim].name),
        Part::List(of, field) => {
            let lists = decl(program, of).lists;
            let list = lists.iter().find(|(_, f, _)| f == field);
            format!("`{of}.{}`", list.expect("an owned list").0)
        }
    };
    let mut names: Vec<String> = parts.iter().take(SHOWN).map(name).collect();
    if parts.len() > SHOWN {
        names.push(format!("{} more", parts.len() - SHOWN));
    }
    let last = names.pop().unwrap_or_default();
    match names.is_empty() {
        true => last,
        false => format!("{} and {last}", names.join(", ")),
    }
}

/// The error for `what` the check of `one` cannot tell, which is a question
/// `about` accepts.
fn too_complex(
    program: &Program,
    (file, span): (&str, Span),
    what: &str,
    one: &Answers<'_>,
    about: impl Fn(&About<'_>) -> bool,
) -> Diagnostic {
    let question = one.questions.iter().find(|q| about(&q.about));
    let parts = question.map_or_else(String::new, |q| parts_named(program, &q.all));
    let message = format!(
        "cannot tell whether {what}: that depends on {parts}, which are in too many combinations \
         to follow; let fewer of them depend on each other"
    );
    Diagnostic::new(Code::TooComplex, file, span, message)
}

/// The states of the entities in the lists of one declaration, whichever
/// aggregate has them: those not ruled out and those found.
type Lists<'p> = (&'p str, Vec<(States, States)>);

/// The states and actions that no run gets to (SPEC.md §7.9), those for which
/// that cannot be told.
fn unreached(program: &Program, answers: &[Answers<'_>]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut never = |of: &Decl<'_>, (states, found): (&States, &States), by: &str| {
        for (d, dim) in of.dims.iter().enumerate() {
            let (file, spans) = &of.bodies.states[d];
            let mut open: Vec<usize> = Vec::new();
            for (s, state) in dim.states.iter().enumerate() {
                if !states.contains(&(d, s)) {
                    let (state, dim) = (&state.name, &dim.name);
                    let message = format!("state `{state}` of `{dim}` is never reached{by}");
                    out.push(Diagnostic::new(
                        Code::UnreachableState,
                        file,
                        spans[s],
                        message,
                    ));
                } else if !found.contains(&(d, s)) {
                    open.push(s);
                }
            }
            let Some(first) = open.first() else { continue };
            let names: Vec<String> = (open.iter())
                .map(|s| format!("`{}`", dim.states[*s].name))
                .collect();
            let what = format!(
                "{} of `{}` {} ever reached{by}",
                names.join(", "),
                dim.name,
                if names.len() > 1 { "are" } else { "is" }
            );
            let about = |a: &About<'_>| matches!(a, About::State(n, k) if *n == of.name && *k == d);
            let asks = |one: &&Answers<'_>| one.questions.iter().any(|q| about(&q.about));
            if let Some(one) = answers.iter().find(asks) {
                let place = (&file[..], spans[*first]);
                out.push(too_complex(program, place, &what, one, about));
            }
        }
    };
    for one in answers {
        let of = decl(program, one.reached.aggregate);
        never(&of, (&one.reached.states, &one.found.states), "");
    }
    // Of the lists of an entity that several aggregates own: what any of them
    // gets to.
    let mut below: Vec<Lists<'_>> = Vec::new();
    for one in answers {
        for (name, lists) in &one.reached.lists {
            let found = one.found.lists.iter().find(|(of, _)| of == name);
            let found = |l: usize| {
                found
                    .and_then(|(_, f)| f.get(l))
                    .cloned()
                    .unwrap_or_default()
            };
            let lists = (lists.iter().enumerate()).map(|(l, states)| (states.clone(), found(l)));
            match below.iter_mut().find(|(of, _)| of == name) {
                Some((_, all)) => {
                    for (all, (states, found)) in all.iter_mut().zip(lists) {
                        all.0.extend(states);
                        all.1.extend(found);
                    }
                }
                None => below.push((name, lists.collect())),
            }
        }
    }
    for (name, lists) in &below {
        for ((list, _, entity), (states, found)) in decl(program, name).lists.iter().zip(lists) {
            let by = format!(" by an entity of `{name}.{list}`");
            never(&decl(program, &entity.name), (states, found), &by);
        }
    }
    // An entity of no list, that commands make: as its constructors do.
    let making = Making::of(program);
    for entity in &program.entities {
        let owned = |b: &Bodies| {
            making
                .owned(&b.owner)
                .iter()
                .any(|(_, e)| *e == entity.name)
        };
        if !program.bodies.iter().any(owned) {
            let states = each_start(&making, &entity.name);
            let by = format!(" by a `{}`", entity.name);
            never(&decl(program, &entity.name), (&states, &states), &by);
        }
    }
    for one in answers {
        let name = one.reached.aggregate;
        let bodies = decl(program, name).bodies;
        // One that another action calls runs where that one does, also in
        // states the aggregate is only in between its lines.
        let called = |f: &Function, dead: &[(&str, &Function)]| {
            let by = |a: &&Function| !dead.iter().any(|(_, d)| d.name == a.name);
            let of_f = format!("{name}.{}", f.name);
            (bodies.actions.iter().filter(by))
                .any(|a| a.pasted.iter().any(|p| p.via.contains(&of_f)))
        };
        for (_, f) in (one.reached.dead.iter()).filter(|(_, f)| !called(f, &one.reached.dead)) {
            let (path, span) = place(bodies, f);
            let message = format!(
                "action `{name}.{}` is never enabled in a reachable state",
                f.name
            );
            out.push(Diagnostic::new(Code::DeadAction, path, span, message));
        }
        let ruled_out = |f: &Function| one.reached.dead.iter().any(|(_, d)| d.name == f.name);
        let open = |f: &Function| !ruled_out(f) && !called(f, &one.found.dead);
        for (_, f) in one.found.dead.iter().filter(|(_, f)| open(f)) {
            let what = format!("`{name}.{}` is ever enabled in a reachable state", f.name);
            let about = |a: &About<'_>| matches!(a, About::Success(g) if g.name == f.name);
            out.push(too_complex(program, place(bodies, f), &what, one, about));
        }
    }
    out
}
