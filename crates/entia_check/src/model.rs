//! What the state checker ([`crate::states`]) says of a program (SPEC.md
//! §7.8, §7.9): the states and actions no run gets to, and for an invariant
//! over states that a run breaks, that run, for the proofs to try.

use crate::asked::{self, Part, Parts, Uses};
use crate::belongs::each;
use crate::core::{Dimension, EntityDecl, Ty};
use crate::run::{Avoid, Bodies, Broken, Expr, Function, OwnRule, Program};
use crate::states::{
    Act, By, Checker, Found, Guide, HIDDEN, Known, Lost, Making, Node, State, Tags, choices,
};
use crate::track::{self, Down, Track};
use entia_diagnostics::{Code, Diagnostic, Span};
use std::collections::BTreeSet;

/// How many lines the checker runs for one aggregate before it gives up,
/// after about a second. It then says less: no proof needs it.
const FUEL: usize = 1_000_000;

/// What the state checker found.
pub struct Checked {
    /// The warnings.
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

/// The states in `all`; of a dimension that is not followed every one.
fn each_state<'t>(dims: &[Dimension], all: impl IntoIterator<Item = &'t Tags>) -> States {
    let mut out = States::new();
    for (dim, state) in all.into_iter().flat_map(|tags| tags.iter().enumerate()) {
        match *state {
            HIDDEN => out.extend((0..dims[dim].states.len()).map(|s| (dim, s))),
            state => _ = out.insert((dim, state)),
        }
    }
    out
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

    /// What `other`, found of the same aggregate, says too.
    fn narrow(&mut self, other: Reached<'p>) {
        self.states.retain(|s| other.states.contains(s));
        let lists = self.lists.iter_mut().flat_map(|(_, lists)| lists);
        let others = other.lists.iter().flat_map(|(_, lists)| lists);
        for (mine, other) in lists.zip(others) {
            mine.retain(|s| other.contains(s));
        }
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
    let mut out = each_state(making.dims(name), &making.starts(name));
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
        each_state(&self.decl.lists[list].2.dims, &all)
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
    /// one of them.
    fn follow(
        &self,
        entity: &'p str,
        way: &[(Down, Ty)],
        fuel: &mut usize,
    ) -> Result<Explored<'m, 'p>, Lost> {
        let path: Vec<Down> = way.iter().map(|(d, _)| d.clone()).collect();
        let mut acts = Vec::new();
        for (function, uses) in self.aggregate.actions.iter().zip(self.pass.uses) {
            let mut act = act(self.making, function, self.pass.idle(uses));
            act.body =
                (Track::new(&path, act.params.len()).block(&act.body)).ok_or(Lost::Unread)?;
            act.slots = track::slot_types(Ty::EntityRef(entity.to_string()), &act.slots);
            act.params.extend(way.iter().map(|(_, key)| key.clone()));
            for given in &mut act.givens {
                given.resize(act.params.len() - 1, Known::Made);
            }
            acts.push(act);
        }
        let decl = decl(self.program, entity);
        let mut checker = Checker::new(self.making, entity, true, *fuel, self.pass.few);
        let stop = |checker: &Checker<'_, '_>, state: &State| {
            self.pass.few.is_some() && broken_now(checker, &rules(self.program, &decl), state)
        };
        let guide = Guide {
            stop: &stop,
            refuse: &|nodes, by| {
                (self.pass).refuses(self.making, self.aggregate, entity, nodes, by)
            },
        };
        let found = checker.follow(&acts, &self.starts, &self.all, &guide);
        *fuel = checker.fuel;
        let found = found?;
        Ok(Explored {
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
    ) -> Result<(), Lost> {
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
            let followed = self.follow(&entity.name, way, fuel);
            match followed {
                Ok(followed) => {
                    breaks(self.program, self.making, self.aggregate, &followed, broken);
                    self.lists(&below, &followed, way, out, (broken, fuel))?;
                }
                Err(Lost::Unread) => lists_written(self.making, self.aggregate, &below, out),
                Err(Lost::Long) => return Err(Lost::Long),
            }
            way.pop();
        }
        Ok(())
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
}

impl Pass<'_> {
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
            if let Ok((_, more)) = self.run(making, aggregate, fuel) {
                merge(&mut found, more);
            }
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
    ) -> Result<(Reached<'p>, Vec<Broken>), Lost> {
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
    ) -> Result<(Reached<'p>, Vec<Broken>), Lost> {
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
        };
        let found = checker.explore(&acts, &ends, &guide);
        *fuel = checker.fuel;
        let found = found?;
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
            states: each_state(own.dims, &below.all),
            lists: Vec::new(),
            dead: (functions.zip(&found.live))
                .filter(|(_, live)| !**live)
                .map(|(f, _)| (own.name, f))
                .collect(),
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
        )?;
        Ok((reached, broken))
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

/// What the warnings and the rules of an aggregate ask: of every state field
/// which states are reached, of every action and deletion whether it can
/// succeed, and of every rule over states whether a run breaks it.
fn questions(making: &Making<'_>, of: &Decl<'_>, acts: &[Uses]) -> Vec<Parts> {
    let mut out = rule_questions(making, of);
    for decl in whole(making.program, of) {
        let state = |dim| Parts::from([Part::State(decl.name.to_string(), dim)]);
        out.extend((0..decl.dims.len()).map(state));
    }
    out.extend(acts.iter().map(|uses| uses.reads.clone()));
    let ends = of.bodies.deletions.iter();
    out.extend(ends.map(|f| Uses::of(making, f).reads));
    out
}

/// Checks one aggregate, and its entities. Each question is answered by
/// following what it depends on, and where that is too much, less of it.
fn checked<'p>(making: &Making<'p>, aggregate: &'p str) -> (Reached<'p>, Vec<Broken>) {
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
    };
    lists_written(making, own.bodies, &own, &mut reached);
    let mut broken: Vec<Broken> = Vec::new();
    let asked_by_rules = rule_questions(making, &own);
    let (mut fuel, mut few_fuel) = (FUEL, FUEL);
    // Per question what it may follow, the most last.
    let mut open: Vec<Vec<Parts>> = (questions(making, &own, &uses).iter())
        .map(|asked| {
            let mut depends = asked::depends(making, &uses, asked);
            depends.reverse();
            depends
        })
        .collect();
    while !open.is_empty() {
        for asked in asked::widest(open.iter().filter_map(|less| less.last().cloned())) {
            let mut pass = Pass {
                uses: &uses,
                asked,
                few: None,
                avoid: Avoid::default(),
            };
            let breaks = match pass.run(making, aggregate, &mut fuel) {
                Ok((found, breaks)) => {
                    open.retain(|less| less.last().is_some_and(|p| !p.is_subset(&pass.asked)));
                    reached.narrow(found);
                    if breaks.is_empty() {
                        continue;
                    }
                    breaks
                }
                Err(_) => {
                    for less in &mut open {
                        less.pop_if(|p| *p == pass.asked);
                    }
                    if !asked_by_rules
                        .iter()
                        .any(|rule| rule.is_subset(&pass.asked))
                    {
                        continue;
                    }
                    Vec::new()
                }
            };
            merge(
                &mut broken,
                pass.shorter(making, aggregate, &mut few_fuel, breaks),
            );
        }
        open.retain(|less| !less.is_empty());
    }
    (reached, broken)
}

/// Another run than `first` that breaks the same rule with the same last step,
/// without what `avoid` says no run can do.
pub fn other(program: &Program, first: &Broken, avoid: &Avoid) -> Option<Vec<String>> {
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
    };
    [Some(1), Some(2), None].into_iter().find_map(|few| {
        pass.few = few;
        let (_, found) = pass.run(&making, aggregate, &mut { FUEL }).ok()?;
        let found = found.into_iter().find(|b| same_break(b, first));
        found.map(|b| b.run)
    })
}

/// Checks every aggregate of an accepted program, and its entities.
pub fn check(program: &Program) -> Checked {
    let making = Making::of(program);
    let mut reached = Vec::new();
    let mut broken = Vec::new();
    for aggregate in &program.aggregates {
        let (one, breaks) = checked(&making, &aggregate.name);
        reached.push(one);
        broken.extend(breaks);
    }
    Checked {
        diagnostics: unreached(program, &reached),
        broken,
    }
}

/// The states and actions that no run gets to (SPEC.md §7.9), and the
/// private actions nothing calls (§7.13.5).
fn unreached(program: &Program, reached: &[Reached<'_>]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut never = |of: &Decl<'_>, states: &States, by: &str| {
        for (d, dim) in of.dims.iter().enumerate() {
            let (file, spans) = &of.bodies.states[d];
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
                }
            }
        }
    };
    for one in reached {
        never(&decl(program, one.aggregate), &one.states, "");
    }
    // Of the lists of an entity that several aggregates own: what any of them
    // gets to.
    let mut below: Vec<(&str, Vec<States>)> = Vec::new();
    for (name, lists) in reached.iter().flat_map(|one| &one.lists) {
        match below.iter_mut().find(|(of, _)| of == name) {
            Some((_, all)) => {
                for (all, states) in all.iter_mut().zip(lists) {
                    all.extend(states);
                }
            }
            None => below.push((name, lists.clone())),
        }
    }
    for (name, lists) in &below {
        for ((list, _, entity), states) in decl(program, name).lists.iter().zip(lists) {
            let by = format!(" by an entity of `{name}.{list}`");
            never(&decl(program, &entity.name), states, &by);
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
            let states = each_state(&entity.dims, &making.starts(&entity.name));
            let by = format!(" by a `{}`", entity.name);
            never(&decl(program, &entity.name), &states, &by);
        }
    }
    for (name, f) in reached.iter().flat_map(|one| &one.dead) {
        let (path, span) = place(decl(program, name).bodies, f);
        let message = format!(
            "action `{name}.{}` is never enabled in a reachable state",
            f.name
        );
        out.push(Diagnostic::new(Code::DeadAction, path, span, message));
    }
    for bodies in &program.bodies {
        for (name, file, span) in &bodies.unused {
            let message = match file.ends_with(".constructor.entia") {
                true => format!(
                    "private constructor `{0}.{name}` is never called by `{0}`",
                    bodies.owner
                ),
                false => format!(
                    "private action `{}.{name}` is never called by a public action",
                    bodies.owner
                ),
            };
            out.push(Diagnostic::new(
                Code::UnusedPrivateAction,
                file,
                *span,
                message,
            ));
        }
    }
    out
}
