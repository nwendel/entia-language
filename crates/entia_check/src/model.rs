//! What the state checker ([`crate::states`]) says of a program (SPEC.md
//! §7.8, §7.9): the states and actions no run gets to, and for an invariant
//! over states that a run breaks, that run, for the proofs to try.

use crate::belongs::each;
use crate::core::{Dimension, EntityDecl, Ty};
use crate::run::{Bodies, Broken, Expr, Function, Program};
use crate::states::{Act, By, Checker, Found, Known, Lost, Making, Node, Tags, choices};
use crate::track::{self, Down, Track};
use entia_diagnostics::{Code, Diagnostic, Span};
use std::collections::BTreeSet;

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

fn each_state<'t>(all: impl IntoIterator<Item = &'t Tags>) -> States {
    (all.into_iter())
        .flat_map(|tags| tags.iter().copied().enumerate())
        .collect()
}

/// What runs get to.
#[derive(Default)]
struct Reached<'p> {
    /// The states of each aggregate.
    aggregates: Vec<(&'p str, States)>,
    /// Per declaration and owned list of it, the states of the entities
    /// there, in every aggregate that has them.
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
    let mut out = each_state(&making.starts(name));
    for action in &of.actions {
        each(&action.body, &mut |s| {
            (s.exprs().into_iter()).for_each(|e| moves(name, e, &mut out));
        });
    }
    out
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
        each_state(&{ nodes }.fold(BTreeSet::new(), |mut all, node| {
            all.extend(node.state.present(list).into_iter().map(|(tags, _)| tags));
            all
        }))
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
}

impl<'m, 'p> Below<'m, 'p> {
    /// What the entities along the owned lists `way` can be, by following
    /// one of them.
    fn follow(&self, entity: &'p str, way: &[(Down, Ty)]) -> Result<Explored<'m, 'p>, Lost> {
        let path: Vec<Down> = way.iter().map(|(d, _)| d.clone()).collect();
        let mut acts = Vec::new();
        for function in &self.aggregate.actions {
            let mut act = act(self.making, function);
            act.body = (Track::new(&path, act.params.len()).block(&act.body)).ok_or(Lost)?;
            act.slots = track::slot_types(Ty::EntityRef(entity.to_string()), &act.slots);
            act.params.extend(way.iter().map(|(_, key)| key.clone()));
            for given in &mut act.givens {
                given.resize(act.params.len() - 1, Known::Made);
            }
            acts.push(act);
        }
        let mut checker = Checker::new(self.making, entity, true);
        let found = checker.follow(&acts, &self.starts, &self.all)?;
        Ok(Explored {
            decl: decl(self.program, entity),
            checker,
            found,
        })
    }

    /// The states of the entities in every owned list of `of`, along `way`,
    /// and in the lists of those. `explored` is what was found of `of`;
    /// where that is nothing, by what the actions write. The runs that break
    /// their rules go to `broken`.
    fn lists(
        &self,
        of: &Decl<'p>,
        explored: Option<&Explored<'_, 'p>>,
        way: &mut Vec<(Down, Ty)>,
        out: &mut Reached<'p>,
        broken: &mut Vec<Broken>,
    ) {
        for (l, (_, field, entity)) in of.lists.iter().enumerate() {
            let states = match explored {
                Some(explored) => explored.list(l),
                None => written(self.making, self.aggregate, &entity.name),
            };
            out.list(of.name, l, states);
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
            let followed = explored.and_then(|_| self.follow(&entity.name, way).ok());
            if let Some(followed) = &followed {
                breaks(self.program, self.making, self.aggregate, followed, broken);
            }
            self.lists(&below, followed.as_ref(), way, out, broken);
            way.pop();
        }
    }
}

/// The body of an action, with every choice of the states the entities it
/// is given may be in.
fn act(making: &Making<'_>, function: &Function) -> Act {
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
    }
}

/// The constructor (where it is known, and one is declared) and the actions
/// of the aggregate `of` that lead to `nodes[at]`, which are states of `root`:
/// the aggregate, or an entity of it.
fn run_to(making: &Making<'_>, of: &Bodies, root: &str, nodes: &[Node], at: usize) -> Vec<String> {
    let mut run = Vec::new();
    let mut from = Some(at);
    while let Some(at) = from {
        let named = |step: &str| format!("{}.{step}", of.owner);
        from = match nodes[at].by {
            By::Create(create) => {
                let made = named(making.constructor(root, create));
                if root == of.owner && of.places.iter().any(|(name, _)| *name == made) {
                    run.push(made);
                }
                None
            }
            By::Action(action, before) => {
                run.push(named(&of.actions[action].name));
                before
            }
        };
    }
    run.reverse();
    run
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
    let own = (of.decl.bodies.invariants.iter()).map(|rule| (of.decl.name, None, rule));
    let below = of
        .decl
        .lists
        .iter()
        .enumerate()
        .flat_map(|(l, (_, _, entity))| {
            let rules = &decl(program, &entity.name).bodies.invariants;
            rules
                .iter()
                .map(move |rule| (&entity.name[..], Some(l), rule))
        });
    let rules: Vec<_> = own.chain(below).filter(|(.., rule)| !rule.data).collect();
    // Whether every run through a node has broken a rule by then.
    let mut spent: Vec<bool> = Vec::new();
    for (at, node) in nodes.iter().enumerate() {
        let before = match node.by {
            By::Action(_, Some(before)) => spent[before],
            _ => false,
        };
        let mut sure = before;
        for (name, list, rule) in &rules {
            let (some, all) = match list {
                None => of.checker.broken(&node.state, &rule.expr),
                Some(list) => of.checker.broken_in(&node.state, *list, &rule.expr),
            };
            sure |= all;
            if !some || before {
                continue;
            }
            let run = run_to(making, aggregate, of.decl.name, nodes, at);
            let same =
                |b: &Broken| (&b.of[..], &b.rule, b.run.last()) == (*name, &rule.name, run.last());
            if !out[known..].iter().any(same) {
                out.push(Broken {
                    of: (*name).to_string(),
                    rule: rule.name.clone(),
                    run,
                });
            }
        }
        spent.push(sure);
    }
}

/// Checks every aggregate of an accepted program, and its entities.
pub fn check(program: &Program) -> Checked {
    let making = Making::of(program);
    let mut reached = Reached::default();
    let mut broken = Vec::new();
    for aggregate in &program.aggregates {
        let own = decl(program, &aggregate.name);
        let bodies = own.bodies;
        let acts: Vec<Act> = bodies.actions.iter().map(|f| act(&making, f)).collect();
        let ends: Vec<Act> = bodies.deletions.iter().map(|f| act(&making, f)).collect();
        let mut below = Below {
            program,
            making: &making,
            aggregate: bodies,
            starts: Vec::new(),
            all: Vec::new(),
        };
        let mut checker = Checker::new(&making, own.name, false);
        let Ok(found) = checker.explore(&acts, &ends) else {
            let states = written(&making, bodies, own.name);
            reached.aggregates.push((own.name, states));
            below.lists(&own, None, &mut Vec::new(), &mut reached, &mut broken);
            continue;
        };
        let all = |of: &mut dyn Iterator<Item = &Node>| -> Vec<Tags> {
            let all: BTreeSet<Tags> = of.map(|n| n.state.tags.clone()).collect();
            all.into_iter().collect()
        };
        let made = |n: &&Node| matches!(n.by, By::Create(_));
        below.starts = all(&mut found.nodes.iter().filter(made));
        below.all = all(&mut found.nodes.iter());
        (reached.aggregates).push((own.name, each_state(&below.all)));
        let acts = bodies.actions.iter().chain(&bodies.deletions);
        (reached.dead).extend(
            (acts.zip(&found.live))
                .filter(|(_, live)| !**live)
                .map(|(f, _)| (own.name, f)),
        );
        let explored = Explored {
            decl: own,
            checker,
            found,
        };
        breaks(program, &making, bodies, &explored, &mut broken);
        let (way, all) = (&mut Vec::new(), Some(&explored));
        below.lists(&explored.decl, all, way, &mut reached, &mut broken);
    }
    Checked {
        diagnostics: unreached(program, &reached),
        broken,
    }
}

/// The states and actions that no run gets to (SPEC.md §7.9), and the
/// private actions nothing calls (§7.13.5).
fn unreached(program: &Program, reached: &Reached<'_>) -> Vec<Diagnostic> {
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
    for (name, states) in &reached.aggregates {
        never(&decl(program, name), states, "");
    }
    for (name, lists) in &reached.lists {
        for ((list, _, entity), states) in decl(program, name).lists.iter().zip(lists) {
            let by = format!(" by an entity of `{name}.{list}`");
            never(&decl(program, &entity.name), states, &by);
        }
    }
    for (name, f) in &reached.dead {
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
