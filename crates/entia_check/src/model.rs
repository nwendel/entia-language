//! What the state checker ([`crate::states`]) says of a program (SPEC.md
//! §7.4–§7.9): every invariant over states, of every aggregate and of every
//! entity wherever it is owned, with a shortest way to a state that breaks
//! it, and the states and actions that no run gets to.
//!
//! `entia --model-checker <cmd>` has another implementation say the same
//! (SPEC.md §11): the conformance suite runs the Lean one so.

use crate::core::{Dimension, EntityDecl, Ty};
use crate::run::{Bodies, Broken, Function, OwnRule, Program};
use crate::states::{Act, Bag, Checker, Found, Known, Making, Node, Note, State, Tags, choices};
use crate::track::{self, Down, Track};
use entia_diagnostics::{Code, Diagnostic, MoveStep, PathStep, Span};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// What a checker says of one aggregate, or of the entities along one path
/// of owned lists (SPEC.md §11).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Verdict {
    /// The aggregate, then the fields that are the owned lists on the way.
    pub path: Vec<String>,
    /// The states it can be in between actions, one per dimension.
    pub states: BTreeSet<Tags>,
    /// Per owned list, the states its entities can be in.
    pub entities: Vec<BTreeSet<Tags>>,
    /// Per invariant over states, by name, whether it always holds.
    pub invariants: Vec<(String, bool)>,
    /// The actions and deletions of an aggregate that can succeed.
    pub live: BTreeSet<String>,
}

/// What the state checker found.
pub struct Checked {
    pub verdicts: Vec<Verdict>,
    /// The warnings.
    pub diagnostics: Vec<Diagnostic>,
    /// The rules it found broken, each once, with a run to where they are.
    pub broken: Vec<Broken>,
    /// It could not follow some action to the end: it then says less, and
    /// nothing that is wrong.
    pub lost: bool,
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

/// `status is Picked`, or `a is X and b is Y`.
fn tags_text(dims: &[Dimension], tags: &Tags, joined: &str) -> String {
    let texts: Vec<String> = (dims.iter().zip(tags))
        .map(|(d, s)| format!("{} is {}", d.name, d.states[*s].name))
        .collect();
    texts.join(joined)
}

fn states_reached(nodes: &[Node]) -> BTreeSet<Tags> {
    nodes.iter().map(|n| n.state.tags.clone()).collect()
}

/// What was found of an aggregate or an entity, with its checker.
struct Explored<'m, 'p> {
    decl: Decl<'p>,
    checker: Checker<'m, 'p>,
    found: Found,
}

/// Reads `rule` in every state found: the first in which it is not true,
/// or `None`.
fn broken(nodes: &[Node], rule: impl Fn(&State) -> Known) -> Option<usize> {
    let mut maybe = None;
    for (k, node) in nodes.iter().enumerate() {
        match rule(&node.state) {
            Known::Bool(true) => {}
            Known::Bool(false) => return Some(k),
            _ => maybe = maybe.or(Some(k)),
        }
    }
    maybe
}

struct Reports<'p> {
    program: &'p Program,
    making: &'p Making<'p>,
    aggregate: Decl<'p>,
    verdicts: Vec<Verdict>,
    out: Vec<Broken>,
    /// The aggregate and entities of which it is not known what every
    /// entity in their lists gets to.
    lost: BTreeSet<String>,
}

/// The place of an action or deletion of an aggregate, for a report.
fn place<'p>(bodies: &'p Bodies, function: &'p Function) -> (&'p str, Span) {
    (&function.path, bodies.place(&function.name))
}

impl<'p> Reports<'p> {
    /// The steps to `nodes[at]` (SPEC.md §7.8.1).
    fn path(&self, of: &Explored<'_, 'p>, at: usize) -> (Vec<PathStep>, bool) {
        let mut chain = vec![at];
        while let Some(before) = of.found.nodes[chain[chain.len() - 1]].before {
            chain.push(before);
        }
        let mut steps = Vec::new();
        let mut entities = false;
        for k in chain.into_iter().rev() {
            let node = &of.found.nodes[k];
            let mut moves = Vec::new();
            for note in &node.notes {
                entities |= !matches!(note, Note::Move { .. } | Note::Start { .. });
                if let Note::Start { create, lists } = note {
                    entities |= lists.iter().any(|bag| !bag.is_empty());
                    let name = self.making.constructor(of.decl.name, *create);
                    moves.clear();
                    // Without a constructor there is no step.
                    let whole = format!("{}.{name}", of.decl.name);
                    if !of.decl.bodies.places.iter().any(|(n, _)| *n == whole) {
                        continue;
                    }
                    let tags = self.making.tags_of(of.decl.name, *create);
                    let mut starts: Vec<MoveStep> = (of.decl.dims.iter().zip(tags))
                        .map(|(d, s)| MoveStep {
                            dimension: Some(d.name.clone()),
                            to: Some(d.states[*s].name.clone()),
                            ..MoveStep::default()
                        })
                        .collect();
                    starts.extend((of.decl.lists.iter().zip(lists)).map(|((name, ..), bag)| {
                        MoveStep {
                            list: Some((*name).to_string()),
                            entities: Some(["none", "one", "many"][bag.len().min(2)].to_string()),
                            ..MoveStep::default()
                        }
                    }));
                    steps.push(PathStep {
                        action: whole,
                        moves: starts,
                    });
                    continue;
                }
                moves.push(self.change(of, note));
            }
            if let Some(action) = node.action {
                let name = &self.aggregate.bodies.actions[action].name;
                steps.push(PathStep {
                    action: format!("{}.{name}", self.aggregate.name),
                    moves,
                });
            }
        }
        (steps, entities)
    }

    fn change(&self, of: &Explored<'_, 'p>, note: &Note) -> MoveStep {
        let moved = |dims: &[Dimension], dim: usize, from: usize, to: usize| MoveStep {
            dimension: Some(dims[dim].name.clone()),
            from: Some(dims[dim].states[from].name.clone()),
            to: Some(dims[dim].states[to].name.clone()),
            ..MoveStep::default()
        };
        match note {
            Note::Start { .. } => unreachable!("a step of its own"),
            Note::Move { dim, from, to, via } => MoveStep {
                via: via.to_vec(),
                ..moved(of.decl.dims, *dim, *from, *to)
            },
            Note::Entity {
                list,
                dim,
                from,
                to,
                each,
                via,
            } => {
                let (name, _, entity) = of.decl.lists[*list];
                MoveStep {
                    list: Some(name.to_string()),
                    entities: Some(if *each { "each" } else { "one" }.to_string()),
                    via: via.to_vec(),
                    ..moved(&entity.dims, *dim, *from, *to)
                }
            }
            Note::Append { list, tags, via } | Note::Remove { list, tags, via } => {
                let (name, _, entity) = of.decl.lists[*list];
                let tags = Some(tags_text(&entity.dims, tags, " and "));
                let added = matches!(note, Note::Append { .. });
                let (from, to) = if added { (None, tags) } else { (tags, None) };
                MoveStep {
                    list: Some(name.to_string()),
                    from,
                    to,
                    entities: Some("one".to_string()),
                    edit: Some(if added { "append" } else { "remove" }.to_string()),
                    via: via.to_vec(),
                    ..MoveStep::default()
                }
            }
        }
    }

    /// The violating state as text (SPEC.md §7.8.1, §7.14.7).
    fn state_text(of: &Explored<'_, 'p>, state: &State) -> String {
        let mut shown = Vec::new();
        if !of.decl.dims.is_empty() {
            shown.push(tags_text(of.decl.dims, &state.tags, ", "));
        }
        for (l, (name, _, entity)) in of.decl.lists.iter().enumerate() {
            let bag: Bag = state.present(l);
            let kinds: BTreeSet<&Tags> = bag.iter().collect();
            let counts: Vec<String> = (kinds.into_iter())
                .map(|tags| {
                    let many = bag.iter().filter(|t| *t == tags).count() > 1;
                    let text = tags_text(&entity.dims, tags, " and ");
                    format!("{text} {}", if many { "×2+" } else { "×1" })
                })
                .collect();
            let counts = if counts.is_empty() {
                "none".to_string()
            } else {
                counts.join(", ")
            };
            shown.push(format!("{name}: {counts}"));
        }
        if shown.is_empty() {
            "the initial state".to_string()
        } else {
            shown.join(", ")
        }
    }

    /// `E0300` for a rule of `owner`, called `name`, broken in `nodes[at]`.
    fn violated(
        &mut self,
        of: &Explored<'_, 'p>,
        at: usize,
        (owner, rule): (&str, &OwnRule),
        name: &str,
        one: bool,
    ) {
        let (path, entities) = self.path(of, at);
        let mut actions = 0;
        let mut node = Some(at);
        while let Some(k) = node {
            actions += usize::from(of.found.nodes[k].action.is_some());
            node = of.found.nodes[k].before;
        }
        let how = match (&path[..], actions) {
            ([], _) => "already in the initial state".to_string(),
            ([made, ..], 0) => format!("right after `{}`", made.action),
            (_, 1) => "after 1 action".to_string(),
            (_, n) => format!("after {n} actions"),
        };
        let diagnostic = Diagnostic::new(
            Code::InvariantViolated,
            &rule.path,
            rule.at,
            format!("invariant `{name}` is violated {how}"),
        )
        .with_expected("holds in every reachable state")
        .with_found(Self::state_text(of, &of.found.nodes[at].state))
        .with_path(path)
        .approximate(entities || one);
        self.out.push(Broken {
            of: owner.to_string(),
            rule: rule.name.clone(),
            diagnostic,
        });
    }

    /// It could not follow `name`: an entity of a list, or the aggregate.
    fn lose(&mut self, name: &str) {
        if self.lost.insert(name.to_string()) {
            for (_, _, entity) in decl(self.program, name).lists {
                self.lose(&entity.name);
            }
        }
    }

    /// Checks the entities of every list `of` owns, and those they own.
    /// `starts` and `all` are the states the aggregate starts in and can be
    /// in.
    fn below(
        &mut self,
        of: &Explored<'_, 'p>,
        way: &mut Vec<(Down, String, Ty)>,
        (starts, all): (&[Tags], &[Tags]),
    ) {
        let making = self.making;
        'lists: for (l, (field, index, entity)) in of.decl.lists.iter().enumerate() {
            way.push((
                Down {
                    field: *index,
                    entity: entity.name.clone(),
                    key: entity.key,
                },
                (*field).to_string(),
                entity.fields[entity.key].ty.clone(),
            ));
            let path: Vec<Down> = way.iter().map(|(d, ..)| d.clone()).collect();
            let mut acts = Vec::new();
            for function in &self.aggregate.bodies.actions {
                let mut act = act(making, function);
                let Some(body) = Track::new(&path, act.params.len()).block(&act.body) else {
                    self.lose(&entity.name);
                    way.pop();
                    continue 'lists;
                };
                act.body = body;
                act.slots = track::slot_types(Ty::EntityRef(entity.name.clone()), &act.slots);
                act.params.extend(way.iter().map(|(_, _, key)| key.clone()));
                for given in &mut act.givens {
                    given.resize(act.params.len() - 1, Known::Made);
                }
                acts.push(act);
            }
            let mut checker = Checker::new(making, &entity.name, true);
            let Ok(found) = checker.follow(&acts, starts, all) else {
                self.lose(&entity.name);
                way.pop();
                continue;
            };
            let explored = Explored {
                decl: decl(self.program, &entity.name),
                checker,
                found,
            };
            let names: Vec<&str> = way.iter().map(|(_, n, _)| n.as_str()).collect();
            let names = names.join(".");
            let mut invariants = Vec::new();
            for rule in explored.decl.bodies.invariants.iter().filter(|r| !r.data) {
                // It may be read on the entities of the list in the states
                // of what owns it, or on the one entity followed: each knows
                // something the other does not.
                let above = broken(&of.found.nodes, |s| of.checker.each_holds(s, l, &rule.expr));
                let own = broken(&explored.found.nodes, |s| {
                    explored.checker.holds(s, &rule.expr)
                });
                invariants.push((rule.name.clone(), above.is_none() || own.is_none()));
                if let (Some(above), Some(own)) = (above, own) {
                    let name = format!("{names}.{}", rule.name);
                    let sure = of
                        .checker
                        .each_holds(&of.found.nodes[above].state, l, &rule.expr);
                    match sure {
                        Known::Bool(false) => {
                            self.violated(of, above, (&entity.name, rule), &name, way.len() > 1)
                        }
                        _ => self.violated(&explored, own, (&entity.name, rule), &name, true),
                    }
                }
            }
            let mut names = vec![self.aggregate.name.to_string()];
            names.extend(way.iter().map(|(_, n, _)| n.clone()));
            self.verdict(names, &explored, invariants);
            self.below(&explored, way, (starts, all));
            way.pop();
        }
    }

    fn verdict(
        &mut self,
        path: Vec<String>,
        of: &Explored<'_, 'p>,
        invariants: Vec<(String, bool)>,
    ) {
        let bodies = of.decl.bodies;
        let acts = bodies.actions.iter().chain(&bodies.deletions);
        self.verdicts.push(Verdict {
            path,
            states: states_reached(&of.found.nodes),
            entities: (0..of.decl.lists.len())
                .map(|l| {
                    of.found
                        .nodes
                        .iter()
                        .flat_map(|n| n.state.present(l))
                        .collect()
                })
                .collect(),
            invariants,
            live: (acts.zip(&of.found.live).filter(|(_, live)| **live))
                .map(|(f, _)| f.name.clone())
                .collect(),
        });
    }
}

/// The body of an action, with every choice of the states the entities it
/// is given may be in.
fn act<'p>(making: &Making<'p>, function: &'p Function) -> Act<'p> {
    let params: Vec<Ty> = function.params.iter().map(|p| p.ty.clone()).collect();
    let given: Vec<Vec<Known>> = (params.iter().skip(1))
        .map(|ty| match ty {
            Ty::EntityRef(name) => making.starts(name).into_iter().map(Known::Born).collect(),
            _ => vec![Known::Made],
        })
        .collect();
    Act {
        name: &function.name,
        body: function.body.clone(),
        params,
        slots: function.let_types.clone(),
        givens: choices(&given),
        function,
    }
}

/// Checks every aggregate of an accepted program, and its entities.
pub fn check(program: &Program) -> Checked {
    let making = Making::of(program);
    let mut verdicts = Vec::new();
    let mut found_broken: Vec<Broken> = Vec::new();
    let mut lost = BTreeSet::new();
    for aggregate in &program.aggregates {
        let mut reports = Reports {
            program,
            making: &making,
            aggregate: decl(program, &aggregate.name),
            verdicts: Vec::new(),
            out: Vec::new(),
            lost: BTreeSet::new(),
        };
        let own = decl(program, &aggregate.name);
        let bodies = own.bodies;
        let acts: Vec<Act<'_>> = bodies.actions.iter().map(|f| act(&making, f)).collect();
        let ends: Vec<Act<'_>> = bodies.deletions.iter().map(|f| act(&making, f)).collect();
        let mut checker = Checker::new(&making, own.name, false);
        match checker.explore(&acts, &ends) {
            Err(_) => reports.lose(&aggregate.name),
            Ok(found) => {
                let explored = Explored {
                    decl: own,
                    checker,
                    found,
                };
                let mut invariants = Vec::new();
                for rule in bodies.invariants.iter().filter(|r| !r.data) {
                    let at = broken(&explored.found.nodes, |s| {
                        explored.checker.holds(s, &rule.expr)
                    });
                    invariants.push((rule.name.clone(), at.is_none()));
                    if let Some(at) = at {
                        reports.violated(&explored, at, (&aggregate.name, rule), &rule.name, false);
                    }
                }
                reports.verdict(vec![aggregate.name.clone()], &explored, invariants);
                let first = explored.found.nodes.iter().filter(|n| n.action.is_none());
                let starts: BTreeSet<Tags> = first.map(|n| n.state.tags.clone()).collect();
                let starts: Vec<Tags> = starts.into_iter().collect();
                let all: Vec<Tags> = states_reached(&explored.found.nodes).into_iter().collect();
                reports.below(&explored, &mut Vec::new(), (&starts, &all));
            }
        }
        verdicts.append(&mut reports.verdicts);
        lost.append(&mut reports.lost);
        // The rule of an entity may be broken in several lists.
        for one in reports.out {
            if !(found_broken.iter()).any(|b| (&b.of, &b.rule) == (&one.of, &one.rule)) {
                found_broken.push(one);
            }
        }
    }
    Checked {
        diagnostics: unreached(program, &verdicts, &lost),
        verdicts,
        broken: found_broken,
        lost: !lost.is_empty(),
    }
}

/// The states and actions that no run gets to (SPEC.md §7.9), and the
/// private actions nothing calls (§7.13.5). Of the lists of `lost`, not
/// every run is known.
fn unreached(program: &Program, verdicts: &[Verdict], lost: &BTreeSet<String>) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // Per declaration that owns a list, what was found of it everywhere.
    let mut lists: Vec<(Decl<'_>, Vec<BTreeSet<Tags>>)> = Vec::new();
    for verdict in verdicts {
        let mut of = decl(program, &verdict.path[0]);
        for field in &verdict.path[1..] {
            let (_, _, entity) = (of.lists.iter().find(|(f, ..)| f == field)).expect("a list");
            of = decl(program, &entity.name);
        }
        if verdict.path.len() == 1 {
            for (d, dim) in of.dims.iter().enumerate() {
                let (file, spans) = &of.bodies.states[d];
                for (s, state) in dim.states.iter().enumerate() {
                    if !verdict.states.iter().any(|tags| tags[d] == s) {
                        let message =
                            format!("state `{}` of `{}` is never reached", state.name, dim.name);
                        out.push(Diagnostic::new(
                            Code::UnreachableState,
                            file,
                            spans[s],
                            message,
                        ));
                    }
                }
            }
            for f in of.bodies.actions.iter().chain(&of.bodies.deletions) {
                if !verdict.live.contains(&f.name) {
                    let (path, span) = place(of.bodies, f);
                    let message = format!(
                        "action `{}.{}` is never enabled in a reachable state",
                        of.name, f.name
                    );
                    out.push(Diagnostic::new(Code::DeadAction, path, span, message));
                }
            }
        }
        match lists.iter_mut().find(|(d, _)| d.name == of.name) {
            Some((_, found)) => {
                for (all, more) in found.iter_mut().zip(&verdict.entities) {
                    all.extend(more.iter().cloned());
                }
            }
            None => lists.push((of, verdict.entities.clone())),
        }
    }
    for (of, found) in lists.iter().filter(|(of, _)| !lost.contains(of.name)) {
        for ((list, _, entity), found) in of.lists.iter().zip(found) {
            let states = &decl(program, &entity.name).bodies.states;
            for (d, dim) in entity.dims.iter().enumerate() {
                let (file, spans) = &states[d];
                for (s, state) in dim.states.iter().enumerate() {
                    if !found.iter().any(|tags| tags[d] == s) {
                        let message = format!(
                            "state `{}` of `{}` is never reached by an entity of `{}.{list}`",
                            state.name, dim.name, of.name
                        );
                        out.push(Diagnostic::new(
                            Code::UnreachableState,
                            file,
                            spans[s],
                            message,
                        ));
                    }
                }
            }
        }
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
