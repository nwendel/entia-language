//! The state model checker (SPEC.md §7.4–§7.9): breadth-first exploration of
//! each aggregate's abstract state space, invariant counterexamples, and the
//! unreachable-state and dead-transition warnings.
//!
//! The same algorithm is implemented in Lean (`proofs/Entia/Core/Check.lean`),
//! where it is proved complete and its counterexamples proved to be real
//! shortest paths. `entia --model-checker <cmd>` swaps this implementation for
//! an external one speaking the JSON protocol of SPEC.md §11.1, which is how
//! the conformance suite runs the Lean checker as a second implementation.

use crate::core::{AggregateDecl, Elaborated};
use crate::lower::{ListLayout, Lowered, MAX_EACH_CLASSES, Note, each_limits, lower};
use entia_diagnostics::{Code, Diagnostic, MoveStep, PathStep};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// A violated invariant: its index, the initial state the counterexample
/// starts in (an index into `Lowered::initials`), and the steps taken from
/// there, each as (action, variant): an index into `AggregateDecl::actions`
/// and the number of the step among that action's steps (SPEC.md §11.2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Violation {
    pub invariant: usize,
    pub start: usize,
    pub path: Vec<(usize, usize)>,
}

/// The model checker's verdict on one aggregate (SPEC.md §11.1).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct AggregateResult {
    /// Violated invariants, in declaration order.
    pub violations: Vec<Violation>,
    /// `(dimension, state)` pairs that occur in no reachable state.
    pub unreachable: Vec<(usize, usize)>,
    /// `(list, line dimension, state)`: line states that no line of the
    /// owned list is in, in any reachable state (SPEC.md §7.14.7).
    pub unreachable_entities: Vec<(usize, usize, usize)>,
    /// Actions (change or delete) enabled in no reachable state.
    pub dead: Vec<usize>,
    /// The states of the aggregate's own dimensions in the reachable
    /// states, one state per dimension, sorted and without repeats: what
    /// the proofs of the invariants that read data know of the aggregate
    /// before an action (SPEC.md §7.44.3).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reachable: Vec<Vec<usize>>,
}

/// How the BFS first reached a state.
#[derive(Clone, Copy)]
enum Parent {
    /// An initial state, by its index in `initials`.
    Start(usize),
    /// From a discovered state, by a step.
    Step(usize, usize),
}

/// Explores the reachable abstract states of the lowered aggregate
/// breadth-first from the initial states in order, trying the steps in
/// order (SPEC.md §7.8, §11.2).
pub fn check_aggregate(e: &AggregateDecl) -> AggregateResult {
    let lowered = lower(e);
    // Discovery order doubles as the BFS queue; `parent` records the first
    // path that reached each state.
    let mut states: Vec<Vec<usize>> = Vec::new();
    let mut parent: Vec<Parent> = Vec::new();
    let mut index: HashMap<Vec<usize>, usize> = HashMap::new();
    for (c, start) in lowered.initials.iter().enumerate() {
        if !index.contains_key(start) {
            index.insert(start.clone(), states.len());
            states.push(start.clone());
            parent.push(Parent::Start(c));
        }
    }
    let steps = &lowered.steps;
    let mut enabled_somewhere = vec![false; steps.len()];
    let mut next = 0;
    while next < states.len() {
        for (k, step) in steps.iter().enumerate() {
            if !step.enabled(&states[next]) {
                continue;
            }
            enabled_somewhere[k] = true;
            if step.delete {
                continue;
            }
            let successor = step.fire(&states[next]);
            if !index.contains_key(&successor) {
                index.insert(successor.clone(), states.len());
                states.push(successor);
                parent.push(Parent::Step(next, k));
            }
        }
        next += 1;
    }
    let path_to = |mut i: usize| {
        let mut path = Vec::new();
        loop {
            match parent[i] {
                Parent::Step(p, k) => {
                    path.push((steps[k].origin, steps[k].variant));
                    i = p;
                }
                Parent::Start(c) => {
                    path.reverse();
                    return (c, path);
                }
            }
        }
    };
    let violations = lowered
        .invariants
        .iter()
        .enumerate()
        .filter_map(|(i, inv)| {
            states.iter().position(|s| !inv.eval(s)).map(|found| {
                let (start, path) = path_to(found);
                Violation {
                    invariant: i,
                    start,
                    path,
                }
            })
        })
        .collect();
    let unreachable = e
        .dims
        .iter()
        .enumerate()
        .flat_map(|(i, d)| (0..d.states.len()).map(move |j| (i, j)))
        .filter(|&(i, j)| !states.iter().any(|s| s[i] == j))
        .collect();
    let mut unreachable_entities = Vec::new();
    for (l, list) in lowered.layout.lists.iter().enumerate() {
        for (d, &size) in list.sizes.iter().enumerate() {
            for j in 0..size {
                let reached = states.iter().any(|s| {
                    (0..list.tags).any(|t| list.digit(t, d) == j && s[list.base + t] != 0)
                });
                if !reached {
                    unreachable_entities.push((l, d, j));
                }
            }
        }
    }
    let dead = (0..e.actions.len())
        .filter(|&k| !e.actions[k].private)
        .filter(|&k| {
            !steps
                .iter()
                .zip(&enabled_somewhere)
                .any(|(step, enabled)| step.origin == k && *enabled)
        })
        .collect();
    let mut reachable: Vec<Vec<usize>> =
        states.iter().map(|s| s[..e.dims.len()].to_vec()).collect();
    reachable.sort();
    reachable.dedup();
    if e.dims.is_empty() {
        reachable.clear();
    }
    AggregateResult {
        violations,
        unreachable,
        unreachable_entities,
        dead,
        reachable,
    }
}

/// `status is Picked`, or `a is X and b is Y` for several line dimensions.
fn tag_text(e: &AggregateDecl, l: usize, list: &ListLayout, tag: usize) -> String {
    let texts: Vec<String> = e.lists[l]
        .dims
        .iter()
        .enumerate()
        .map(|(d, dim)| format!("{} is {}", dim.name, dim.states[list.digit(tag, d)].name))
        .collect();
    texts.join(" and ")
}

/// The violating state as text (SPEC.md §7.8.1, §7.14.7).
fn state_text(e: &AggregateDecl, lowered: &Lowered, state: &[usize]) -> String {
    let mut shown: Vec<String> = e
        .dims
        .iter()
        .zip(state)
        .map(|(d, &s)| format!("{} is {}", d.name, d.states[s].name))
        .collect();
    for (l, list) in lowered.layout.lists.iter().enumerate() {
        let counts: Vec<String> = (0..list.tags)
            .filter(|&t| state[list.base + t] != 0)
            .map(|t| {
                let count = if state[list.base + t] == 1 {
                    "×1"
                } else {
                    "×2+"
                };
                format!("{} {count}", tag_text(e, l, list, t))
            })
            .collect();
        let counts = if counts.is_empty() {
            "none".to_string()
        } else {
            counts.join(", ")
        };
        shown.push(format!("{}: {counts}", e.lists[l].name));
    }
    if shown.is_empty() {
        "the initial state".to_string()
    } else {
        shown.join(", ")
    }
}

/// Turns the model checker's results into diagnostics. `results` holds one
/// entry per aggregate of `elaborated`, in order. Fails when a result refers to
/// something the aggregate does not have, or a path is not a run of enabled
/// steps (results may come from an external checker).
/// `for each` bodies whose lowering would be too large to check
/// (SPEC.md §7.14.10): `E0900` at the action, once per action of the
/// source. The model checker runs only without them.
pub fn limits(elaborated: &Elaborated) -> Vec<Diagnostic> {
    let aggregates = &elaborated.program.aggregates;
    let levels = &elaborated.program.levels;
    let mut out: Vec<Diagnostic> = Vec::new();
    let checked = aggregates
        .iter()
        .zip(&elaborated.sources)
        .chain(levels.iter().zip(&elaborated.level_sources));
    for (e, source) in checked {
        for (k, classes) in each_limits(e) {
            let Some((file, span)) = source.actions.get(k) else {
                continue;
            };
            if out.iter().any(|d| d.file == *file && d.span == *span) {
                continue;
            }
            let name = if source.level {
                e.actions[k].name.clone()
            } else {
                format!("{}.{}", e.name, e.actions[k].name)
            };
            out.push(
                Diagnostic::new(
                    Code::NotYetSupported,
                    file,
                    *span,
                    match classes {
                        Some(classes) => format!(
                            "a `for each` in `{name}` counts {classes} classes of entities (a \
                         tag of the loop's entity and where the body takes it; conditions on \
                         the entity's own lists or on its data give a tag several); more than \
                         {MAX_EACH_CLASSES} is not supported yet. Use fewer states, or fewer \
                         such conditions in one `for each`"
                        ),
                        None => format!(
                            "a `for each` in `{name}` reads more than {MAX_EACH_CLASSES} \
                             different conditions on the loop entity's own lists or on its \
                             data; that is not supported yet"
                        ),
                    },
                )
                .with_found(format!(
                    "more than {MAX_EACH_CLASSES} entity classes in for each"
                )),
            );
        }
    }
    out
}

pub fn diagnostics(
    elaborated: &Elaborated,
    results: &[AggregateResult],
) -> Result<Vec<Diagnostic>, String> {
    let aggregates = &elaborated.program.aggregates;
    let levels = &elaborated.program.levels;
    if results.len() != aggregates.len() + levels.len() {
        return Err(format!(
            "model checker returned {} results for {} aggregates and {} levels",
            results.len(),
            aggregates.len(),
            levels.len()
        ));
    }
    let mut out = Vec::new();
    // The levels of entities that own entities follow the aggregates
    // (SPEC.md §7.14.10).
    let checked = aggregates
        .iter()
        .zip(&elaborated.sources)
        .chain(levels.iter().zip(&elaborated.level_sources));
    for ((e, source), result) in checked.zip(results) {
        let level = source.level;
        // A level's actions are named by the aggregate action they come from.
        let shown = |name: &str| {
            if level {
                name.to_string()
            } else {
                format!("{}.{name}", e.name)
            }
        };
        let bad = |what: &str| format!("model checker result for `{}`: {what}", e.name);
        let lowered = lower(e);
        let layout = &lowered.layout;
        let steps: HashMap<(usize, usize), &crate::lower::Step> = lowered
            .steps
            .iter()
            .map(|s| ((s.origin, s.variant), s))
            .collect();
        let via = |via: &[usize]| -> Vec<String> {
            via.iter().map(|&i| shown(&e.actions[i].name)).collect()
        };
        let has_lines = |state: &[usize]| state[layout.dims..].iter().any(|&count| count != 0);
        for v in &result.violations {
            let inv = e
                .invariants
                .get(v.invariant)
                .ok_or_else(|| bad("invariant out of range"))?;
            let mut state = lowered
                .initials
                .get(v.start)
                .ok_or_else(|| bad("start out of range"))?
                .clone();
            if lowered.initials[..v.start].contains(&state) {
                return Err(bad(
                    "start is not the first `new` action with that start state",
                ));
            }
            let mut approximate = level || has_lines(&state);
            let mut path = Vec::new();
            // Each `new` action has one initial state per combination of
            // counts of the owned lists.
            let per_create = 3usize.pow(layout.lists.len() as u32);
            if let Some(create) = e.creates.get(v.start / per_create) {
                let mut moves: Vec<MoveStep> = e
                    .dims
                    .iter()
                    .zip(&create.start)
                    .map(|(d, &s)| MoveStep {
                        dimension: Some(d.name.clone()),
                        to: Some(d.states[s].name.clone()),
                        ..MoveStep::default()
                    })
                    .collect();
                for (l, list) in layout.lists.iter().enumerate() {
                    let count = if list.tags > 0 { state[list.base] } else { 0 };
                    moves.push(MoveStep {
                        list: Some(e.lists[l].name.clone()),
                        entities: Some(["none", "one", "many"][count.min(2)].to_string()),
                        ..MoveStep::default()
                    });
                }
                path.push(PathStep {
                    action: format!("{}.{}", e.name, create.name),
                    moves,
                });
            }
            for &(k, j) in &v.path {
                let a = e.actions.get(k).ok_or_else(|| bad("action out of range"))?;
                if a.private {
                    return Err(bad("counterexample takes a private action"));
                }
                let step = steps.get(&(k, j)).ok_or_else(|| bad("step out of range"))?;
                if step.delete || !step.enabled(&state) {
                    return Err(bad("counterexample takes a disabled or delete action"));
                }
                let moves = step
                    .notes
                    .iter()
                    .map(|note| match note {
                        Note::Move {
                            dim,
                            target,
                            via: by,
                        } => {
                            let d = &e.dims[*dim];
                            MoveStep {
                                dimension: Some(d.name.clone()),
                                from: Some(d.states[state[*dim]].name.clone()),
                                to: Some(d.states[*target].name.clone()),
                                via: via(by),
                                ..MoveStep::default()
                            }
                        }
                        Note::Line {
                            list,
                            dim,
                            from,
                            to,
                            each,
                            via: by,
                        } => {
                            let d = &e.lists[*list].dims[*dim];
                            let from: Vec<&str> =
                                from.iter().map(|&s| d.states[s].name.as_str()).collect();
                            MoveStep {
                                list: Some(e.lists[*list].name.clone()),
                                dimension: Some(d.name.clone()),
                                from: Some(from.join(" or ")),
                                to: Some(d.states[*to].name.clone()),
                                entities: Some(if *each { "each" } else { "one" }.to_string()),
                                via: via(by),
                                ..MoveStep::default()
                            }
                        }
                        Note::Append { list, via: by } => MoveStep {
                            list: Some(e.lists[*list].name.clone()),
                            to: Some(tag_text(e, *list, &layout.lists[*list], 0)),
                            entities: Some("one".to_string()),
                            edit: Some("append".to_string()),
                            via: via(by),
                            ..MoveStep::default()
                        },
                        Note::Remove { list, tag, via: by } => MoveStep {
                            list: Some(e.lists[*list].name.clone()),
                            from: Some(tag_text(e, *list, &layout.lists[*list], *tag)),
                            entities: Some("one".to_string()),
                            edit: Some("remove".to_string()),
                            via: via(by),
                            ..MoveStep::default()
                        },
                    })
                    .collect();
                path.push(PathStep {
                    action: shown(&a.name),
                    moves,
                });
                state = step.fire(&state);
                approximate |= has_lines(&state);
            }
            if lowered.invariants[v.invariant].eval(&state) {
                return Err(bad(
                    "counterexample ends in a state where the invariant holds",
                ));
            }
            let how = match (v.path.len(), e.creates.get(v.start / per_create)) {
                (0, None) => "already in the initial state".to_string(),
                (0, Some(c)) => format!("right after `{}.{}`", e.name, c.name),
                (n, _) => format!("after {n} action(s)"),
            };
            let message = if level {
                format!(
                    "invariant `{}` of `{}` may be violated {how}",
                    inv.name, e.name
                )
            } else {
                format!("invariant `{}` is violated {how}", inv.name)
            };
            out.push(
                Diagnostic::new(
                    Code::InvariantViolated,
                    &source.invariants[v.invariant].0,
                    source.invariants[v.invariant].1,
                    message,
                )
                .with_expected("holds in every reachable state")
                .with_found(state_text(e, &lowered, &state))
                .with_path(path)
                .approximate(approximate),
            );
        }
        // A level's own dimensions are reported on its owner.
        for &(i, j) in result.unreachable.iter().filter(|_| !level) {
            let (file, span) = source
                .states
                .get(i)
                .and_then(|(file, s)| Some((file, s.get(j)?)))
                .ok_or_else(|| bad("state out of range"))?;
            out.push(Diagnostic::new(
                Code::UnreachableState,
                file,
                *span,
                format!(
                    "state `{}` of `{}` is never reached",
                    e.dims[i].states[j].name, e.dims[i].name
                ),
            ));
        }
        for &(l, d, j) in &result.unreachable_entities {
            let (file, span) = source
                .line_states
                .get(l)
                .and_then(|dims| dims.get(d))
                .and_then(|(file, s)| Some((file, s.get(j)?)))
                .ok_or_else(|| bad("line state out of range"))?;
            let dim = &e.lists[l].dims[d];
            out.push(Diagnostic::new(
                Code::UnreachableState,
                file,
                *span,
                format!(
                    "state `{}` of `{}` is never reached by an entity of `{}.{}`",
                    dim.states[j].name, dim.name, e.name, e.lists[l].name
                ),
            ));
        }
        for &k in result.dead.iter().filter(|_| !level) {
            let (file, span) = source
                .actions
                .get(k)
                .ok_or_else(|| bad("action out of range"))?;
            // An action with conditions on data is several for the checker
            // (SPEC.md §7.12.11): dead when every one of them is, reported
            // once.
            let same: Vec<usize> = (0..e.actions.len())
                .filter(|&j| e.actions[j].name == e.actions[k].name)
                .collect();
            if same.iter().any(|j| !result.dead.contains(j)) || same[0] != k {
                continue;
            }
            if e.actions[k].private {
                return Err(bad("a private action is reported as dead"));
            }
            out.push(Diagnostic::new(
                Code::DeadAction,
                file,
                *span,
                format!(
                    "action `{}.{}` is never enabled in a reachable state",
                    e.name, e.actions[k].name
                ),
            ));
        }
        // §7.13.5: a private action no public action's expansion includes.
        for (k, a) in e.actions.iter().enumerate() {
            if a.private && !e.used(k) {
                let (file, span) = &source.actions[k];
                out.push(Diagnostic::new(
                    Code::UnusedPrivateAction,
                    file,
                    *span,
                    format!(
                        "private action `{}.{}` is never called by a public action",
                        e.name, a.name
                    ),
                ));
            }
        }
    }
    Ok(out)
}
