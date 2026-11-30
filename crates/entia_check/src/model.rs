//! The state model checker (SPEC.md §7.4–§7.9): breadth-first exploration of
//! each entity's abstract state space, invariant counterexamples, and the
//! unreachable-state and dead-transition warnings.
//!
//! The same algorithm is implemented in Lean (`proofs/Entia/Core/Check.lean`),
//! where it is proved complete and its counterexamples proved to be real
//! shortest paths. `entia --model-checker <cmd>` swaps this implementation for
//! an external one speaking the JSON protocol of SPEC.md §11.1, which is how
//! the conformance suite runs the Lean checker as a second implementation.

use crate::core::{Elaborated, EntityDecl};
use entia_diagnostics::{Code, Diagnostic, MoveStep, PathStep};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// A violated invariant: its index, the initial state the counterexample
/// starts in (an index into `EntityDecl::initials`), and the change actions
/// taken from there (indices into `EntityDecl::actions`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Violation {
    pub invariant: usize,
    pub start: usize,
    pub path: Vec<usize>,
}

/// The model checker's verdict on one entity (SPEC.md §11.1).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EntityResult {
    /// Violated invariants, in declaration order.
    pub violations: Vec<Violation>,
    /// `(dimension, state)` pairs that occur in no reachable state.
    pub unreachable: Vec<(usize, usize)>,
    /// Actions (change or delete) enabled in no reachable state.
    pub dead: Vec<usize>,
}

/// How the BFS first reached a state.
#[derive(Clone, Copy)]
enum Parent {
    /// An initial state, by its index in `initials`.
    Start(usize),
    /// From a discovered state, by a change action.
    Step(usize, usize),
}

/// Explores the reachable abstract states breadth-first from the initial
/// states in order, trying change actions in action order (SPEC.md §7.8).
pub fn check_entity(e: &EntityDecl) -> EntityResult {
    // Discovery order doubles as the BFS queue; `parent` records the first
    // path that reached each state.
    let mut states: Vec<Vec<usize>> = Vec::new();
    let mut parent: Vec<Parent> = Vec::new();
    let mut index: HashMap<Vec<usize>, usize> = HashMap::new();
    for (c, start) in e.initials().into_iter().enumerate() {
        if !index.contains_key(&start) {
            index.insert(start.clone(), states.len());
            states.push(start);
            parent.push(Parent::Start(c));
        }
    }
    // The steps: the expansions of the public actions (§7.13.5), each with
    // its index in `e.actions`.
    let steps = e.flattened();
    let mut enabled_somewhere = vec![false; steps.len()];
    let mut next = 0;
    while next < states.len() {
        for (k, (_, a)) in steps.iter().enumerate() {
            if !a.enabled(&states[next]) {
                continue;
            }
            enabled_somewhere[k] = true;
            if a.delete {
                continue;
            }
            let successor = a.fire(&states[next]);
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
                    path.push(steps[k].0);
                    i = p;
                }
                Parent::Start(c) => {
                    path.reverse();
                    return (c, path);
                }
            }
        }
    };
    let violations = e
        .invariants
        .iter()
        .enumerate()
        .filter_map(|(i, inv)| {
            states.iter().position(|s| !inv.expr.eval(s)).map(|found| {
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
    let dead = (0..steps.len())
        .filter(|&k| !enabled_somewhere[k])
        .map(|k| steps[k].0)
        .collect();
    EntityResult {
        violations,
        unreachable,
        dead,
    }
}

/// Turns the model checker's results into diagnostics. `results` holds one
/// entry per entity of `elaborated`, in order. Fails when a result refers to
/// something the entity does not have, or a path is not a run of enabled
/// change actions (results may come from an external checker).
pub fn diagnostics(
    elaborated: &Elaborated,
    results: &[EntityResult],
) -> Result<Vec<Diagnostic>, String> {
    let entities = &elaborated.program.entities;
    if results.len() != entities.len() {
        return Err(format!(
            "model checker returned {} results for {} entities",
            results.len(),
            entities.len()
        ));
    }
    let mut out = Vec::new();
    for ((e, source), result) in entities.iter().zip(&elaborated.sources).zip(results) {
        let bad = |what: &str| format!("model checker result for `{}`: {what}", e.name);
        let initials = e.initials();
        let steps: HashMap<usize, crate::core::Action> = e.flattened().into_iter().collect();
        for v in &result.violations {
            let inv = e
                .invariants
                .get(v.invariant)
                .ok_or_else(|| bad("invariant out of range"))?;
            let mut state = initials
                .get(v.start)
                .ok_or_else(|| bad("start out of range"))?
                .clone();
            if initials[..v.start].contains(&state) {
                return Err(bad(
                    "start is not the first `new` action with that start state",
                ));
            }
            let mut path = Vec::new();
            if let Some(create) = e.creates.get(v.start) {
                path.push(PathStep {
                    action: format!("{}.{}", e.name, create.name),
                    moves: e
                        .dims
                        .iter()
                        .zip(&create.start)
                        .map(|(d, &s)| MoveStep {
                            dimension: d.name.clone(),
                            from: None,
                            to: d.states[s].name.clone(),
                            via: Vec::new(),
                        })
                        .collect(),
                });
            }
            for &k in &v.path {
                if k >= e.actions.len() {
                    return Err(bad("action out of range"));
                }
                let a = steps
                    .get(&k)
                    .ok_or_else(|| bad("counterexample takes a private action"))?;
                if a.delete || !a.enabled(&state) {
                    return Err(bad("counterexample takes a disabled or delete action"));
                }
                path.push(PathStep {
                    action: format!("{}.{}", e.name, a.name),
                    moves: source.expansions[k]
                        .iter()
                        .map(|(m, via)| {
                            let dim = &e.dims[m.dim];
                            MoveStep {
                                dimension: dim.name.clone(),
                                from: Some(dim.states[state[m.dim]].name.clone()),
                                to: dim.states[m.target].name.clone(),
                                via: via.clone(),
                            }
                        })
                        .collect(),
                });
                state = a.fire(&state);
            }
            if inv.expr.eval(&state) {
                return Err(bad(
                    "counterexample ends in a state where the invariant holds",
                ));
            }
            let shown: Vec<String> = e
                .dims
                .iter()
                .zip(&state)
                .map(|(d, &s)| format!("{} is {}", d.name, d.states[s].name))
                .collect();
            let shown = if shown.is_empty() {
                "the initial state".to_string()
            } else {
                shown.join(", ")
            };
            let how = match (v.path.len(), e.creates.get(v.start)) {
                (0, None) => "already in the initial state".to_string(),
                (0, Some(c)) => format!("right after `{}.{}`", e.name, c.name),
                (n, _) => format!("after {n} action(s)"),
            };
            out.push(
                Diagnostic::new(
                    Code::InvariantViolated,
                    &source.file,
                    source.invariants[v.invariant],
                    format!("invariant `{}` is violated {how}", inv.name),
                )
                .with_expected("holds in every reachable state")
                .with_found(shown)
                .with_path(path),
            );
        }
        for &(i, j) in &result.unreachable {
            let span = source
                .states
                .get(i)
                .and_then(|s| s.get(j))
                .ok_or_else(|| bad("state out of range"))?;
            out.push(Diagnostic::new(
                Code::UnreachableState,
                &source.file,
                *span,
                format!(
                    "state `{}` of `{}` is never reached",
                    e.dims[i].states[j].name, e.dims[i].name
                ),
            ));
        }
        for &k in &result.dead {
            let (file, span) = source
                .actions
                .get(k)
                .ok_or_else(|| bad("action out of range"))?;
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
