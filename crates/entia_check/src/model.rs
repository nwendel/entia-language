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
use entia_diagnostics::{Code, Diagnostic, PathStep};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// A violated invariant: its index and the counterexample as transition
/// indices, from the initial state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Violation {
    pub invariant: usize,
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
    /// Transitions enabled in no reachable state.
    pub dead: Vec<usize>,
}

/// Explores the reachable abstract states breadth-first, trying transitions
/// in declaration order (SPEC.md §7.8).
pub fn check_entity(e: &EntityDecl) -> EntityResult {
    let initial = vec![0usize; e.dims.len()];
    // Discovery order doubles as the BFS queue; `parent` records the first
    // path that reached each state.
    let mut states: Vec<Vec<usize>> = vec![initial.clone()];
    let mut parent: Vec<Option<(usize, usize)>> = vec![None];
    let mut index: HashMap<Vec<usize>, usize> = HashMap::from([(initial, 0)]);
    let mut enabled_somewhere = vec![false; e.transitions.len()];
    let mut next = 0;
    while next < states.len() {
        for (k, t) in e.transitions.iter().enumerate() {
            if !t.enabled(&states[next]) {
                continue;
            }
            enabled_somewhere[k] = true;
            let mut successor = states[next].clone();
            successor[t.dim] = t.target;
            if !index.contains_key(&successor) {
                index.insert(successor.clone(), states.len());
                states.push(successor);
                parent.push(Some((next, k)));
            }
        }
        next += 1;
    }
    let path_to = |mut i: usize| {
        let mut path = Vec::new();
        while let Some((p, k)) = parent[i] {
            path.push(k);
            i = p;
        }
        path.reverse();
        path
    };
    let violations = e
        .invariants
        .iter()
        .enumerate()
        .filter_map(|(i, inv)| {
            states
                .iter()
                .position(|s| !inv.expr.eval(s))
                .map(|found| Violation {
                    invariant: i,
                    path: path_to(found),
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
    let dead = (0..e.transitions.len())
        .filter(|&k| !enabled_somewhere[k])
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
/// transitions (results may come from an external checker).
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
        for v in &result.violations {
            let inv = e
                .invariants
                .get(v.invariant)
                .ok_or_else(|| bad("invariant out of range"))?;
            let mut state = vec![0usize; e.dims.len()];
            let mut steps = Vec::new();
            for &k in &v.path {
                let t = e
                    .transitions
                    .get(k)
                    .ok_or_else(|| bad("transition out of range"))?;
                if !t.enabled(&state) {
                    return Err(bad("counterexample takes a disabled transition"));
                }
                let dim = &e.dims[t.dim];
                steps.push(PathStep {
                    dimension: dim.name.clone(),
                    from: dim.states[state[t.dim]].name.clone(),
                    to: dim.states[t.target].name.clone(),
                });
                state[t.dim] = t.target;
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
            let how = if steps.is_empty() {
                "already in the initial state".to_string()
            } else {
                format!("after {} transition(s)", steps.len())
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
                .with_path(steps),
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
            let span = source
                .transitions
                .get(k)
                .ok_or_else(|| bad("transition out of range"))?;
            let t = &e.transitions[k];
            let dim = &e.dims[t.dim];
            let sources: Vec<&str> = t
                .sources
                .iter()
                .map(|&s| dim.states[s].name.as_str())
                .collect();
            out.push(Diagnostic::new(
                Code::DeadTransition,
                &source.file,
                *span,
                format!(
                    "transition `{}: {} -> {}` is never enabled in a reachable state",
                    dim.name,
                    sources.join(" | "),
                    dim.states[t.target].name
                ),
            ));
        }
    }
    Ok(out)
}
