//! Differential test of the state model checker (PLAN.md E2, actions since
//! E3, private actions and calls since E4): random Core entities, with
//! multi-dimension moves, delete actions, several start states, private
//! actions and acyclic calls, are checked by the Rust checker and, when `ENTIA_REF` names the
//! Lean reference program (`proofs/.lake/build/bin/entia-ref`), by the Lean
//! checker too; the results must be identical. `scripts/check.sh` sets
//! `ENTIA_REF`. Without it, only implementation-independent properties of
//! the Rust results are checked.

use entia_check::core::{
    Action, Create, Dimension, EntityDecl, Invariant, Move, Program, State, TagExpr,
};
use entia_check::model::{EntityResult, check_entity};
use std::collections::{HashSet, VecDeque};
use std::io::Write;
use std::process::{Command, Stdio};

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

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

    fn expr(&mut self, sizes: &[usize], depth: usize) -> TagExpr {
        let choice = if depth == 0 { 0 } else { self.below(6) };
        match choice {
            0 | 1 => {
                let d = self.below(sizes.len());
                TagExpr::Is(d, self.states(sizes[d]))
            }
            2 => TagExpr::Not(Box::new(self.expr(sizes, depth - 1))),
            3 => TagExpr::And(
                Box::new(self.expr(sizes, depth - 1)),
                Box::new(self.expr(sizes, depth - 1)),
            ),
            4 => TagExpr::Or(
                Box::new(self.expr(sizes, depth - 1)),
                Box::new(self.expr(sizes, depth - 1)),
            ),
            _ => TagExpr::Lit(self.below(4) != 0),
        }
    }

    fn entity(&mut self, n: usize) -> EntityDecl {
        let sizes: Vec<usize> = (0..1 + self.below(3)).map(|_| 1 + self.below(4)).collect();
        let dims = sizes
            .iter()
            .enumerate()
            .map(|(i, &s)| Dimension {
                name: format!("d{i}"),
                states: (0..s)
                    .map(|j| State {
                        name: format!("S{j}"),
                        fields: vec![],
                    })
                    .collect(),
            })
            .collect();
        let mut actions: Vec<Action> = (0..self.below(8))
            .map(|k| {
                let guard = if self.below(2) == 0 {
                    TagExpr::Lit(true)
                } else {
                    self.expr(&sizes, 2)
                };
                let delete = self.below(6) == 0;
                // Distinct dimensions, mostly one, sometimes several or none.
                let count = if delete {
                    0
                } else {
                    [1, 1, 1, 2, 3, 0][self.below(6)].min(sizes.len())
                };
                let mut dims: Vec<usize> = (0..sizes.len()).collect();
                let mut moves = Vec::new();
                for _ in 0..count {
                    let dim = dims.remove(self.below(dims.len()));
                    moves.push(Move {
                        dim,
                        sources: self.states(sizes[dim]),
                        target: self.below(sizes[dim]),
                    });
                }
                Action {
                    name: format!("a{k}"),
                    delete,
                    private: !delete && self.below(3) == 0,
                    moves,
                    guard,
                    calls: Vec::new(),
                }
            })
            .collect();
        // Calls go to private actions later in the list (no cycles) whose
        // expansion moves other dimensions (E0222 holds for the expansion).
        let mut moved: Vec<Vec<usize>> = actions
            .iter()
            .map(|a| a.moves.iter().map(|m| m.dim).collect())
            .collect();
        for k in (0..actions.len()).rev() {
            if actions[k].delete {
                continue;
            }
            for callee in k + 1..actions.len() {
                if actions[callee].private
                    && self.below(3) != 0
                    && moved[callee].iter().all(|d| !moved[k].contains(d))
                {
                    actions[k].calls.push(callee);
                    let dims = moved[callee].clone();
                    moved[k].extend(dims);
                }
            }
        }
        let creates = (0..[0, 0, 1, 2, 3][self.below(5)])
            .map(|c| Create {
                name: format!("new{c}"),
                start: sizes.iter().map(|&s| self.below(s)).collect(),
            })
            .collect();
        let invariants = (0..self.below(4))
            .map(|i| Invariant {
                name: format!("inv{i}"),
                expr: self.expr(&sizes, 3),
            })
            .collect();
        EntityDecl {
            name: format!("E{n}"),
            fields: vec![],
            dims,
            creates,
            actions,
            invariants,
        }
    }
}

/// Action `k` and everything it calls, independently of
/// `EntityDecl::flattened` (SPEC.md §7.13.3).
fn expansion(e: &EntityDecl, k: usize, out: &mut Vec<usize>) {
    out.push(k);
    for &callee in &e.actions[k].calls {
        expansion(e, callee, out);
    }
}

/// Fires public change action `k` independently of `Action::fire`: every
/// guard and source of the expansion reads the state before the step.
fn fire(e: &EntityDecl, state: &[usize], k: usize) -> Option<Vec<usize>> {
    if e.actions[k].delete || e.actions[k].private {
        return None;
    }
    let mut parts = Vec::new();
    expansion(e, k, &mut parts);
    let enabled = parts.iter().all(|&p| {
        let a = &e.actions[p];
        a.moves.iter().all(|m| m.sources.contains(&state[m.dim])) && a.guard.eval(state)
    });
    enabled.then(|| {
        let mut next = state.to_vec();
        for &p in &parts {
            for m in &e.actions[p].moves {
                next[m.dim] = m.target;
            }
        }
        next
    })
}

fn initials(e: &EntityDecl) -> Vec<Vec<usize>> {
    if e.creates.is_empty() {
        vec![vec![0; e.dims.len()]]
    } else {
        e.creates.iter().map(|c| c.start.clone()).collect()
    }
}

/// Shortest distance from any initial state to a state violating `inv`,
/// by plain BFS (no paths, no ordering), or None.
fn shortest_violation(e: &EntityDecl, inv: &TagExpr) -> Option<usize> {
    let mut seen = HashSet::new();
    let mut queue = VecDeque::new();
    for start in initials(e) {
        if seen.insert(start.clone()) {
            queue.push_back((start, 0));
        }
    }
    while let Some((state, distance)) = queue.pop_front() {
        if !inv.eval(&state) {
            return Some(distance);
        }
        for k in 0..e.actions.len() {
            if let Some(next) = fire(e, &state, k)
                && seen.insert(next.clone())
            {
                queue.push_back((next, distance + 1));
            }
        }
    }
    None
}

/// Implementation-independent properties of one result.
fn check_properties(e: &EntityDecl, r: &EntityResult) {
    let reported: Vec<usize> = r.violations.iter().map(|v| v.invariant).collect();
    for (i, inv) in e.invariants.iter().enumerate() {
        let shortest = shortest_violation(e, &inv.expr);
        assert_eq!(reported.contains(&i), shortest.is_some(), "{e:?}");
        if let Some(v) = r.violations.iter().find(|v| v.invariant == i) {
            let mut state = initials(e)[v.start].clone();
            for &k in &v.path {
                state = fire(e, &state, k).expect("path takes enabled change actions");
            }
            assert!(!inv.expr.eval(&state), "path ends in a violation: {e:?}");
            assert_eq!(Some(v.path.len()), shortest, "path is shortest: {e:?}");
        }
    }
    for &k in &r.dead {
        assert!(
            !e.actions[k].private,
            "private actions are never dead: {e:?}"
        );
    }
    let mut sorted = reported.clone();
    sorted.sort();
    assert_eq!(reported, sorted, "violations in declaration order");
}

#[test]
fn rust_and_reference_checkers_agree() {
    let mut rng = Rng(0x00C0_FFEE_1234_5678);
    let entities: Vec<EntityDecl> = (0..400).map(|n| rng.entity(n)).collect();
    let rust: Vec<EntityResult> = entities.iter().map(check_entity).collect();
    for (e, r) in entities.iter().zip(&rust) {
        check_properties(e, r);
    }
    // Guard against a vacuous generator.
    let violations: usize = rust.iter().map(|r| r.violations.len()).sum();
    let dead: usize = rust.iter().map(|r| r.dead.len()).sum();
    let unreachable: usize = rust.iter().map(|r| r.unreachable.len()).sum();
    let calls: usize = entities
        .iter()
        .flat_map(|e| &e.actions)
        .map(|a| a.calls.len())
        .sum();
    assert!(
        violations > 50 && dead > 50 && unreachable > 50 && calls > 100,
        "{violations} {dead} {unreachable} {calls}"
    );
    let Ok(reference) = std::env::var("ENTIA_REF") else {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean reference");
        return;
    };
    let program = Program {
        values: vec![],
        entities: entities.clone(),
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
    let lean: Vec<EntityResult> = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(lean.len(), rust.len());
    for ((e, r), l) in entities.iter().zip(&rust).zip(&lean) {
        assert_eq!(r, l, "checkers disagree on {e:?}");
    }
}
