//! Differential test of the state model checker (PLAN.md E2): random Core
//! entities are checked by the Rust checker and, when `ENTIA_REF` names the
//! Lean reference program (`proofs/.lake/build/bin/entia-ref`), by the Lean
//! checker too; the results must be identical. `scripts/check.sh` sets
//! `ENTIA_REF`. Without it, only implementation-independent properties of
//! the Rust results are checked.

use entia_check::core::{Dimension, EntityDecl, Invariant, Program, State, TagExpr, Transition};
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
        let transitions = (0..self.below(8))
            .map(|_| {
                let dim = self.below(sizes.len());
                let guard = if self.below(2) == 0 {
                    TagExpr::Lit(true)
                } else {
                    self.expr(&sizes, 2)
                };
                Transition {
                    dim,
                    sources: self.states(sizes[dim]),
                    target: self.below(sizes[dim]),
                    guard,
                }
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
            transitions,
            invariants,
        }
    }
}

fn fire(e: &EntityDecl, state: &[usize], k: usize) -> Option<Vec<usize>> {
    let t = &e.transitions[k];
    t.enabled(state).then(|| {
        let mut next = state.to_vec();
        next[t.dim] = t.target;
        next
    })
}

/// Shortest distance from the initial state to a state violating `inv`,
/// by plain BFS (no paths, no ordering), or None.
fn shortest_violation(e: &EntityDecl, inv: &TagExpr) -> Option<usize> {
    let initial = vec![0; e.dims.len()];
    let mut seen = HashSet::from([initial.clone()]);
    let mut queue = VecDeque::from([(initial, 0)]);
    while let Some((state, distance)) = queue.pop_front() {
        if !inv.eval(&state) {
            return Some(distance);
        }
        for k in 0..e.transitions.len() {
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
            let mut state = vec![0; e.dims.len()];
            for &k in &v.path {
                state = fire(e, &state, k).expect("path takes enabled transitions");
            }
            assert!(!inv.expr.eval(&state), "path ends in a violation: {e:?}");
            assert_eq!(Some(v.path.len()), shortest, "path is shortest: {e:?}");
        }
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
    assert!(
        violations > 50 && dead > 50 && unreachable > 50,
        "{violations} {dead} {unreachable}"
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
