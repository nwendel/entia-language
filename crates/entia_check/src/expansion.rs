//! What an aggregate's actions call (SPEC.md §7.13.4): the calls of private
//! actions must have no cycle (`E0231`).

use crate::{Checker, strongly_connected};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{Action, Name, Statement, ValueExprKind};
use std::collections::{HashMap, VecDeque};

/// The calls a block makes as statements, at any depth, in order.
fn calls<'a>(block: &'a [Statement], out: &mut Vec<(&'a Name, Span)>) {
    for statement in block {
        match statement {
            Statement::Do(call) => {
                // A private action is called on `self` (SPEC.md §7.13.3).
                if let ValueExprKind::FieldCall { of, field, .. } = &call.ungrouped().kind
                    && of.is_own()
                {
                    out.push((field, call.span));
                }
            }
            Statement::If {
                then, otherwise, ..
            } => {
                calls(then, out);
                calls(otherwise.as_deref().unwrap_or_default(), out);
            }
            Statement::For { body, .. }
            | Statement::ForList { body, .. }
            | Statement::Repeat { body, .. } => calls(body, out),
            Statement::When { arms, .. } => arms.iter().for_each(|a| calls(&a.body, out)),
            _ => {}
        }
    }
}

impl<'a> Checker<'a> {
    /// The private actions, each after those it calls. The ones in a cycle
    /// are reported and are `unsound`.
    pub(crate) fn callees_first(&mut self) -> Vec<(&'a str, &'a Action)> {
        let actions: Vec<(&'a str, &'a Action)> = (self.actions.iter().copied())
            .filter(|(_, a)| a.is_private_action())
            .collect();
        let index: HashMap<(&str, &str), usize> = (actions.iter().enumerate())
            .map(|(i, (_, a))| ((a.aggregate.text.as_str(), a.name.text.as_str()), i))
            .collect();
        // Per action, per call: the private action it names, and where.
        let callees: Vec<Vec<(Option<usize>, Span)>> = (actions.iter())
            .map(|(_, a)| {
                let mut out = Vec::new();
                calls(&a.body, &mut out);
                out.into_iter()
                    .map(|(name, span)| {
                        let key = (a.aggregate.text.as_str(), name.text.as_str());
                        (index.get(&key).copied(), span)
                    })
                    .collect()
            })
            .collect();
        let edges: Vec<Vec<usize>> = (callees.iter())
            .map(|calls| calls.iter().filter_map(|(callee, _)| *callee).collect())
            .collect();
        // A component comes after those it calls.
        let components = strongly_connected(&edges);
        let mut cycles: Vec<Vec<usize>> = (components.iter())
            .filter(|c| c.len() > 1 || edges[c[0]].contains(&c[0]))
            .cloned()
            .collect();
        for cycle in &mut cycles {
            cycle.sort_unstable();
        }
        cycles.sort();
        for component in &cycles {
            self.unsound.extend(component.iter().map(|&i| actions[i].0));
            let cycle = shortest_cycle(component[0], component, &callees);
            let names: Vec<String> = (cycle.iter().chain(&cycle[..1]))
                .map(|&(i, _)| format!("`{}`", actions[i].1.name.text))
                .collect();
            let mut diagnostic = Diagnostic::new(
                Code::RecursiveAction,
                actions[cycle[0].0].0,
                cycle[0].1,
                format!(
                    "private actions must not call each other in a cycle: {}",
                    names.join(" -> ")
                ),
            );
            for &(i, span) in &cycle[1..] {
                diagnostic =
                    diagnostic.with_related(actions[i].0, span, "the cycle continues here");
            }
            self.report(diagnostic);
        }
        components
            .into_iter()
            .flatten()
            .map(|i| actions[i])
            .collect()
    }
}

/// A shortest cycle through `first` inside its component: the actions with
/// the places of their calls, starting with a call of `first`; calls are
/// tried in body order.
fn shortest_cycle(
    first: usize,
    component: &[usize],
    callees: &[Vec<(Option<usize>, Span)>],
) -> Vec<(usize, Span)> {
    let mut parent: HashMap<usize, (usize, Span)> = HashMap::new();
    let mut queue = VecDeque::from([first]);
    while let Some(i) = queue.pop_front() {
        for (callee, span) in &callees[i] {
            let Some(j) = *callee else { continue };
            if j == first {
                let mut cycle = vec![(i, *span)];
                let mut at = i;
                while at != first {
                    let step = parent[&at];
                    cycle.push(step);
                    at = step.0;
                }
                cycle.reverse();
                return cycle;
            }
            if component.contains(&j) && !parent.contains_key(&j) {
                parent.insert(j, (i, *span));
                queue.push_back(j);
            }
        }
    }
    unreachable!("a component with a cycle has a cycle through each member")
}
