//! Expansions of change actions (SPEC.md §7.13.3–§7.13.4): the call graph
//! of an aggregate's actions must have no cycle (`E0231`), and the rules that
//! hold for one action hold for an action together with everything it
//! calls: a dimension moves at most once and a field is edited at most once
//! (`E0222`), and no guard mentions a dimension the step moves (`E0207`).

use crate::actions::{BUILT_IN_FAILURES, Raised, Shape, directory, in_directory};
use crate::{Checker, strongly_connected};
use entia_diagnostics::{Code, Diagnostic, Edit, Fix, Severity, Span};
use entia_syntax::ast::{Action, ActionKind, Stmt, StmtKind};
use std::collections::{BTreeMap, HashMap, VecDeque};

/// An action whose file checks passed (SPEC.md §7.12.9).
pub(crate) struct Checked<'a> {
    pub path: &'a str,
    pub action: &'a Action,
    /// Its header and body were checked without an error.
    pub sound: bool,
    /// The payload shape of every `fail` of its body (SPEC.md §7.15.2).
    pub raised: Raised,
}

/// What an expansion changes and reads, by name.
#[derive(Clone, Default)]
struct Expansion {
    dimensions: Vec<String>,
    fields: Vec<String>,
    /// The owned lists it changes.
    lists: Vec<String>,
    /// The dimensions its guards mention.
    guarded: Vec<String>,
    /// The failures it can raise, with the shape of the first `fail`.
    failures: Vec<(String, Shape)>,
}

/// A change or a `fail` an action's body writes, at any depth.
enum Written<'a> {
    Change {
        name: &'a str,
        span: Span,
        what: &'static str,
    },
    Call(usize),
    Fail {
        name: &'a str,
        span: Span,
    },
}

/// Everything a body writes, in body order. Calls are top-level members.
fn written<'a>(body: &'a [Stmt], calls: &mut usize, out: &mut Vec<Written<'a>>) {
    for stmt in body {
        let mut change = |name: &'a entia_syntax::ast::Name, what| {
            out.push(Written::Change {
                name: &name.text,
                span: name.span,
                what,
            });
        };
        match &stmt.kind {
            StmtKind::Move(m) => change(&m.dimension, "dimension"),
            StmtKind::Edit(e) => change(e.field(), "field"),
            StmtKind::Line { list, .. } => change(list, "owned list"),
            StmtKind::Each { .. } => {}
            StmtKind::Call(_) => {
                out.push(Written::Call(*calls));
                *calls += 1;
            }
            StmtKind::ForEach(each) => {
                change(&each.list, "owned list");
                written(&each.body, calls, out);
            }
            StmtKind::If(branch) => {
                written(&branch.then, calls, out);
                written(&branch.otherwise, calls, out);
            }
            StmtKind::Fail(fail) => out.push(Written::Fail {
                name: &fail.name.text,
                span: fail.name.span,
            }),
        }
    }
}

/// Where a change of the expansion was written.
#[derive(Clone, Copy)]
enum Origin {
    Own(Span),
    /// Brought in by the call with this index.
    Call(usize),
}

impl<'a> Checker<'a> {
    pub(crate) fn expansions(&mut self, checked: &[Checked<'a>]) {
        // One group per aggregate: its actions, in action order (§7.12.8).
        let mut groups: BTreeMap<String, Vec<&Checked<'a>>> = BTreeMap::new();
        for c in checked {
            let key = in_directory(directory(c.path), &c.action.aggregate.text);
            groups.entry(key).or_default().push(c);
        }
        for group in groups.values() {
            self.expand_group(group);
        }
    }

    fn errors(&self) -> usize {
        self.out
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count()
    }

    fn expand_group(&mut self, group: &[&Checked<'a>]) {
        let index: HashMap<&str, usize> = group
            .iter()
            .enumerate()
            .map(|(i, c)| (c.action.name.text.as_str(), i))
            .collect();
        // Per action, per call: the private change action it names.
        let callees: Vec<Vec<Option<usize>>> = group
            .iter()
            .map(|c| {
                c.action
                    .calls()
                    .iter()
                    .map(|call| {
                        index.get(call.name.text.as_str()).copied().filter(|&j| {
                            let callee = group[j].action;
                            callee.private.is_some()
                                && callee.kind == ActionKind::Change
                                && callee.params.len() == call.args.len()
                        })
                    })
                    .collect()
            })
            .collect();
        let edges: Vec<Vec<usize>> = callees
            .iter()
            .map(|calls| calls.iter().flatten().copied().collect())
            .collect();

        // §7.13.4: no cycles.
        let mut on_cycle = vec![false; group.len()];
        let mut components = strongly_connected(&edges);
        for component in &mut components {
            component.sort_unstable();
        }
        components.sort();
        for component in &components {
            let first = component[0];
            if component.len() == 1 && !edges[first].contains(&first) {
                continue;
            }
            for &i in component {
                on_cycle[i] = true;
            }
            let cycle = shortest_cycle(first, component, &callees);
            let names: Vec<String> = cycle
                .iter()
                .map(|&(i, _)| format!("`{}`", group[i].action.name.text))
                .collect();
            let (_, call) = cycle[0];
            let mut diagnostic = Diagnostic::new(
                Code::RecursiveAction,
                group[first].path,
                group[first].action.calls()[call].span,
                format!(
                    "private actions must not call each other in a cycle: {} -> `{}`",
                    names.join(" -> "),
                    group[first].action.name.text
                ),
            );
            for &(i, call) in &cycle[1..] {
                diagnostic = diagnostic.with_related(
                    group[i].path,
                    group[i].action.calls()[call].span,
                    "the cycle continues here",
                );
            }
            self.report(diagnostic);
        }

        // Expansions, callees first. `None`: not expanded, because the
        // action or something it calls has an error (§7.13.4, §7.13.6).
        let mut done: Vec<Option<Option<Expansion>>> = vec![None; group.len()];
        for i in 0..group.len() {
            self.expand(i, group, &callees, &on_cycle, &mut done);
        }
    }

    fn expand(
        &mut self,
        i: usize,
        group: &[&Checked<'a>],
        callees: &[Vec<Option<usize>>],
        on_cycle: &[bool],
        done: &mut Vec<Option<Option<Expansion>>>,
    ) -> Option<Expansion> {
        if let Some(known) = &done[i] {
            return known.clone();
        }
        if on_cycle[i] {
            done[i] = Some(None);
            return None;
        }
        let &Checked {
            path,
            action,
            sound,
            ref raised,
        } = group[i];
        let mut parts: Vec<Option<Expansion>> = Vec::new();
        for callee in &callees[i] {
            parts.push(match callee {
                Some(j) => self.expand(*j, group, callees, on_cycle, done),
                None => None,
            });
        }
        if !sound || parts.iter().any(Option::is_none) {
            done[i] = Some(None);
            return None;
        }
        let parts: Vec<Expansion> = parts.into_iter().flatten().collect();
        let before = self.errors();

        // A dimension moves at most once, a field is edited at most once.
        let mut expansion = Expansion::default();
        let mut dimensions: HashMap<&str, Origin> = HashMap::new();
        let mut fields: HashMap<&str, Origin> = HashMap::new();
        let mut all = Vec::new();
        written(&action.body, &mut 0, &mut all);
        let calls = action.calls();
        // The first `fail` of every failure, and where it was written.
        let mut failures: Vec<(&str, Origin)> = Vec::new();
        for member in &all {
            let (changes, origin): (Vec<(&str, &str)>, Origin) = match *member {
                Written::Change { name, span, what } => (vec![(name, what)], Origin::Own(span)),
                Written::Call(c) => (
                    parts[c]
                        .dimensions
                        .iter()
                        .map(|d| (d.as_str(), "dimension"))
                        .chain(parts[c].fields.iter().map(|f| (f.as_str(), "field")))
                        .chain(parts[c].lists.iter().map(|l| (l.as_str(), "owned list")))
                        .collect(),
                    Origin::Call(c),
                ),
                Written::Fail { .. } => (Vec::new(), Origin::Call(0)),
            };
            // §7.15.2–§7.15.3: one shape per failure, and every failure listed.
            let raises: Vec<(&str, &Shape, Origin)> = match *member {
                Written::Fail { name, span } => raised
                    .get(&span.start)
                    .map(|shape| (name, shape, Origin::Own(span)))
                    .into_iter()
                    .collect(),
                Written::Call(c) => parts[c]
                    .failures
                    .iter()
                    .map(|(name, shape)| (name.as_str(), shape, Origin::Call(c)))
                    .collect(),
                Written::Change { .. } => Vec::new(),
            };
            for (name, shape, origin) in raises {
                let at = match origin {
                    Origin::Own(span) => span,
                    Origin::Call(c) => calls[c].span,
                };
                let known = expansion.failures.iter().position(|(n, _)| n == name);
                match known {
                    None => {
                        expansion.failures.push((name.to_string(), shape.clone()));
                        failures.push((name, origin));
                    }
                    Some(k) => {
                        let (first, first_origin) = (&expansion.failures[k].1, failures[k].1);
                        if let (Some(a), Some(b)) = (first, shape)
                            && a != b
                        {
                            let text = |fields: &[(String, String)]| {
                                let fields: Vec<String> =
                                    fields.iter().map(|(f, t)| format!("{f}: {t}")).collect();
                                format!("{{ {} }}", fields.join(", "))
                            };
                            let first_at = match first_origin {
                                Origin::Own(span) => span,
                                Origin::Call(c) => calls[c].span,
                            };
                            self.report(
                                Diagnostic::new(
                                    Code::FailureShapeMismatch,
                                    path,
                                    at,
                                    format!(
                                        "every `fail {name}` of one action has the same \
                                         payload; this one differs from the first"
                                    ),
                                )
                                .with_expected(text(a))
                                .with_found(text(b))
                                .with_related(
                                    path,
                                    first_at,
                                    "the first",
                                ),
                            );
                        }
                        if first.is_none() {
                            expansion.failures[k].1 = shape.clone();
                        }
                    }
                }
                let listed = action.fails.iter().any(|f| f.text == name);
                // One report per `fail`, and per call the first time.
                let again = known.is_some() && matches!(origin, Origin::Call(_));
                if !listed && !again && !BUILT_IN_FAILURES.contains(&name) {
                    let (edit_at, text) = match action.fails.last() {
                        Some(last) => (last.span.end, format!(" | {name}")),
                        None => (action.params_end, format!(" fails {name}")),
                    };
                    let message = match origin {
                        Origin::Own(_) => format!(
                            "`{}` raises `{name}` but does not list it after `fails`",
                            action.name.text
                        ),
                        Origin::Call(c) => format!(
                            "the called `{}` can fail with `{name}`, which `{}` does not \
                             list after `fails`",
                            calls[c].name.text, action.name.text
                        ),
                    };
                    self.report(
                        Diagnostic::new(Code::UndeclaredFailure, path, at, message)
                            .with_found(name.to_string())
                            .with_fix(Some(Fix {
                                title: format!("add `{name}` to the failures of the action"),
                                edits: vec![Edit {
                                    span: Span {
                                        start: edit_at,
                                        end: edit_at,
                                    },
                                    text,
                                }],
                                files: Vec::new(),
                            })),
                    );
                }
            }
            for (name, what) in changes {
                let is_dimension = what == "dimension";
                let seen = if is_dimension {
                    &mut dimensions
                } else {
                    &mut fields
                };
                let Some(&first) = seen.get(name) else {
                    seen.insert(name, origin);
                    match what {
                        "dimension" => expansion.dimensions.push(name.to_string()),
                        "field" => expansion.fields.push(name.to_string()),
                        _ => expansion.lists.push(name.to_string()),
                    }
                    continue;
                };
                // Two changes the action wrote itself are reported by §7.12.3.
                if let (Origin::Own(_), Origin::Own(_)) = (first, origin) {
                    continue;
                }
                let callee = |c: usize| action.calls()[c].name.text.as_str();
                let (at, message) = match origin {
                    Origin::Own(span) => (
                        span,
                        format!(
                            "{what} `{name}` is changed twice in one step: here and by the call of `{}`",
                            match first {
                                Origin::Call(c) => callee(c),
                                Origin::Own(_) => unreachable!(),
                            }
                        ),
                    ),
                    Origin::Call(c) => (
                        action.calls()[c].span,
                        format!(
                            "{what} `{name}` is changed twice in one step: `{}` changes it too",
                            callee(c)
                        ),
                    ),
                };
                let (first_at, first_message) = match first {
                    Origin::Own(span) => (span, "first changed here".to_string()),
                    Origin::Call(c) => (
                        action.calls()[c].span,
                        format!("first changed by this call of `{}`", callee(c)),
                    ),
                };
                self.report(
                    Diagnostic::new(Code::ConflictingChange, path, at, message)
                        .with_found(name.to_string())
                        .with_related(path, first_at, first_message),
                );
            }
        }

        // No guard of the expansion mentions a dimension the expansion moves.
        // The action's own guard against its own moves is §7.12.3.
        let own: Vec<&str> = action
            .moves()
            .iter()
            .map(|m| m.dimension.text.as_str())
            .collect();
        let moved = |name: &str| expansion.dimensions.iter().any(|d| d == name);
        if let Some(guard) = &action.guard {
            for (dimension, _) in guard.atoms() {
                let name = dimension.text.as_str();
                if !expansion.guarded.iter().any(|g| g == name) {
                    expansion.guarded.push(name.to_string());
                }
                if moved(name) && !own.contains(&name) {
                    let by = calls
                        .iter()
                        .zip(&parts)
                        .find(|(_, part)| part.dimensions.iter().any(|d| d == name))
                        .map_or("", |(call, _)| call.name.text.as_str());
                    self.report(Diagnostic::new(
                        Code::GuardMentionsOwnDimension,
                        path,
                        dimension.span,
                        format!(
                            "a guard must not mention `{name}`, which the called `{by}` moves \
                             in the same step"
                        ),
                    ));
                }
            }
        }
        for (call, part) in calls.iter().zip(&parts) {
            for name in &part.guarded {
                if !expansion.guarded.contains(name) {
                    expansion.guarded.push(name.clone());
                }
                if moved(name) {
                    self.report(Diagnostic::new(
                        Code::GuardMentionsOwnDimension,
                        path,
                        call.span,
                        format!(
                            "the guard of `{}` mentions `{name}`, which this step moves; \
                             guards read the state before the step",
                            call.name.text
                        ),
                    ));
                }
            }
        }

        // §7.15.3: a listed failure that nothing raises.
        for listed in &action.fails {
            let raised = expansion.failures.iter().any(|(n, _)| *n == listed.text);
            if !raised && !BUILT_IN_FAILURES.contains(&listed.text.as_str()) {
                self.report(
                    Diagnostic::new(
                        Code::UnusedFailure,
                        path,
                        listed.span,
                        format!(
                            "`{}` lists the failure `{}` but nothing raises it",
                            action.name.text, listed.text
                        ),
                    )
                    .with_found(listed.text.clone()),
                );
            }
        }

        let result = (self.errors() == before).then_some(expansion);
        done[i] = Some(result.clone());
        result
    }
}

/// A shortest cycle through `first` inside its component, as (action, call
/// index) pairs starting with a call of `first`; calls are tried in body
/// order.
fn shortest_cycle(
    first: usize,
    component: &[usize],
    callees: &[Vec<Option<usize>>],
) -> Vec<(usize, usize)> {
    let mut parent: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut queue = VecDeque::from([first]);
    while let Some(i) = queue.pop_front() {
        for (call, callee) in callees[i].iter().enumerate() {
            let Some(j) = *callee else { continue };
            if j == first {
                let mut cycle = vec![(i, call)];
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
                parent.insert(j, (i, call));
                queue.push_back(j);
            }
        }
    }
    unreachable!("a component with a cycle has a cycle through each member")
}
