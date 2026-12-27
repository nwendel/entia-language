//! The instances of its rules for every position that the solver's own
//! proof of a script uses, given to Lean (SPEC.md §7.48.6).
//!
//! `grind` finds instances of the script's rules "for every position" by
//! matching, as the solver does, but with patterns of its own: where a
//! proof takes a chain of instances (the round a place gives, the item at
//! that round, the first item with its key, ...), it may not find them in
//! its budget. The solver's proof names them. They are read from it and
//! given to Lean as `have` steps, each an instance of a hypothesis Lean
//! checks; what is left is about those instances alone. Nothing of this is
//! trusted: a wrong instance is a step Lean rejects.
//!
//! The hypotheses are first taken apart where they hold of named things:
//! `a ∧ b` into its parts, `¬(a → b)` into `a` and `¬b`, `¬(a ∨ b)` into
//! `¬a` and `¬b`, and `¬∀ x, p x` into a new name `x` with `¬p x` (the
//! counterexample a refutation starts from). The solver is asked about the
//! parts, with that name a constant of its own, so that its instances are
//! in terms Lean has names for.

use super::{S, Sort, normalized, parse};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// A part of a hypothesis, as the solver is asked it.
struct Part {
    formula: S,
}

/// What the hypotheses give, taken apart.
pub(super) struct TakenApart {
    /// Lean steps that name parts (`have`, `obtain`).
    pub steps: Vec<String>,
    /// Each new constant (a counterexample's position): its symbol in the
    /// solver's script and its sort.
    pub constants: Vec<(String, Sort)>,
    /// The rules for every position, by the name the solver's script
    /// gives them: the Lean term that proves the rule and its variables.
    rules: BTreeMap<String, (String, Vec<String>)>,
    /// The existentials by that name: the existential as the script
    /// writes it (with that name taken out).
    existentials: BTreeMap<String, S>,
    /// The script for the solver: the parts asserted, each rule named.
    pub script: String,
    /// The hypotheses (by their place) that read a rule for every
    /// position or an existential Lean sees as one: they are cleared once
    /// their instances are stated.
    pub quantified: Vec<usize>,
    /// The steps' names that read such rules: cleared too.
    pub cleared: Vec<String>,
}

/// The name a rule is given in the solver's script.
fn rule_name(k: usize) -> String {
    format!("entia rule {k}")
}

/// `e` with every `forall`/`exists` given a name (`:qid`), numbered from
/// `next`.
fn named(e: &S, next: &mut usize, existentials: &mut BTreeMap<String, S>) -> S {
    let S::List(items) = e else {
        return e.clone();
    };
    if let [S::Atom(q), vars, body] = items.as_slice()
        && (q == "forall" || q == "exists")
    {
        let id = rule_name(*next);
        *next += 1;
        if q == "exists" {
            existentials.insert(id.clone(), e.clone());
        }
        let inner = match body {
            S::List(b) if matches!(b.first(), Some(S::Atom(h)) if h == "!") => {
                let mut b = b.clone();
                b[1] = named(&b[1], next, existentials);
                b.push(S::Atom(":qid".into()));
                b.push(S::Atom(format!("|{id}|")));
                S::List(b)
            }
            _ => S::List(vec![
                S::Atom("!".into()),
                named(body, next, existentials),
                S::Atom(":qid".into()),
                S::Atom(format!("|{id}|")),
            ]),
        };
        return S::List(vec![S::Atom(q.clone()), vars.clone(), inner]);
    }
    S::List(items.iter().map(|i| named(i, next, existentials)).collect())
}

/// The name a rule was given, and its body without the `!`.
fn rule_of(e: &S) -> Option<(String, Vec<String>, &S)> {
    let S::List(items) = e else { return None };
    let [S::Atom(q), S::List(vars), S::List(body)] = items.as_slice() else {
        return None;
    };
    if q != "forall" && q != "exists" {
        return None;
    }
    let mut names = Vec::new();
    for v in vars {
        let S::List(pair) = v else { return None };
        let Some(S::Atom(n)) = pair.first() else {
            return None;
        };
        names.push(n.clone());
    }
    if !matches!(body.first(), Some(S::Atom(h)) if h == "!") {
        return None;
    }
    let id = body
        .windows(2)
        .find(|w| matches!(&w[0], S::Atom(a) if a == ":qid"))
        .and_then(|w| match &w[1] {
            S::Atom(a) => Some(a.trim_matches('|').to_string()),
            _ => None,
        })?;
    Some((id, names, &body[1]))
}

/// `e` without the names [`named`] gave its quantifiers: as the script
/// writes it.
fn unnamed(e: &S) -> S {
    let S::List(items) = e else {
        return e.clone();
    };
    if matches!(items.first(), Some(S::Atom(h)) if h == "!") {
        let mut kept = vec![items[0].clone(), unnamed(&items[1])];
        let mut i = 2;
        while i < items.len() {
            if matches!(&items[i], S::Atom(a) if a == ":qid")
                && matches!(items.get(i + 1), Some(S::Atom(n)) if n.starts_with("|entia rule "))
            {
                i += 2;
                continue;
            }
            kept.push(items[i].clone());
            i += 1;
        }
        if kept.len() == 2 {
            return kept.pop().expect("two");
        }
        return S::List(kept);
    }
    S::List(items.iter().map(unnamed).collect())
}

/// Whether `e` reads one of `symbols`.
fn reads(e: &S, symbols: &[(String, Sort)]) -> bool {
    match e {
        S::Atom(a) => symbols.iter().any(|(s, _)| s == a),
        S::List(items) => items.iter().any(|i| reads(i, symbols)),
    }
}

fn head(e: &S) -> Option<&str> {
    match e {
        S::List(items) => match items.first() {
            Some(S::Atom(h)) => Some(h.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn args(e: &S) -> &[S] {
    match e {
        S::List(items) if !items.is_empty() => &items[1..],
        _ => &[],
    }
}

/// `e` with the atom `from` read as `to`, where no quantifier binds it.
fn replaced(e: &S, from: &str, to: &str) -> S {
    match e {
        S::Atom(a) if a == from => S::Atom(to.to_string()),
        S::Atom(_) => e.clone(),
        S::List(items) => {
            if let [S::Atom(q), S::List(vars), _] = items.as_slice()
                && (q == "forall" || q == "exists")
                && vars
                    .iter()
                    .any(|v| matches!(v, S::List(p) if matches!(p.first(), Some(S::Atom(n)) if n == from)))
            {
                return e.clone();
            }
            S::List(items.iter().map(|i| replaced(i, from, to)).collect())
        }
    }
}

pub(super) fn print(e: &S) -> String {
    match e {
        S::Atom(a) => a.clone(),
        S::List(items) => {
            let inner: Vec<String> = items.iter().map(print).collect();
            format!("({})", inner.join(" "))
        }
    }
}

fn quantified(e: &S) -> bool {
    match e {
        S::Atom(_) => false,
        S::List(items) => {
            matches!(head(e), Some("forall" | "exists")) || items.iter().any(quantified)
        }
    }
}

struct Taker<'a> {
    /// The existentials the theorem names (`«∃k»`), by their place.
    named: &'a [(S, String, S)],
    cleared: Vec<String>,
    steps: Vec<String>,
    constants: Vec<(String, Sort)>,
    rules: BTreeMap<String, (String, Vec<String>)>,
    parts: Vec<Part>,
    fresh: usize,
}

impl Taker<'_> {
    fn name(&mut self) -> String {
        self.fresh += 1;
        format!("entiaPart{}", self.fresh)
    }

    /// Names `proof` (a proof of `formula`) as a step of its own.
    fn step(&mut self, formula: &S, proof: String) -> String {
        let n = self.name();
        self.steps.push(format!("have {n} := {proof}"));
        if quantified(formula) {
            self.cleared.push(n.clone());
        }
        n
    }

    /// A part not taken further: named, so that it stays when what it
    /// was taken from is cleared.
    fn leaf(&mut self, formula: &S, proof: String) {
        let n = self.name();
        self.steps.push(format!("have {n} := {proof}"));
        self.parts.push(Part {
            formula: formula.clone(),
        });
    }

    fn take(&mut self, formula: &S, proof: String) {
        let a = args(formula);
        match (head(formula), a) {
            (Some("!"), [inner, ..]) => self.take(inner, proof),
            (Some("and"), parts) if !parts.is_empty() => {
                let n = parts.len();
                let named = self.step(formula, proof);
                for (i, part) in parts.iter().enumerate() {
                    let mut p = named.clone();
                    for _ in 0..i {
                        p.push_str(".2");
                    }
                    if i + 1 < n {
                        p.push_str(".1");
                    }
                    self.take(part, p);
                }
            }
            // `if c then false else true` and the like, as rules are
            // written (`all`, `any`).
            (Some("ite"), [c, S::Atom(t), S::Atom(f)]) if t == "false" && f == "true" => {
                let n = self.step(formula, format!("entiaIteFT {proof}"));
                self.take(&S::List(vec![S::Atom("not".into()), c.clone()]), n);
            }
            (Some("ite"), [c, S::Atom(t), S::Atom(f)]) if t == "true" && f == "false" => {
                let n = self.step(formula, format!("entiaIteTF {proof}"));
                self.take(c, n);
            }
            (Some("exists"), [S::List(vars), body]) if !vars.is_empty() => {
                // A position it names: a name of its own.
                let n = self.step(formula, proof);
                let key = normalized(&unnamed(formula));
                if !reads(formula, &self.constants)
                    && let Some(k) = self.named.iter().position(|(x, _, _)| *x == key)
                {
                    self.steps.push(format!("rw [e{k}] at {n}"));
                }
                let mut body = match body {
                    S::List(b) if matches!(b.first(), Some(S::Atom(h)) if h == "!") => b[1].clone(),
                    other => other.clone(),
                };
                let mut names = Vec::new();
                for v in vars {
                    let S::List(pair) = v else { return };
                    let [S::Atom(x), sort] = pair.as_slice() else {
                        return;
                    };
                    let Ok(sort) = Sort::read(sort) else { return };
                    self.fresh += 1;
                    let symbol = format!("|entia position {}|", self.fresh);
                    names.push(format!("«entia position {}»", self.fresh));
                    self.constants.push((symbol.clone(), sort));
                    body = replaced(&body, x, &symbol);
                }
                let h = self.name();
                self.steps
                    .push(format!("obtain ⟨{}, {h}⟩ := {n}", names.join(", ")));
                // Taking it apart removes it: there is nothing to clear.
                self.cleared.retain(|c| *c != n);
                if quantified(&body) {
                    self.cleared.push(h.clone());
                }
                self.take(&body, h);
            }
            (Some("forall"), _) => match rule_of(formula) {
                Some((id, vars, _)) => {
                    let named = self.step(formula, proof);
                    self.rules.insert(id, (named, vars));
                    self.parts.push(Part {
                        formula: formula.clone(),
                    });
                }
                None => self.leaf(formula, proof),
            },
            (Some("not"), [inner]) => {
                let b = args(inner);
                match (head(inner), b) {
                    (Some("!"), [x, ..]) => {
                        self.take(&S::List(vec![S::Atom("not".into()), x.clone()]), proof)
                    }
                    (Some("not"), [x]) => self.take(x, format!("(Classical.not_not.mp {proof})")),
                    (Some("ite"), [c, S::Atom(t), S::Atom(f)]) if t == "false" && f == "true" => {
                        let n = self.step(inner, format!("entiaNotIteFT {proof}"));
                        self.take(c, n);
                    }
                    (Some("ite"), [c, S::Atom(t), S::Atom(f)]) if t == "true" && f == "false" => {
                        let n = self.step(inner, format!("entiaNotIteTF {proof}"));
                        self.take(&S::List(vec![S::Atom("not".into()), c.clone()]), n);
                    }
                    (Some("=>"), [first, rest @ ..]) if !rest.is_empty() => {
                        let named = self.step(inner, format!("Classical.not_imp.mp {proof}"));
                        self.take(first, format!("{named}.1"));
                        let rest = match rest {
                            [one] => one.clone(),
                            _ => {
                                let mut items = vec![S::Atom("=>".into())];
                                items.extend(rest.iter().cloned());
                                S::List(items)
                            }
                        };
                        self.take(
                            &S::List(vec![S::Atom("not".into()), rest]),
                            format!("{named}.2"),
                        );
                    }
                    (Some("or"), parts) if !parts.is_empty() => {
                        let mut rest = proof;
                        for (i, part) in parts.iter().enumerate() {
                            let not = S::List(vec![S::Atom("not".into()), part.clone()]);
                            if i + 1 == parts.len() {
                                self.take(&not, rest.clone());
                            } else {
                                let named = self.step(inner, format!("not_or.mp {rest}"));
                                self.take(&not, format!("{named}.1"));
                                rest = format!("{named}.2");
                            }
                        }
                    }
                    (Some("forall"), [S::List(vars), body]) if !vars.is_empty() => {
                        // A counterexample: each position a name of its own.
                        let mut body = match body {
                            S::List(b) if matches!(b.first(), Some(S::Atom(h)) if h == "!") => {
                                b[1].clone()
                            }
                            other => other.clone(),
                        };
                        let mut at = proof;
                        for v in vars {
                            let S::List(pair) = v else {
                                return self.leaf(formula, at);
                            };
                            let [S::Atom(x), sort] = pair.as_slice() else {
                                return self.leaf(formula, at);
                            };
                            let Ok(sort) = Sort::read(sort) else {
                                return self.leaf(formula, at);
                            };
                            self.fresh += 1;
                            let symbol = format!("|entia position {}|", self.fresh);
                            let lean = format!("«entia position {}»", self.fresh);
                            let h = self.name();
                            self.steps.push(format!(
                                "obtain ⟨{lean}, {h}⟩ := Classical.not_forall.mp {at}"
                            ));
                            if quantified(&body) {
                                self.cleared.push(h.clone());
                            }
                            self.constants.push((symbol.clone(), sort));
                            body = replaced(&body, x, &symbol);
                            at = h;
                        }
                        self.take(&S::List(vec![S::Atom("not".into()), body]), at);
                    }
                    _ => self.leaf(formula, proof),
                }
            }
            _ => self.leaf(formula, proof),
        }
    }
}

/// The hypotheses of `script` taken apart (see the module), with its
/// rules named, and the script the solver is asked with the parts.
pub(super) fn take_apart(script: &str, named_: &[(S, String, S)]) -> Option<TakenApart> {
    let commands = parse(script).ok()?;
    let mut next = 0;
    let mut existentials = BTreeMap::new();
    let mut taker = Taker {
        named: named_,
        cleared: Vec::new(),
        steps: Vec::new(),
        constants: Vec::new(),
        rules: BTreeMap::new(),
        parts: Vec::new(),
        fresh: 0,
    };
    let mut declarations = String::new();
    let mut quantified_ = Vec::new();
    let mut index = 0;
    for command in &commands {
        match head(command) {
            Some("assert") => {
                let [e] = args(command) else { return None };
                let e = named(e, &mut next, &mut existentials);
                if quantified(&e) {
                    quantified_.push(index);
                }
                taker.take(&e, format!("h{index}"));
                index += 1;
            }
            Some("declare-const" | "declare-fun") => {
                let _ = writeln!(declarations, "{}", print(command));
            }
            _ => {}
        }
    }
    let mut out = String::from("(set-option :produce-proofs true)\n");
    out.push_str(&declarations);
    for (symbol, sort) in &taker.constants {
        let sort = match sort {
            Sort::Int => "Int",
            Sort::Bool => "Bool",
            Sort::Real => "Real",
        };
        let _ = writeln!(out, "(declare-const {symbol} {sort})");
    }
    for part in &taker.parts {
        let _ = writeln!(out, "(assert {})", print(&part.formula));
    }
    Some(TakenApart {
        steps: taker.steps,
        constants: taker.constants,
        rules: taker.rules,
        existentials,
        script: out,
        quantified: quantified_,
        cleared: taker.cleared,
    })
}

/// One instance the solver's proof takes: the rule (by its name) and the
/// terms its variables (by their names) are given.
pub(super) struct Instance {
    pub rule: String,
    pub values: Vec<(String, S)>,
}

/// The instances the solver's proof of `script` (as [`take_apart`] writes
/// it) takes, or `None` when it finds no proof within its budget.
/// The conclusions of the proof's quantifier-instance steps, printed one
/// by one: printing the whole proof is far too slow on big proofs, so the
/// proof is walked as a graph (each step once) and only the small
/// instance facts are printed.
fn instance_steps(proof: &z3::ast::Dynamic) -> String {
    use z3::ast::Ast;
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![proof.clone()];
    let mut out = String::new();
    while let Some(step) = todo.pop() {
        if !step.is_app() || !seen.insert(step.clone()) {
            continue;
        }
        let children = step.children();
        if step.decl().kind() == z3::DeclKind::PrQuantInst {
            if let Some(fact) = children.last() {
                out.push_str(&format!("(quant-inst {fact:?})\n"));
            }
            continue;
        }
        // The premises come first, the step's own conclusion last.
        let premises = children.len().saturating_sub(1);
        todo.extend(children.into_iter().take(premises));
    }
    out
}

pub(super) fn solver_instances(script: &str) -> Option<Vec<Instance>> {
    let mut config = z3::Config::new();
    config.set_proof_generation(true);
    let proof = z3::with_z3_config(&config, || {
        let solver = z3::Solver::new();
        solver.set_params(&crate::limits()).ok()?;
        crate::load(&solver, script.to_string()).then_some(())?;
        match solver.check() {
            z3::SatResult::Unsat => solver
                .get_proof()
                .map(|p| instance_steps(&z3::ast::Dynamic::from_ast(&p))),
            _ => None,
        }
    })?;
    let parsed = parse(&proof).ok()?;
    let mut lets: BTreeMap<String, S> = BTreeMap::new();
    fn collect(e: &S, lets: &mut BTreeMap<String, S>) {
        let S::List(items) = e else { return };
        if let [S::Atom(l), S::List(bindings), body] = items.as_slice()
            && l == "let"
        {
            for b in bindings {
                if let S::List(pair) = b
                    && let [S::Atom(n), v] = pair.as_slice()
                {
                    lets.insert(n.clone(), v.clone());
                    collect(v, lets);
                }
            }
            collect(body, lets);
            return;
        }
        items.iter().for_each(|i| collect(i, lets));
    }
    parsed.iter().for_each(|e| collect(e, &mut lets));
    fn expand(e: &S, lets: &BTreeMap<String, S>, depth: usize) -> S {
        match e {
            S::Atom(a) => match lets.get(a) {
                Some(v) if depth < 400 => expand(v, lets, depth + 1),
                _ => e.clone(),
            },
            S::List(items) => {
                if let [S::Atom(l), _, body] = items.as_slice()
                    && l == "let"
                {
                    return expand(body, lets, depth);
                }
                S::List(items.iter().map(|i| expand(i, lets, depth)).collect())
            }
        }
    }
    let mut out: Vec<Instance> = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    /// The values of `vars` that make `pattern` (a rule's body) `term`.
    fn matched(pattern: &S, term: &S, vars: &[String], out: &mut Vec<(String, S)>) -> bool {
        match pattern {
            S::Atom(a) if vars.contains(a) => match out.iter().find(|(v, _)| v == a) {
                Some((_, value)) => value == term,
                None => {
                    out.push((a.clone(), term.clone()));
                    true
                }
            },
            S::Atom(_) => pattern == term,
            S::List(ps) => match term {
                S::List(ts) if ps.len() == ts.len() => {
                    ps.iter().zip(ts).all(|(p, t)| matched(p, t, vars, out))
                }
                _ => false,
            },
        }
    }
    fn body_of(rule: &S) -> Option<&S> {
        let S::List(items) = rule else { return None };
        match items.get(2) {
            Some(S::List(b)) if matches!(b.first(), Some(S::Atom(h)) if h == "!") => b.get(1),
            other => other,
        }
    }
    fn find(e: &S, lets: &BTreeMap<String, S>, out: &mut Vec<Instance>, seen: &mut Vec<String>) {
        let S::List(items) = e else { return };
        // `(quant-inst (or (not Q) instance))`, or with the values first
        // (`((_ quant-inst v1 v2) (or ...))`, as newer solvers write it).
        let fact = match items.as_slice() {
            [S::Atom(q), fact] if q == "quant-inst" => Some(fact),
            [S::List(step), fact, ..] if matches!(step.as_slice(), [S::Atom(u), S::Atom(q), ..] if u == "_" && q == "quant-inst") => {
                Some(fact)
            }
            _ => None,
        };
        if let Some(fact) = fact {
            let fact = expand(fact, lets, 0);
            if let S::List(or) = &fact
                && or.len() >= 3
                && matches!(or.first(), Some(S::Atom(h)) if h == "or")
                && let S::List(not) = &or[1]
                && let [S::Atom(n), rule] = not.as_slice()
                && n == "not"
                && let Some((id, vars, _)) = rule_of(rule)
                && let Some(body) = body_of(rule)
            {
                let instance = match or.len() {
                    3 => or[2].clone(),
                    _ => {
                        let mut rest = vec![S::Atom("or".into())];
                        rest.extend(or[2..].iter().cloned());
                        S::List(rest)
                    }
                };
                let mut values = Vec::new();
                if matched(body, &instance, &vars, &mut values) && values.len() == vars.len() {
                    let key = format!(
                        "{id} {}",
                        values
                            .iter()
                            .map(|(_, v)| print(v))
                            .collect::<Vec<_>>()
                            .join(" ")
                    );
                    if !seen.contains(&key) {
                        seen.push(key);
                        out.push(Instance { rule: id, values });
                    }
                }
            }
        }
        items.iter().for_each(|i| find(i, lets, out, seen));
    }
    parsed
        .iter()
        .for_each(|e| find(e, &lets, &mut out, &mut seen));
    Some(out)
}

impl TakenApart {
    /// The Lean term of a rule's instance (a `have` step's value) or, for
    /// an existential, the formula at the values and its name; `None`
    /// when Lean has no name for it.
    pub(super) fn rule(&self, id: &str) -> Option<&(String, Vec<String>)> {
        self.rules.get(id)
    }

    pub(super) fn existential(&self, id: &str) -> Option<&S> {
        self.existentials.get(id)
    }
}
