//! What is plainly not proved: false for some of the values a body is given,
//! whatever everything else is (SPEC.md §7.46.18).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

use entia_check::run::Expr;

use super::positions::Positions;
use super::sums::{self, S, joined, parse, print, sure, word};
use super::{
    BUDGET, Env, FACTS, ListDef, Obligation, Stated, Sym, Unit, grounded, limits_of, load,
    names_of, terms_of,
};

/// The most steps that one question takes: it is about few names.
const FEW: u32 = BUDGET / 250;

/// The most steps to see that rules can be kept, a fifth of what one try to prove that
/// nothing keeps them takes: an example of short lists takes few, where there is one.
const KEPT: u32 = BUDGET / 50;

/// How many models are tried where something is said of every position: that takes
/// time and no steps.
const MOST_MODELS: u32 = 30;

/// How often what the facts read are read is added to what is looked at.
const WIDER: usize = 4;

/// The most names that are looked at.
const MOST_NAMES: usize = 200;

/// Names of values, and of lists whose items are named after them.
#[derive(Clone, Default)]
struct Names {
    of_values: HashSet<String>,
    of_lists: Vec<String>,
}

impl Names {
    fn has(&self, name: &str) -> bool {
        let inner = name.trim_matches('|');
        let of = inner.strip_prefix("count(").unwrap_or(inner);
        self.of_values.contains(name)
            || (self.of_lists.iter()).any(|list| {
                of.strip_prefix(list.as_str())
                    .is_some_and(|rest| rest.starts_with("[]"))
            })
    }

    /// Adds those that `sym` reads. Not whether it has a list that is worked out.
    fn read(&mut self, unit: &Unit, sym: &Sym) -> bool {
        let mut terms = Vec::new();
        terms_of(sym, &mut terms);
        let names = terms.into_iter().flat_map(names_of);
        self.of_values.extend(names.map(str::to_string));
        let mut left = vec![sym];
        let mut own = true;
        while let Some(sym) = left.pop() {
            match sym {
                Sym::Items(_, list) => match list.map(|list| &unit.lists[list]) {
                    Some(ListDef::Named(name, _)) => self.of_lists.push(name.clone()),
                    _ => own = false,
                },
                Sym::Record(_, parts) | Sym::Choice { cases: parts, .. } => left.extend(parts),
                Sym::List(items) => left.extend(items.iter()),
                Sym::Option { value, .. } => left.push(value),
                Sym::Entity { fields, held, .. } => left.extend(fields.iter().chain(held)),
                Sym::Bool(_) | Sym::Int(_) | Sym::Dec(_) | Sym::Text(_) => {}
            }
        }
        own
    }
}

/// What a body is given: values that nothing the body does changes.
#[derive(Clone, Default)]
pub(super) struct Given {
    names: Names,
    /// Those of them that constants hold.
    of_constants: Names,
    /// What functions promise of their results on whatever they may be given.
    promised: HashSet<String>,
    /// What each rule reads of what is given, by what it says. What it calls works
    /// out its results from that and from constants alone.
    rules: HashMap<String, Rc<Names>>,
    /// The paths that end with what the body needed there. That it can be, together with
    /// what else is known, is asked apart (SPEC.md §7.64.6).
    needed: HashSet<u64>,
}

impl Given {
    pub(super) fn promises(&mut self, fact: &str) {
        self.promised.insert(fact.to_string());
    }

    /// Notes that `all` says `fact` of every round, where that is a promise.
    pub(super) fn promised_in_round(&mut self, fact: &str, all: &str) {
        if self.promised.contains(fact) {
            self.promised.insert(all.to_string());
        }
    }

    /// Notes that the last of `path` is what the body needed there.
    pub(super) fn needs(&mut self, path: &[String]) {
        self.needed.extend(each_path(path).last());
    }

    /// What of `path` the body tests.
    fn tested<'p>(&self, path: &'p [String]) -> HashSet<&'p str> {
        (path.iter().zip(each_path(path)))
            .filter(|(_, path)| !self.needed.contains(path))
            .map(|(fact, _)| fact.as_str())
            .collect()
    }

    fn has(&self, name: &str) -> bool {
        self.names.has(name) || self.of_constants.has(name)
    }
}

/// A number for each path that `path` begins with, the whole one last.
fn each_path(path: &[String]) -> impl Iterator<Item = u64> {
    let mut hasher = DefaultHasher::new();
    path.iter().map(move |fact| {
        fact.hash(&mut hasher);
        hasher.finish()
    })
}

impl Unit<'_> {
    /// Notes that `sym` is given.
    pub(super) fn note_given(&mut self, sym: &Sym) {
        let mut names = std::mem::take(&mut self.given.names);
        names.read(self, sym);
        self.given.names = names;
    }

    /// Notes that a constant holds `sym`.
    pub(super) fn note_constant(&mut self, sym: &Sym) {
        let mut names = std::mem::take(&mut self.given.of_constants);
        names.read(self, sym);
        self.given.of_constants = names;
    }

    /// What the rule `e` says, noted with what it reads of what is given.
    pub(super) fn rule(&mut self, env: &Env, e: &Expr, path: Option<&[String]>) -> String {
        let term = self.boolean(env, e, path);
        let mut reads = Names::default();
        if self.reads_given(env, e, 0, &mut reads) {
            let reads = Rc::new(reads);
            let everywhere = sums::for_every(term.clone());
            self.given.rules.insert(everywhere, reads.clone());
            self.given.rules.insert(term.clone(), reads);
        }
        term
    }

    /// Adds what `e` reads of what is given to `out`, where it has `bound`
    /// parameters of its own. Not whether it may read what the body works out.
    fn reads_given(&self, env: &Env, e: &Expr, bound: usize, out: &mut Names) -> bool {
        if let Some(sym) = part_of(env, e, bound) {
            let mut names = Names::default();
            let given =
                names.read(self, sym) && names.of_values.iter().all(|name| self.given.has(name));
            out.of_values.extend(names.of_values);
            out.of_lists.extend(names.of_lists);
            return given;
        }
        match e {
            Expr::Param(k) => *k < bound,
            Expr::Let(_) => false,
            Expr::EntityState { of, dim, .. }
                if let Some(Sym::Entity { tags, .. }) = part_of(env, of, bound) =>
            {
                out.of_values.insert(tags[*dim].clone());
                self.given.has(&tags[*dim])
            }
            Expr::ListMap { of, item, .. }
            | Expr::ListAll { of, item, .. }
            | Expr::Once { of, item, .. } => {
                self.reads_given(env, of, bound, out) && self.reads_given(env, item, bound + 1, out)
            }
            Expr::ListUpdate { of, position, item } => {
                self.reads_given(env, of, bound, out)
                    && self.reads_given(env, position, bound, out)
                    && self.reads_given(env, item, bound + 1, out)
            }
            Expr::ForEvery { params, item } => {
                self.reads_given(env, item, bound + params.len(), out)
            }
            e => (e.children().into_iter()).all(|e| self.reads_given(env, e, bound, out)),
        }
    }

    /// Whether `obligation`, which `script` asks, has no proof but by facts that
    /// contradict each other: there are values of what its goal reads of what the
    /// body is given for which it is false and all that is known of them holds,
    /// whatever the rest is. A run with other values that comes there does so with
    /// these too. Such contradictions are errors of their own (SPEC.md §7.64), so it
    /// is not proved, and no proof needs to be looked for. What leads there, the tests
    /// around it, is among what has to hold for them: where no run comes, all is proved.
    ///
    /// A fact holds whatever the rest is where it does with each test in it that
    /// reads something else taken for the worst. What only defines what the body
    /// works out, or is promised of it, holds of any values.
    pub(super) fn is_open(&self, obligation: &Obligation, script: &str) -> bool {
        Script::of(script, &self.given, &self.only_defines(), &obligation.path).is_open(&self.given)
    }

    /// Whether some values of what the body is given are as all that `script` says of
    /// them, whatever the rest is.
    pub(super) fn is_kept(&self, script: &str) -> bool {
        Script::of(script, &self.given, &self.only_defines(), &[]).is_kept()
    }

    /// What only defines what the body works out, or is promised of it: it holds of
    /// any values that are given.
    fn only_defines(&self) -> HashSet<String> {
        let defines = |fact: &Stated| (!fact.learned).then(|| fact.said.clone());
        (self.extra.iter().chain(&self.round_facts))
            .filter_map(defines)
            .chain(self.definitions.iter().cloned())
            .chain(self.merged.iter().map(|(fact, _)| fact.clone()))
            .chain(self.same_terms())
            .chain(self.given.promised.iter().cloned())
            .chain(self.sums.defining())
            .collect()
    }
}

/// What `e` reads, where it is a parameter or a name of `env`, or a part of one.
fn part_of<'e>(env: &'e Env, e: &Expr, bound: usize) -> Option<&'e Sym> {
    match e {
        Expr::Param(k) => env.params.get(k.checked_sub(bound)?),
        Expr::Let(k) => env.lets.get(*k)?.as_ref(),
        Expr::Field { of, field, .. } => match part_of(env, of, bound)? {
            Sym::Record(_, fields) => fields.get(*field),
            _ => None,
        },
        Expr::AggregateField { of, field, .. } | Expr::EntityField { of, field, .. } => {
            match part_of(env, of, bound)? {
                Sym::Entity { fields, .. } => fields.get(*field),
                _ => None,
            }
        }
        _ => None,
    }
}

/// What a script declares and says.
struct Script<'s> {
    /// The line of each name that is declared or defined, by their order, and what
    /// a defined one stands for.
    declared: Vec<(&'s str, &'s str, Option<Vec<&'s str>>)>,
    at: HashMap<&'s str, usize>,
    /// Which of them are given, or stand for what is given alone.
    free: Vec<bool>,
    /// What says for what a name that is worked out stands.
    equations: BTreeMap<usize, &'s str>,
    /// What is said, without the `assert` around it, with the names it reads.
    facts: Vec<(&'s str, HashSet<usize>)>,
    /// Which of that only defines what the body works out.
    defines: Vec<bool>,
    /// Which of that leads there, of what the body tests.
    path: Vec<bool>,
    /// The functions of the language that it declares (`length`), which are read
    /// everywhere, and what is so of them.
    of_language: Vec<(&'s str, &'s str)>,
    language_facts: Vec<&'s str>,
}

impl<'s> Script<'s> {
    /// `text`, where what `path` says leads. It says of what is `given`, and what is in
    /// `defined` only defines what is worked out.
    fn of(text: &'s str, given: &Given, defined: &HashSet<String>, path: &[String]) -> Self {
        let mut script = Script {
            declared: Vec::new(),
            at: HashMap::new(),
            free: Vec::new(),
            equations: BTreeMap::new(),
            facts: Vec::new(),
            defines: Vec::new(),
            path: Vec::new(),
            of_language: Vec::new(),
            language_facts: Vec::new(),
        };
        let of_language: HashSet<&str> = FACTS.iter().flat_map(|f| names_of(f.smt)).collect();
        let mut facts = Vec::new();
        for line in text.lines() {
            if FACTS.iter().any(|fact| fact.smt == line) {
                script
                    .language_facts
                    .push(line["(assert ".len()..].strip_suffix(')').expect("a line"));
            } else if let Some(fact) = line.strip_prefix("(assert ") {
                facts.push(fact.strip_suffix(')').unwrap_or(fact));
            } else if line.starts_with("(declare-") || line.starts_with("(define-") {
                let mut names = names_of(line);
                let Some(name) = names.next() else { continue };
                if of_language.contains(name) {
                    script.of_language.push((name, line));
                    continue;
                }
                let stands_for = line.starts_with("(define-").then(|| names.collect());
                script.at.insert(name, script.declared.len());
                script.free.push(given.has(name));
                script.declared.push((name, line, stands_for));
            }
        }
        facts.retain(|fact| !(defined.contains(*fact) && script.stands_for(fact)));
        let free = (0..script.declared.len())
            .filter(|at| script.free[*at])
            .collect();
        for at in script.with_defined(&free) {
            script.free[at] = true;
        }
        let facts = facts.into_iter().map(|fact| (fact, script.read(fact)));
        script.facts = facts.collect();
        // What is so of a text that is written in the program.
        (script.facts).retain(|(fact, reads)| {
            let of_text = reads.is_empty() && names_of(fact).next().is_some();
            let of_text = of_text && !path.iter().any(|p| p == fact);
            if of_text {
                script.language_facts.push(fact);
            }
            !of_text
        });
        let tested = given.tested(path);
        script.path = (script.facts.iter())
            .map(|(fact, _)| tested.contains(fact))
            .collect();
        // What leads there is asked for, whatever else says the same.
        script.defines = (script.facts.iter())
            .map(|(fact, reads)| {
                !reads.iter().all(|at| script.free[*at])
                    && defined.contains(*fact)
                    && !path.iter().any(|p| p == fact)
            })
            .collect();
        script
    }

    /// Whether `fact`, which only defines, says for what a name of its own stands. It
    /// is noted.
    fn stands_for(&mut self, fact: &'s str) -> bool {
        let Some(rest) = fact.strip_prefix("(= |") else {
            return false;
        };
        let end = rest.find('|').expect("the end of a name") + "(= |".len() + 1;
        let (name, term) = (&fact["(= ".len()..end], &fact[end..]);
        let Some(&at) = self.at.get(name) else {
            return false;
        };
        let own = !self.free[at]
            && self.declared[at].2.is_none()
            && self.declared[at].1.starts_with("(declare-const ");
        if !own || self.read(term).contains(&at) {
            return false;
        }
        self.declared[at].2 = Some(names_of(term).collect());
        self.equations.insert(at, fact);
        true
    }

    /// The `known` names with those that stand for them.
    fn with_defined(&self, known: &HashSet<usize>) -> HashSet<usize> {
        let mut all = known.clone();
        loop {
            let before = all.len();
            for (at, (_, _, stands_for)) in self.declared.iter().enumerate() {
                let known = |name: &&str| self.at.get(name).is_none_or(|at| all.contains(at));
                if stands_for
                    .as_ref()
                    .is_some_and(|names| names.iter().all(known))
                {
                    all.insert(at);
                }
            }
            if all.len() == before {
                return all;
            }
        }
    }

    /// The declared names that `text` reads, also through what is defined.
    fn read(&self, text: &str) -> HashSet<usize> {
        let mut read = HashSet::new();
        let mut left: Vec<&str> = names_of(text).collect();
        while let Some(name) = left.pop() {
            if let Some(at) = self.at.get(name)
                && read.insert(*at)
            {
                left.extend(self.declared[*at].2.iter().flatten());
            }
        }
        read
    }

    fn is_open(&self, given: &Given) -> bool {
        let Some(((goal, about_goal), facts)) = self.facts.split_last() else {
            return false;
        };
        let mut known = about_goal.clone();
        if known.is_empty() || !known.iter().all(|at| self.free[*at]) {
            return false;
        }
        // Where no run comes everything is proved: what leads there has to be possible.
        for ((_, reads), leads) in facts.iter().zip(&self.path) {
            if *leads {
                known.extend(reads.iter().filter(|at| self.free[**at]));
            }
        }
        for _ in 0..WIDER {
            if known.len() > MOST_NAMES {
                return false;
            }
            let hangs_on = self.worked_out_of(&known);
            let known_names = || known.iter().map(|at| self.declared[*at].0);
            let constant = known_names().any(|name| given.of_constants.has(name));
            let about: Vec<usize> = (0..facts.len())
                .filter(|k| {
                    let (fact, reads) = &facts[*k];
                    // What it says of the language is so of all.
                    let touches = || match given.rules.get(*fact) {
                        Some(rule) if !constant => known_names().any(|name| rule.has(name)),
                        _ => !reads.is_disjoint(&hangs_on),
                    };
                    self.path[*k] || (!self.defines[*k] && (reads.is_empty() || touches()))
                })
                .collect();
            if let (Some(mut said), Some(goal)) = (self.at_worst(&about, &known), parse(goal)) {
                said.push(goal);
                if self.has_model(&known, &said, FEW) {
                    return true;
                }
            }
            let before = known.len();
            for k in about {
                known.extend(facts[k].1.iter().filter(|at| self.free[**at]));
            }
            if known.len() == before {
                return false;
            }
        }
        false
    }

    /// Whether what is given may be as all facts say, whatever the rest is.
    fn is_kept(&self) -> bool {
        let known = (0..self.declared.len())
            .filter(|at| self.free[*at])
            .collect();
        let all: Vec<usize> = (0..self.facts.len())
            .filter(|k| !self.defines[*k])
            .collect();
        self.at_worst(&all, &known)
            .is_some_and(|said| self.has_model(&known, &said, KEPT))
    }

    /// The `known` names, and those that are worked out from them.
    fn worked_out_of(&self, known: &HashSet<usize>) -> HashSet<usize> {
        let mut all = known.clone();
        let mut left: Vec<usize> = (0..self.facts.len()).filter(|k| self.defines[*k]).collect();
        loop {
            let before = left.len();
            left.retain(|k| {
                let reads = &self.facts[*k].1;
                let does = !reads.is_disjoint(&all);
                if does {
                    all.extend(reads.iter().filter(|at| !self.free[**at]));
                }
                !does
            });
            if left.len() == before {
                return all;
            }
        }
    }

    /// The facts at `which`, each with what reads more than the `known` names taken for
    /// the worst. `None` where one is false then.
    fn at_worst(&self, which: &[usize], known: &HashSet<usize>) -> Option<Vec<S>> {
        let worst = Worst {
            script: self,
            known: &self.with_defined(known),
        };
        let mut said = Vec::new();
        for k in which {
            let fact = worst.of(&parse(self.facts[*k].0)?, true);
            if fact == sure(false) {
                return None;
            }
            if fact != sure(true) {
                said.push(fact);
            }
        }
        Some(said)
    }

    /// Whether some values of the `known` names are as is `said`: found in `budget` steps.
    fn has_model(&self, known: &HashSet<usize>, said: &[S], budget: u32) -> bool {
        let mut script = String::new();
        let known = self.with_defined(known);
        for (at, (_, line, _)) in self.declared.iter().enumerate() {
            if known.contains(&at) {
                let _ = writeln!(script, "{line}");
            }
        }
        for (_, line) in &self.of_language {
            let _ = writeln!(script, "{line}");
        }
        let equations = (self.equations.iter())
            .filter(|(at, _)| known.contains(at))
            .map(|(at, fact)| match parse(fact)? {
                S::List(mut parts) => Some((self.declared[*at].0, parts.pop()?)),
                S::Atom(_) => None,
            })
            .collect::<Option<Vec<(&str, S)>>>();
        let Some(equations) = equations else {
            return false;
        };
        let positions = Positions::of(equations.iter().cloned().collect());
        let mut all = String::new();
        for (name, term) in &equations {
            let _ = writeln!(all, "(assert (= {name} {}))", print(&positions.each(term)));
        }
        for fact in said {
            let _ = writeln!(all, "(assert {})", print(&positions.each(fact)));
        }
        if self.of_language.iter().any(|(name, _)| all.contains(name)) {
            for fact in &self.language_facts {
                let _ = writeln!(script, "(assert {fact})");
            }
        }
        script.push_str(&all);
        let script = grounded(&script).unwrap_or(script);
        z3::with_z3_config(&z3::Config::new(), || {
            let solver = z3::Solver::new();
            let mut limits = limits_of(budget);
            limits.set_u32("mbqi.max_iterations", MOST_MODELS);
            solver.set_params(&limits).is_ok()
                && load(&solver, script)
                && solver.check() == z3::SatResult::Sat
        })
    }
}

/// Reads a fact with what reads more than the `known` names taken for the worst.
struct Worst<'r, 's> {
    script: &'r Script<'s>,
    known: &'r HashSet<usize>,
}

impl Worst<'_, '_> {
    /// What implies `s` whatever the rest is; where it is not `wanted`, what `s`
    /// implies then.
    fn of(&self, s: &S, wanted: bool) -> S {
        if self.is_known(s) {
            return s.clone();
        }
        let S::List(parts) = s else {
            return sure(!wanted);
        };
        let Some((S::Atom(op), parts)) = parts.split_first() else {
            return sure(!wanted);
        };
        let each = |parts: &[S], wanted: bool| -> Vec<S> {
            parts.iter().map(|part| self.of(part, wanted)).collect()
        };
        match (op.as_str(), parts) {
            ("and", _) => joined(each(parts, wanted), true),
            ("or", _) => joined(each(parts, wanted), false),
            ("not", [one]) => opposite(self.of(one, !wanted)),
            ("=>", [first @ .., last]) => {
                let mut either: Vec<S> = each(first, !wanted).into_iter().map(opposite).collect();
                either.push(self.of(last, wanted));
                joined(either, false)
            }
            ("ite", [test, then, otherwise]) => {
                let sides = vec![self.of(then, wanted), self.of(otherwise, wanted)];
                match self.is_known(test) {
                    true => S::List(
                        [word("ite"), test.clone()]
                            .into_iter()
                            .chain(sides)
                            .collect(),
                    ),
                    // Either side, whichever is worse.
                    false => joined(sides, wanted),
                }
            }
            ("!", [said, ..]) => self.of(said, wanted),
            // Of each position, or of one.
            ("forall" | "exists", [bound, said]) => match self.of(said, wanted) {
                s if s == sure(true) || s == sure(false) => s,
                s => S::List(vec![word(op), bound.clone(), s]),
            },
            _ => sure(!wanted),
        }
    }

    /// Whether `s` reads the known names alone. One that is not declared is a position
    /// that is bound, or a word of the language or the solver.
    fn is_known(&self, s: &S) -> bool {
        match s {
            S::Atom(atom) => {
                (self.script.at.get(atom.as_str())).is_none_or(|at| self.known.contains(at))
            }
            S::List(parts) => parts.iter().all(|part| self.is_known(part)),
        }
    }
}

fn opposite(s: S) -> S {
    match s {
        s if s == sure(true) => sure(false),
        s if s == sure(false) => sure(true),
        s => S::List(vec![word("not"), s]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DECLARED: &str = "(declare-const |status| Int)\n(declare-const |n| Int)\n\
        (declare-const |made| Int)\n(declare-const |unknown| Int)\n(declare-const |other| Int)\n\
        (declare-const |count(a)| Int)\n(declare-fun |a[]| (Int) Int)\n\
        (assert (and (<= 0 |status|) (< |status| 3)))\n";

    /// Whether that `status` is 0 has plainly no proof by `facts`, where `rules` are
    /// those of them that read `n` and `a` alone, and `defined` define `made`.
    fn is_open(facts: &[&str], rules: &[&str], defined: &[&str]) -> bool {
        let of_values = ["|status|", "|n|", "|other|", "|count(a)|"].map(str::to_string);
        let names = Names {
            of_values: of_values.into(),
            of_lists: vec!["a".to_string()],
        };
        let reads = Rc::new(Names {
            of_values: ["|n|".to_string()].into(),
            of_lists: vec!["a".to_string()],
        });
        let given = Given {
            names,
            rules: (rules.iter())
                .map(|rule| (rule.to_string(), reads.clone()))
                .collect(),
            ..Given::default()
        };
        let mut script = DECLARED.to_string();
        for fact in defined.iter().chain(facts).chain(rules) {
            let _ = writeln!(script, "(assert {fact})");
        }
        script.push_str("(assert (not (= |status| 0)))\n");
        let defined = defined.iter().map(|fact| fact.to_string()).collect();
        let path: Vec<String> = facts.iter().map(|fact| fact.to_string()).collect();
        Script::of(&script, &given, &defined, &path).is_open(&given)
    }

    #[test]
    fn what_nothing_says_is_open() {
        assert!(is_open(&[], &[], &[]));
        assert!(is_open(&["(< 3 |n|)"], &[], &[]));
        assert!(is_open(&["(=> (= |status| 1) (< 3 |n|))"], &[], &[]));
        assert!(is_open(&["(not (= |status| 1))"], &[], &[]));
        // Whatever is worked out, and whatever a rule on something else says.
        assert!(is_open(&[], &[], &["(= |made| (+ |status| 1))"]));
        assert!(is_open(&[], &["(= |made| (+ |n| 1))"], &[]));
    }

    #[test]
    fn what_follows_in_whatever_way_is_not() {
        assert!(!is_open(&["(= |status| 0)"], &[], &[]));
        assert!(!is_open(&["(< |status| 1)"], &[], &[]));
        // Through another value, however many are between.
        assert!(!is_open(
            &["(=> (< 0 |status|) (< |n| 3))", "(< 5 |n|)"],
            &[],
            &[]
        ));
        let through = [
            "(<= |status| |n|)",
            "(<= |n| |other|)",
            "(<= |other| |count(a)|)",
        ];
        assert!(!is_open(
            &[&through[..], &["(<= |count(a)| 0)"]].concat(),
            &[],
            &[]
        ));
        // Through what is worked out.
        let made = "(= |made| (+ |status| 1))";
        assert!(!is_open(&["(< |made| 2)"], &[], &[made]));
        assert!(!is_open(&["(< |made| |n|)", "(< |n| 3)"], &[], &[made]));
        // Through the items of a list.
        let each = "(forall ((|p| Int)) (=> (and (<= 0 |p|) (<= |p| (- |count(a)| 1))) (= (|a[]| |p|) 0)))";
        let first = ["(<= 1 |count(a)|)", "(= |status| (|a[]| 0))"];
        assert!(!is_open(&[&first[..], &[each]].concat(), &[], &[]));
        // Where a test that nobody knows may tell.
        assert!(!is_open(&["(=> (= |unknown| 1) (= |status| 0))"], &[], &[]));
    }

    #[test]
    fn where_no_run_comes_nothing_is_open() {
        // What leads there reads nothing that the goal does.
        assert!(!is_open(&["(< |n| 5)"], &["(< 10 |n|)"], &[]));
        assert!(!is_open(&["(< |n| 5)", "(< 10 |n|)"], &[], &[]));
        assert!(is_open(&["(< |n| 5)"], &["(< 3 |n|)"], &[]));
        // Whether a test of what is worked out may hold is not told.
        assert!(!is_open(&["(< |made| 5)"], &[], &[]));
        // What the body needed there is no test, only where it was needed.
        let path = ["(< |n| 5)", "(< |n| 9)"].map(str::to_string);
        let mut given = Given::default();
        given.needs(&path);
        assert_eq!(given.tested(&path), HashSet::from(["(< |n| 5)"]));
        assert_eq!(given.tested(&path[1..]), HashSet::from(["(< |n| 9)"]));
    }

    #[test]
    fn rules_can_be_kept_where_an_example_does_whatever_the_rest_is() {
        let given = Given {
            names: Names {
                of_values: ["|n|".to_string(), "|status|".to_string()].into(),
                of_lists: Vec::new(),
            },
            ..Given::default()
        };
        let is_kept = |facts: &[&str]| {
            let mut script = DECLARED.to_string();
            for fact in facts {
                let _ = writeln!(script, "(assert {fact})");
            }
            Script::of(&script, &given, &HashSet::new(), &[]).is_kept()
        };
        assert!(is_kept(&["(< 3 |n|)", "(=> (< |n| 3) (= |made| 1))"]));
        assert!(!is_kept(&["(< 3 |n|)", "(< |n| 3)"]));
        assert!(!is_kept(&["(< 3 |n|)", "(= |made| 1)"]));
        assert!(!is_kept(&["(=> (< 3 |n|) (= |made| 1))", "(< 5 |n|)"]));
    }
}
