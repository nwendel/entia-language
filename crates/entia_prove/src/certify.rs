//! Proofs re-checked by Lean (SPEC.md §7.48, V5).
//!
//! Every obligation the solver proved is a script that it found to have no
//! model. With `--certify` the dev tool states each such script again as a
//! Lean theorem (`False` from the script's assertions, for all values of
//! its constants and functions) and has Lean prove it. Lean's kernel checks
//! the proof, so a wrong answer of the solver cannot let a program through.
//!
//! The statement is a word-for-word reading of the script (this module's
//! [`statement`], which stays trusted, as the scripts themselves are). The
//! proof is not trusted at all: it may name existentials, add instances and
//! use lemmas proved in the same file, because Lean checks all of it.
//!
//! What a script may use is what the prover writes: `Int`, `Bool` and
//! `Real` constants, functions from `Int`, `+ - *`, `div` and `mod`,
//! comparisons, `and or not => ite = distinct`, `forall`/`exists` and `!`
//! annotations. Anything else cannot be stated, and the obligation is then
//! not re-checked (`E0314`).

#[path = "instances.rs"]
mod instances;

use entia_diagnostics::{Code, Diagnostic, Rule, Span};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

/// The Lean release the theorems are written for; `proofs/lean-toolchain`
/// pins the same one (a test checks that).
pub const LEAN_VERSION: &str = "4.24.0";

/// `proved` without what no other proof rests on: where an `if` ends, more is
/// proved than what comes after it turns out to need (SPEC.md §7.19.8), and
/// Lean checks what the program relies on. A proof rests on such a fact when
/// the assertion that says it is among those the solver needs
/// ([`core`]); one whose assertion cannot be told in the script is taken to
/// be needed. The others are taken out of its script: Lean is given no fact
/// that it does not check too.
pub fn relied_on(mut proved: Vec<Proved>) -> Vec<Proved> {
    let mut gives: HashMap<(u64, usize), usize> = HashMap::new();
    for (i, p) in proved.iter().enumerate() {
        if let Some(s) = &p.settling
            && let Some(fact) = s.gives
        {
            gives.insert((s.reading, fact), i);
        }
    }
    let mut needed = vec![false; proved.len()];
    let mut next: Vec<usize> = Vec::new();
    for (i, p) in proved.iter().enumerate() {
        if p.settling.as_ref().is_none_or(|s| s.gives.is_none()) {
            needed[i] = true;
            next.push(i);
        }
    }
    // The solver goes through them on every processor, those that only a
    // proof found needed in the turn after it.
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get());
    while !next.is_empty() {
        let at = std::sync::atomic::AtomicUsize::new(0);
        let found = std::sync::Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for _ in 0..workers.min(next.len()) {
                scope.spawn(|| {
                    while let Some(&i) =
                        next.get(at.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                    {
                        let on = rests_on(&proved[i]);
                        found.lock().expect("no reader panicked").push((i, on));
                    }
                });
            }
        });
        next.clear();
        for (at, on) in found.into_inner().expect("no reader panicked") {
            for fact in on.facts {
                if let Some(&i) = gives.get(&fact)
                    && !std::mem::replace(&mut needed[i], true)
                {
                    next.push(i);
                }
            }
            if let Some(script) = on.script {
                proved[at].script = script;
            }
        }
    }
    (proved.into_iter().zip(needed))
        .filter_map(|(p, needed)| needed.then_some(p))
        .collect()
}

/// What a proof needs of what was proved where `if`s end.
#[derive(Default)]
struct RestsOn {
    /// The facts, each by its reading and which it is there.
    facts: Vec<(u64, usize)>,
    /// Its script without the others, where it said some.
    script: Option<String>,
}

fn rests_on(p: &Proved) -> RestsOn {
    let Some(settling) = p.settling.as_ref().filter(|s| !s.rests_on.is_empty()) else {
        return RestsOn::default();
    };
    let asserted = |script: &str| -> Option<Vec<String>> {
        let commands = parse(script).ok()?;
        let of = commands.iter().filter(|c| is_assertion(c)).map(text);
        Some(of.collect())
    };
    let read = asserted(&p.script).zip(core(&p.script));
    let mut out = RestsOn::default();
    // The assertions that say a fact which is not needed.
    let mut without: HashSet<usize> = HashSet::new();
    for (line, fact) in &settling.rests_on {
        let said: Vec<usize> = match (&read, asserted(line)) {
            (Some((all, _)), Some(line)) => {
                (0..all.len()).filter(|&k| line.contains(&all[k])).collect()
            }
            _ => Vec::new(),
        };
        let needs = |k: &usize| (read.as_ref()).is_none_or(|(_, core)| core.contains(k));
        match said.is_empty() || said.iter().any(needs) {
            true => out.facts.push((settling.reading, *fact)),
            false => without.extend(said),
        }
    }
    if !without.is_empty()
        && let Ok(commands) = parse(&p.script)
    {
        let mut script = String::new();
        let mut k = 0;
        for command in &commands {
            let assertion = is_assertion(command);
            if !(assertion && without.contains(&k)) {
                let _ = writeln!(script, "{}", text(command));
            }
            k += usize::from(assertion);
        }
        out.script = Some(script);
    }
    out
}

/// Whether the solver needs no more of `script` ([`core`]) than what tests
/// `most` conditions: Lean may go through both sides of each.
pub(crate) fn tests_few(script: &str, most: usize) -> bool {
    fn tests(e: &S, out: &mut HashSet<String>) {
        let S::List(items) = e else { return };
        if let [S::Atom(head), cond, _, _] = items.as_slice()
            && head == "ite"
        {
            out.insert(text(cond));
        }
        items.iter().for_each(|e| tests(e, out));
    }
    let Ok(commands) = parse(script) else {
        return false;
    };
    let asserted: Vec<HashSet<String>> = (commands.iter().filter(|c| is_assertion(c)))
        .map(|c| {
            let mut out = HashSet::new();
            tests(c, &mut out);
            out
        })
        .collect();
    let few = |core: &[usize]| {
        let tested: HashSet<&String> = core.iter().flat_map(|&k| &asserted[k]).collect();
        tested.len() <= most
    };
    // Made no smaller than it takes to know: one that tests nothing does not
    // count, and once those that are needed test more it is not few.
    let only = Smaller {
        tries: &|k| !asserted[k].is_empty(),
        known: &|core, needed| few(core) || !few(needed),
    };
    core_made(script, Some(only)).is_some_and(|core| few(&core))
}

/// How much smaller a core is made that is not made as small as it can be.
struct Smaller<'a> {
    /// Whether leaving out an assertion is tried.
    tries: &'a (dyn Fn(usize) -> bool + Send + Sync),
    /// Whether enough is known of the core so far, and of those in it that are
    /// known to be needed.
    known: &'a (dyn Fn(&[usize], &[usize]) -> bool + Send + Sync),
}

/// Whether the command `c` of a script asserts something.
fn is_assertion(c: &S) -> bool {
    matches!(c, S::List(items) if matches!(items.first(), Some(S::Atom(h)) if h == "assert"))
}

/// The budget of one proof, in Lean's heartbeats (thousands): like the
/// solver's resource limit, the same on every machine.
pub const HEARTBEATS: u32 = 400_000;

/// One obligation the solver proved, and where it was asked.
#[derive(Debug, Clone)]
pub struct Proved {
    pub path: String,
    pub span: Span,
    /// What was proved, as the diagnostics of the prover say it (`the
    /// invariant `positive` of `Money``).
    pub what: String,
    pub rule: Option<Rule>,
    /// The solver's script: its assertions have no model.
    pub script: String,
    /// What it has to do with others of a body whose `if`s are settled one by
    /// one (SPEC.md §7.19.8).
    pub(crate) settling: Option<Settling>,
}

/// How a proof of a body whose `if`s are settled one by one rests on the
/// others of the same reading.
#[derive(Debug, Clone)]
pub(crate) struct Settling {
    pub(crate) reading: u64,
    /// Which of the facts where an `if` ended it proves, when it proves one.
    pub(crate) gives: Option<usize>,
    /// The lines of the script that say such facts, and which they say.
    pub(crate) rests_on: Vec<(String, usize)>,
}

thread_local! {
    /// The obligations proved since [`collect`] began, when it has.
    static PROVED: RefCell<Option<Vec<Proved>>> = const { RefCell::new(None) };
}

/// Notes an obligation the solver proved, when they are being collected.
pub(crate) fn record(path: &str, span: Span, what: &str, rule: Option<&Rule>, script: &str) {
    keep(path, span, what, rule, script, None);
}

/// [`record`], for a proof of a body whose `if`s are settled one by one.
pub(crate) fn record_settling(
    path: &str,
    span: Span,
    what: &str,
    script: &str,
    settling: Settling,
) {
    keep(path, span, what, None, script, Some(settling));
}

fn keep(
    path: &str,
    span: Span,
    what: &str,
    rule: Option<&Rule>,
    script: &str,
    settling: Option<Settling>,
) {
    PROVED.with(|p| {
        if let Some(list) = p.borrow_mut().as_mut() {
            list.push(Proved {
                path: path.to_string(),
                span,
                what: what.to_string(),
                rule: rule.cloned(),
                script: script.to_string(),
                settling,
            });
        }
    });
}

/// Runs `prove` and gives what it says with every obligation it proved.
pub fn collect<T>(prove: impl FnOnce() -> T) -> (T, Vec<Proved>) {
    PROVED.with(|p| *p.borrow_mut() = Some(Vec::new()));
    let out = prove();
    let proved = PROVED.with(|p| p.borrow_mut().take().unwrap_or_default());
    (out, proved)
}

/// Runs `ask` for its answer alone: what it proves is not kept.
pub(crate) fn aside<T>(ask: impl FnOnce() -> T) -> T {
    let kept = PROVED.with(|p| p.borrow_mut().take());
    let out = ask();
    PROVED.with(|p| *p.borrow_mut() = kept);
    out
}

// ---- reading a script ----------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum S {
    Atom(String),
    List(Vec<S>),
}

fn parse(text: &str) -> Result<Vec<S>, String> {
    let mut stack: Vec<Vec<S>> = vec![Vec::new()];
    let mut chars = text.chars().peekable();
    while let Some(&c) = chars.peek() {
        match c {
            ';' => {
                while chars.peek().is_some_and(|&c| c != '\n') {
                    chars.next();
                }
            }
            '(' => {
                chars.next();
                stack.push(Vec::new());
            }
            ')' => {
                chars.next();
                let list = stack.pop().ok_or("unbalanced `)`")?;
                stack
                    .last_mut()
                    .ok_or("unbalanced `)`")?
                    .push(S::List(list));
            }
            '|' => {
                chars.next();
                let mut atom = String::from("|");
                loop {
                    match chars.next() {
                        Some('|') => break,
                        Some(c) => atom.push(c),
                        None => return Err("unclosed `|`".into()),
                    }
                }
                atom.push('|');
                stack.last_mut().expect("stack").push(S::Atom(atom));
            }
            c if c.is_whitespace() => {
                chars.next();
            }
            _ => {
                let mut atom = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_whitespace() || c == '(' || c == ')' || c == ';' {
                        break;
                    }
                    atom.push(c);
                    chars.next();
                }
                stack.last_mut().expect("stack").push(S::Atom(atom));
            }
        }
    }
    match stack.len() {
        1 => Ok(stack.pop().expect("one")),
        _ => Err("unbalanced `(`".into()),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Sort {
    Int,
    Bool,
    Real,
}

impl Sort {
    fn read(s: &S) -> Result<Sort, String> {
        match s {
            S::Atom(a) if a == "Int" => Ok(Sort::Int),
            S::Atom(a) if a == "Bool" => Ok(Sort::Bool),
            S::Atom(a) if a == "Real" => Ok(Sort::Real),
            other => Err(format!("the sort {other:?}")),
        }
    }

    /// `Real` is read as `Rat`: every `Decimal` a program has is a
    /// fraction, so what holds for every fraction is what is needed.
    fn lean(self) -> &'static str {
        match self {
            Sort::Int => "Int",
            Sort::Bool => "Prop",
            Sort::Real => "Rat",
        }
    }
}

/// A Lean name for a symbol of the script.
fn name(symbol: &str) -> Result<String, String> {
    let bare = symbol
        .strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(symbol);
    if bare.contains('«') || bare.contains('»') || bare.is_empty() {
        return Err(format!("the name {symbol}"));
    }
    Ok(format!("«{bare}»"))
}

fn integer(a: &str) -> Option<&str> {
    (!a.is_empty() && a.bytes().all(|b| b.is_ascii_digit())).then_some(a)
}

/// A decimal literal (`12.50`) as a fraction in lowest terms.
fn decimal(a: &str) -> Option<(u128, u128)> {
    let (whole, part) = a.split_once('.')?;
    if integer(whole).is_none() || integer(part).is_none() {
        return None;
    }
    let mut num: u128 = format!("{whole}{part}").parse().ok()?;
    let mut den: u128 = 10u128.checked_pow(part.len() as u32)?;
    let (mut x, mut y) = (num, den);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    if x > 1 {
        num /= x;
        den /= x;
    }
    Some((num, den))
}

/// Whether an expression has a name in it, bound there or not.
fn mentions(e: &S, name: &str) -> bool {
    match e {
        S::Atom(a) => a == name,
        S::List(items) => items.iter().any(|i| mentions(i, name)),
    }
}

/// A bound variable: its name in the script, its sort, and what it stands
/// for when an instance is written (`None`: itself).
#[derive(Clone)]
struct Bound {
    symbol: String,
    sort: Sort,
    value: Option<String>,
}

#[derive(Default)]
struct Reader {
    symbols: BTreeMap<String, (Vec<Sort>, Sort)>,
    /// Closed existentials named in the proof: (the existential with its
    /// bound names normalized, the Lean name, the existential).
    named: Vec<(S, String, S)>,
    /// Name them: false while the statement is written.
    naming: bool,
    /// Existentials an `if` tests that read positions bound around them,
    /// named as predicates of those positions (a `{tested}` try): `grind`
    /// does not see that two `if`s test the same one otherwise.
    tested: Vec<Tested>,
    /// Name those too.
    naming_tested: bool,
    /// Inside the condition of an `if`.
    condition: bool,
    /// Products of two terms, for their signs, each stated for every
    /// position it reads ([`Reader::positions`]).
    products: BTreeSet<(Vec<Sort>, String, String, Sort)>,
    /// Products of a term and a fraction `n / d`: (its positions, the
    /// term, `d`).
    fractions: BTreeSet<(Vec<Sort>, String, u128)>,
    /// `div` and `mod` by a term that is not a number: (its positions,
    /// dividend, divisor).
    divisions: BTreeSet<(Vec<Sort>, String, String)>,
    /// Comparisons of numbers, each read both ways (as it is and as its
    /// negation): what is at least 0 when it holds.
    slacks: Vec<Slack>,
    /// The constants and functions read by a product of two terms that
    /// are not numbers (it is not linear).
    nonlinear: BTreeSet<String>,
}

/// An existential of [`Reader::tested`].
struct Tested {
    /// The existential under its positions, bound names normalized.
    key: S,
    name: String,
    /// The positions it reads: their names in the script and sorts.
    positions: Vec<(String, Sort)>,
    existential: S,
}

impl Tested {
    /// The type of its predicate.
    fn lean(&self) -> String {
        let positions = self.positions.iter();
        let arrows: String = positions
            .map(|(_, sort)| format!("{} → ", sort.lean()))
            .collect();
        format!("{arrows}Prop")
    }
}

/// A comparison `lo ≤ hi` (or `lo < hi` when strict) that one of the
/// script's comparisons, or its negation, says: `hi - lo` is then at least
/// 0. Products of two of them are the steps of a proof that a product is
/// large or small (as `side > 2` gives `(side - 3) * (side - 3) ≥ 0`).
#[derive(Clone, PartialEq)]
struct Slack {
    lo: String,
    hi: String,
    /// The same as the script writes them.
    lo_e: S,
    hi_e: S,
    strict: bool,
    sort: Sort,
    /// The comparison it comes from, and whether it is its negation.
    from: String,
    negated: bool,
    /// The constants and functions it reads.
    symbols: BTreeSet<String>,
    /// The positions it reads, by their names in the script.
    positions: Vec<(String, Sort)>,
}

/// The name the `k`th position of a fact is given where the fact is stated
/// for every position it reads.
fn position(k: usize) -> String {
    format!("«at {k}»")
}

/// `(at 0 : Int) (at 1 : Int) ...`, each with a space before it.
fn position_binders(sorts: &[Sort], of: impl Fn(usize) -> String) -> String {
    sorts
        .iter()
        .enumerate()
        .map(|(k, s)| format!(" ({} : {})", of(k), s.lean()))
        .collect()
}

impl Reader {
    /// The existential `e` an `if` tests, under the bound names `env`: its
    /// predicate ([`Reader::tested`]) at the positions it reads.
    fn tested_at(&mut self, e: &S, env: &mut Vec<Bound>) -> Result<String, String> {
        let S::List(items) = e else {
            return Err("an existential of another form".into());
        };
        let [_, S::List(vars), body] = items.as_slice() else {
            return Err("an existential of another form".into());
        };
        let mut positions: Vec<(String, Sort)> = Vec::new();
        for (i, b) in env.iter().enumerate() {
            let hidden = env[i + 1..].iter().any(|later| later.symbol == b.symbol);
            if !hidden && mentions(e, &b.symbol) {
                positions.push((b.symbol.clone(), b.sort));
            }
        }
        let bound = positions
            .iter()
            .map(|(p, _)| S::List(vec![S::Atom(p.clone()), S::Atom(String::new())]))
            .collect();
        let key = normalized(&S::List(vec![
            S::Atom("exists".into()),
            S::List(bound),
            e.clone(),
        ]));
        let sorts = |p: &[(String, Sort)]| p.iter().map(|(_, s)| *s).collect::<Vec<_>>();
        let known = self
            .tested
            .iter()
            .find(|t| t.key == key && sorts(&t.positions) == sorts(&positions));
        let n = match known {
            Some(t) => t.name.clone(),
            None => {
                let n = format!("«∃at {}»", self.tested.len());
                self.tested.push(Tested {
                    key,
                    name: n.clone(),
                    positions: positions.clone(),
                    existential: e.clone(),
                });
                // What its body multiplies and compares is read too.
                let depth = env.len();
                for v in vars {
                    if let S::List(pair) = v
                        && let [S::Atom(symbol), sort] = pair.as_slice()
                    {
                        env.push(Bound {
                            symbol: symbol.clone(),
                            sort: Sort::read(sort)?,
                            value: None,
                        });
                    }
                }
                let read = self.term(body, env);
                env.truncate(depth);
                read?;
                n
            }
        };
        let at = positions
            .iter()
            .map(|(p, _)| name(p))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(format!("({n} {})", at.join(" ")))
    }

    /// The positions (bound variables that stand for themselves) that
    /// `parts` read, outermost first, and `parts` with each given the name
    /// [`position`] gives it: the same fact read under two quantifiers is
    /// then one.
    fn positions(env: &[Bound], parts: &[&String]) -> (Vec<(String, Sort)>, Vec<String>) {
        let mut parts: Vec<String> = parts.iter().map(|p| (*p).clone()).collect();
        let mut out = Vec::new();
        for (i, b) in env.iter().enumerate() {
            let hidden = env[i + 1..].iter().any(|later| later.symbol == b.symbol);
            let Some(n) = name(&b.symbol)
                .ok()
                .filter(|_| b.value.is_none() && !hidden)
            else {
                continue;
            };
            if parts.iter().any(|p| p.contains(&n)) {
                for p in &mut parts {
                    *p = p.replace(&n, &position(out.len()));
                }
                out.push((b.symbol.clone(), b.sort));
            }
        }
        (out, parts)
    }

    /// The script's constants and functions that `e` reads.
    fn symbols_of(&self, e: &S, out: &mut BTreeSet<String>) {
        match e {
            S::Atom(a) => {
                if self.symbols.contains_key(a) {
                    out.insert(a.clone());
                }
            }
            S::List(items) => {
                for i in items {
                    self.symbols_of(i, out);
                }
            }
        }
    }

    fn lookup<'a>(&'a self, symbol: &str, env: &'a [Bound]) -> Option<(&'a [Sort], Sort)> {
        if let Some(b) = env.iter().rev().find(|b| b.symbol == symbol) {
            return Some((&[], b.sort));
        }
        self.symbols.get(symbol).map(|(a, r)| (a.as_slice(), *r))
    }

    fn sort(&self, e: &S, env: &[Bound]) -> Result<Sort, String> {
        match e {
            S::Atom(a) if a == "true" || a == "false" => Ok(Sort::Bool),
            S::Atom(a) if integer(a).is_some() => Ok(Sort::Int),
            S::Atom(a) if decimal(a).is_some() => Ok(Sort::Real),
            S::Atom(a) => self
                .lookup(a, env)
                .map(|(_, r)| r)
                .ok_or_else(|| format!("the symbol {a}")),
            S::List(items) => {
                let Some(S::Atom(head)) = items.first() else {
                    return Err("an application without a name".into());
                };
                match head.as_str() {
                    "and" | "or" | "not" | "=>" | "<" | "<=" | ">" | ">=" | "=" | "distinct"
                    | "forall" | "exists" => Ok(Sort::Bool),
                    "div" | "mod" => Ok(Sort::Int),
                    "+" | "-" | "*" => self.sort(items.get(1).ok_or("an empty sum")?, env),
                    "ite" => self.sort(items.get(2).ok_or("a short `ite`")?, env),
                    "!" => self.sort(items.get(1).ok_or("an empty `!`")?, env),
                    _ => self
                        .lookup(head, env)
                        .map(|(_, r)| r)
                        .ok_or_else(|| format!("the function {head}")),
                }
            }
        }
    }

    fn term(&mut self, e: &S, env: &mut Vec<Bound>) -> Result<String, String> {
        let items = match e {
            S::Atom(a) if a == "true" => return Ok("True".into()),
            S::Atom(a) if a == "false" => return Ok("False".into()),
            S::Atom(a) if integer(a).is_some() => return Ok(format!("({a} : Int)")),
            S::Atom(a) => {
                if let Some((num, den)) = decimal(a) {
                    return Ok(match den {
                        1 => format!("({num} : Rat)"),
                        _ => format!("(({num} : Rat) / {den})"),
                    });
                }
                if let Some(b) = env.iter().rev().find(|b| &b.symbol == a) {
                    return match &b.value {
                        Some(v) => Ok(v.clone()),
                        None => name(a),
                    };
                }
                if self.symbols.contains_key(a) {
                    return name(a);
                }
                return Err(format!("the symbol {a}"));
            }
            S::List(items) => items,
        };
        let Some(S::Atom(head)) = items.first() else {
            return Err("an application without a name".into());
        };
        let args = &items[1..];
        let joined = |r: &mut Reader, env: &mut Vec<Bound>, op: &str| -> Result<String, String> {
            let parts = args
                .iter()
                .map(|a| r.term(a, env))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!("({})", parts.join(op)))
        };
        match head.as_str() {
            "!" => self.term(args.first().ok_or("an empty `!`")?, env),
            "forall" | "exists" => {
                let [S::List(vars), body] = args else {
                    return Err(format!("a `{head}` of another form"));
                };
                // Closed wherever it stands: it reads no position bound
                // around it.
                let closed = |e: &S| {
                    env.iter()
                        .all(|b| b.value.is_some() || !mentions(e, &b.symbol))
                };
                if head == "exists" && self.naming && closed(e) {
                    let key = normalized(e);
                    if let Some((_, n, _)) = self.named.iter().find(|(k, _, _)| *k == key) {
                        return Ok(n.clone());
                    }
                    let n = format!("«∃{}»", self.named.len());
                    self.named.push((key, n.clone(), e.clone()));
                    // What its body multiplies and compares is read too.
                    let depth = env.len();
                    for v in vars {
                        if let S::List(pair) = v
                            && let [S::Atom(symbol), sort] = pair.as_slice()
                        {
                            env.push(Bound {
                                symbol: symbol.clone(),
                                sort: Sort::read(sort)?,
                                value: None,
                            });
                        }
                    }
                    let read = self.term(body, env);
                    env.truncate(depth);
                    read?;
                    return Ok(n);
                }
                if head == "exists"
                    && self.naming_tested
                    && self.condition
                    && env
                        .iter()
                        .all(|b| b.value.is_none() || !mentions(e, &b.symbol))
                {
                    return self.tested_at(e, env);
                }
                let mut binders = Vec::new();
                let depth = env.len();
                for v in vars {
                    let S::List(pair) = v else {
                        return Err("a bound variable of another form".into());
                    };
                    let [S::Atom(symbol), sort] = pair.as_slice() else {
                        return Err("a bound variable of another form".into());
                    };
                    let sort = Sort::read(sort)?;
                    binders.push(format!("({} : {})", name(symbol)?, sort.lean()));
                    env.push(Bound {
                        symbol: symbol.clone(),
                        sort,
                        value: None,
                    });
                }
                let body = self.term(body, env);
                env.truncate(depth);
                let q = if head == "forall" { "∀" } else { "∃" };
                Ok(format!("({q} {}, {})", binders.join(" "), body?))
            }
            "and" if args.is_empty() => Ok("True".into()),
            "or" if args.is_empty() => Ok("False".into()),
            "and" => joined(self, env, " ∧ "),
            "or" => joined(self, env, " ∨ "),
            "not" => Ok(format!("(¬ {})", self.term(one(args)?, env)?)),
            "=>" => {
                let (last, before) = args.split_last().ok_or("an empty `=>`")?;
                let mut out = self.term(last, env)?;
                for a in before.iter().rev() {
                    out = format!("({} → {out})", self.term(a, env)?);
                }
                Ok(out)
            }
            "ite" => {
                let [c, a, b] = args else {
                    return Err("a short `ite`".into());
                };
                let outer = std::mem::replace(&mut self.condition, true);
                let test = self.term(c, env);
                self.condition = outer;
                Ok(format!(
                    "(if {} then {} else {})",
                    test?,
                    self.term(a, env)?,
                    self.term(b, env)?
                ))
            }
            "<" | "<=" | ">" | ">=" => {
                let op = match head.as_str() {
                    "<" => "<",
                    "<=" => "≤",
                    ">" => ">",
                    _ => "≥",
                };
                let parts = args
                    .iter()
                    .map(|a| self.term(a, env))
                    .collect::<Result<Vec<_>, _>>()?;
                let out = pairs(&parts, op)?;
                if self.naming
                    && let [a, b] = parts.as_slice()
                    && let [a_e, b_e] = args
                {
                    let sort = self.sort(&args[0], env)?;
                    let (positions, read) = Self::positions(env, &[a, b, &out]);
                    let [a, b, from] = read.as_slice() else {
                        return Err("a comparison of another form".into());
                    };
                    let mut symbols = BTreeSet::new();
                    for x in args {
                        self.symbols_of(x, &mut symbols);
                    }
                    // `a < b` and `a ≤ b`, with `>` and `≥` turned around;
                    // the negation is the other way, strict where the
                    // comparison is not.
                    let (lo, hi) = match head.as_str() {
                        "<" | "<=" => ((a, a_e), (b, b_e)),
                        _ => ((b, b_e), (a, a_e)),
                    };
                    let strict = matches!(head.as_str(), "<" | ">");
                    for (lo, hi, strict, negated) in
                        [(lo, hi, strict, false), (hi, lo, !strict, true)]
                    {
                        let slack = Slack {
                            lo: lo.0.clone(),
                            hi: hi.0.clone(),
                            lo_e: lo.1.clone(),
                            hi_e: hi.1.clone(),
                            strict,
                            sort,
                            from: from.clone(),
                            negated,
                            symbols: symbols.clone(),
                            positions: positions.clone(),
                        };
                        if matches!(sort, Sort::Int | Sort::Real)
                            && !self.slacks.iter().any(|s| {
                                (&s.lo, &s.hi, s.strict) == (&slack.lo, &slack.hi, slack.strict)
                            })
                        {
                            self.slacks.push(slack);
                        }
                    }
                }
                Ok(out)
            }
            "=" | "distinct" => {
                let first = args.first().ok_or("an empty `=`")?;
                let boolean = self.sort(first, env)? == Sort::Bool;
                let parts = args
                    .iter()
                    .map(|a| self.term(a, env))
                    .collect::<Result<Vec<_>, _>>()?;
                if head == "=" {
                    return pairs(&parts, if boolean { "↔" } else { "=" });
                }
                let mut out = Vec::new();
                for (i, a) in parts.iter().enumerate() {
                    for b in &parts[i + 1..] {
                        out.push(match boolean {
                            true => format!("(¬ ({a} ↔ {b}))"),
                            false => format!("({a} ≠ {b})"),
                        });
                    }
                }
                Ok(format!("({})", out.join(" ∧ ")))
            }
            "-" if args.len() == 1 => Ok(format!("(-{})", self.term(&args[0], env)?)),
            "+" | "-" => joined(self, env, &format!(" {head} ")),
            "*" => {
                let sort = self.sort(e, env)?;
                let parts = args
                    .iter()
                    .map(|a| self.term(a, env))
                    .collect::<Result<Vec<_>, _>>()?;
                let factors: Vec<&String> = args
                    .iter()
                    .zip(&parts)
                    .filter(|(a, _)| !is_number(a))
                    .map(|(_, p)| p)
                    .collect();
                // A factor that is an `ite` is split on instead.
                let atoms = args.iter().all(|a| is_number(a) || !is_ite(a));
                if self.naming
                    && atoms
                    && let [a, b] = factors.as_slice()
                {
                    let (positions, read) = Self::positions(env, &[a, b]);
                    let sorts = positions.iter().map(|(_, s)| *s).collect();
                    self.products
                        .insert((sorts, read[0].clone(), read[1].clone(), sort));
                    let mut symbols = BTreeSet::new();
                    for a in args.iter().filter(|a| !is_number(a)) {
                        self.symbols_of(a, &mut symbols);
                    }
                    self.nonlinear.extend(symbols);
                }
                // `x * (n / d)`: Lean's arithmetic reads `x * d⁻¹` as a
                // term of its own, so it is told that `d` of it is `x`.
                if self.naming && args.len() == 2 {
                    for (k, a) in args.iter().enumerate() {
                        if let S::Atom(a) = a
                            && let Some((_, den)) = decimal(a).filter(|(_, d)| *d > 1)
                        {
                            let (positions, read) = Self::positions(env, &[&parts[1 - k]]);
                            let sorts = positions.iter().map(|(_, s)| *s).collect();
                            self.fractions.insert((sorts, read[0].clone(), den));
                        }
                    }
                }
                Ok(format!("({})", parts.join(" * ")))
            }
            "div" | "mod" => {
                let [a, b] = args else {
                    return Err(format!("a `{head}` of another form"));
                };
                let op = if head == "div" { "/" } else { "%" };
                let x = self.term(a, env)?;
                let y = self.term(b, env)?;
                match b {
                    // SMT-LIB's `div` and `mod` are Lean's `/` and `%` on
                    // `Int` (both Euclidean) for every divisor but 0.
                    S::Atom(n) if integer(n).is_some_and(|n| n.bytes().any(|b| b != b'0')) => {
                        Ok(format!("({x} {op} {y})"))
                    }
                    // By 0 they are functions of their own.
                    _ => {
                        if self.naming {
                            let (positions, read) = Self::positions(env, &[&x, &y]);
                            let sorts = positions.iter().map(|(_, s)| *s).collect();
                            self.divisions
                                .insert((sorts, read[0].clone(), read[1].clone()));
                        }
                        Ok(format!(
                            "(if {y} = 0 then «{head} by zero» {x} else {x} {op} {y})"
                        ))
                    }
                }
            }
            _ => {
                let (arity, _) = self
                    .lookup(head, env)
                    .ok_or_else(|| format!("the function {head}"))?;
                if arity.len() != args.len() {
                    return Err(format!("{head} with {} arguments", args.len()));
                }
                let f = name(head)?;
                let parts = args
                    .iter()
                    .map(|a| self.term(a, env))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(format!("({f} {})", parts.join(" ")))
            }
        }
    }
}

fn one(args: &[S]) -> Result<&S, String> {
    match args {
        [a] => Ok(a),
        _ => Err("one argument expected".into()),
    }
}

fn is_number(e: &S) -> bool {
    match e {
        S::Atom(a) => integer(a).is_some() || decimal(a).is_some(),
        S::List(items) => {
            matches!(items.as_slice(), [S::Atom(m), x] if m == "-" && is_number(x))
        }
    }
}

fn is_ite(e: &S) -> bool {
    matches!(e, S::List(items) if matches!(items.first(), Some(S::Atom(h)) if h == "ite"))
}

fn pairs(parts: &[String], op: &str) -> Result<String, String> {
    if parts.len() < 2 {
        return Err(format!("`{op}` with one argument"));
    }
    let out: Vec<String> = parts
        .windows(2)
        .map(|w| format!("({} {op} {})", w[0], w[1]))
        .collect();
    Ok(match out.len() {
        1 => out.into_iter().next().expect("one"),
        _ => format!("({})", out.join(" ∧ ")),
    })
}

/// An expression with its bound names replaced by their depth, so that
/// two existentials that differ only in those names are one.
fn normalized(e: &S) -> S {
    fn go(e: &S, names: &mut Vec<(String, String)>) -> S {
        match e {
            S::Atom(a) => S::Atom(
                names
                    .iter()
                    .rev()
                    .find(|(n, _)| n == a)
                    .map_or_else(|| a.clone(), |(_, k)| k.clone()),
            ),
            S::List(items) => match items.as_slice() {
                [S::Atom(q), S::List(vars), body] if q == "forall" || q == "exists" => {
                    let depth = names.len();
                    let mut new_vars = Vec::new();
                    for v in vars {
                        if let S::List(pair) = v
                            && let [S::Atom(n), sort] = pair.as_slice()
                        {
                            let k = format!("#{}", names.len());
                            names.push((n.clone(), k.clone()));
                            new_vars.push(S::List(vec![S::Atom(k), sort.clone()]));
                        }
                    }
                    let body = go(body, names);
                    names.truncate(depth);
                    S::List(vec![S::Atom(q.clone()), S::List(new_vars), body])
                }
                _ => S::List(items.iter().map(|i| go(i, names)).collect()),
            },
        }
    }
    go(e, &mut Vec::new())
}

/// A script read as Lean: its binders (name, type), in order, and its
/// assertions.
struct Rendered {
    binders: Vec<(String, String)>,
    hypotheses: Vec<String>,
}

fn render(reader: &mut Reader, script: &str) -> Result<Rendered, String> {
    let mut binders = Vec::new();
    let mut asserted = Vec::new();
    for command in parse(script)? {
        let S::List(items) = &command else {
            return Err(format!("the command {command:?}"));
        };
        let Some(S::Atom(head)) = items.first() else {
            return Err("an empty command".into());
        };
        match (head.as_str(), &items[1..]) {
            ("declare-const", [S::Atom(n), sort]) => {
                let sort = Sort::read(sort)?;
                reader.symbols.insert(n.clone(), (Vec::new(), sort));
                binders.push((name(n)?, sort.lean().to_string()));
            }
            ("declare-fun", [S::Atom(n), S::List(args), sort]) => {
                let args = args.iter().map(Sort::read).collect::<Result<Vec<_>, _>>()?;
                let sort = Sort::read(sort)?;
                let ty: Vec<&str> = args.iter().map(|s| s.lean()).chain([sort.lean()]).collect();
                reader.symbols.insert(n.clone(), (args, sort));
                binders.push((name(n)?, ty.join(" → ")));
            }
            ("assert", [e]) => asserted.push(e.clone()),
            ("check-sat" | "set-option" | "set-logic" | "set-info", _) => {}
            _ => return Err(format!("the command `{head}`")),
        }
    }
    let hypotheses = asserted
        .iter()
        .map(|h| reader.term(h, &mut Vec::new()))
        .collect::<Result<Vec<_>, _>>()?;
    // `div` and `mod` by 0 are functions of their own (SMT-LIB leaves
    // them open).
    for zero in ["div by zero", "mod by zero"] {
        let n = format!("«{zero}»");
        if hypotheses.iter().any(|h| h.contains(&n)) {
            binders.push((n, "Int → Int".into()));
        }
    }
    Ok(Rendered {
        binders,
        hypotheses,
    })
}

/// The Lean theorem that says the script has no model: `name_` takes every
/// constant and function of the script and its assertions, and gives
/// `False`. With `kept`, only those of the assertions: what follows from
/// some of them follows from all. This is the trusted reading of the script.
pub fn statement(name_: &str, script: &str, kept: Option<&[usize]>) -> Result<String, String> {
    let r = render(&mut Reader::default(), script)?;
    let mut out = format!("theorem {name_}");
    for (n, ty) in &r.binders {
        let _ = write!(out, " ({n} : {ty})");
    }
    for (i, h) in r.hypotheses.iter().enumerate() {
        if kept.is_none_or(|kept| kept.contains(&i)) {
            let _ = write!(out, "\n    (h{i} : {h})");
        }
    }
    out.push_str(" :\n    False");
    Ok(out)
}

/// The theorem for one script, with its proof: a helper theorem in which
/// every closed existential is a name of its own (with its definition),
/// every product of two terms has its signs and an existential over a few
/// numbers its instances, proved by `grind`; the theorem itself is the
/// helper with each name given its existential.
pub fn theorem(index: usize, script: &str, tactic: &str) -> Result<String, String> {
    // `{core}`: only the assertions the solver needed are stated, and only
    // the named existentials they read are given their definitions and
    // instances. The rest is more for Lean to read (it takes far longer to
    // read a long theorem than to prove it) and to search, and nothing a
    // proof from the core needs.
    let kept = match tactic.contains("{core}") {
        true => core(script),
        false => None,
    };
    let main = statement(&format!("obligation{index}"), script, kept.as_deref())?;
    let mut reader = Reader {
        naming: true,
        naming_tested: tactic.contains("{tested}"),
        ..Reader::default()
    };
    let r = render(&mut reader, script)?;
    let stated: Vec<usize> = (0..r.hypotheses.len())
        .filter(|i| kept.as_ref().is_none_or(|kept| kept.contains(i)))
        .collect();
    let read = |n: &str| kept.is_none() || stated.iter().any(|&i| r.hypotheses[i].contains(n));
    let mut plain = Reader {
        symbols: reader.symbols.clone(),
        ..Reader::default()
    };
    let mut helper = format!("theorem obligation{index}Named");
    for (n, ty) in &r.binders {
        let _ = write!(helper, " ({n} : {ty})");
    }
    let mut bodies = Vec::new();
    for (_, n, e) in &reader.named {
        let _ = write!(helper, " ({n} : Prop)");
        // A name nothing reads may stand for anything.
        bodies.push(match read(n) {
            true => Some(plain.term(e, &mut Vec::new())?),
            false => None,
        });
    }
    for (i, ((_, n, _), body)) in reader.named.iter().zip(&bodies).enumerate() {
        if let Some(body) = body {
            let _ = write!(helper, "\n    (e{i} : {n} = {body})");
        }
    }
    let mut tested = Vec::new();
    for (i, t) in reader.tested.iter().enumerate() {
        let (mut binders, mut names) = (String::new(), String::new());
        let mut env = Vec::new();
        for (symbol, sort) in &t.positions {
            let n = name(symbol)?;
            let _ = write!(binders, "({n} : {}) ", sort.lean());
            let _ = write!(names, " {n}");
            env.push(Bound {
                symbol: symbol.clone(),
                sort: *sort,
                value: None,
            });
        }
        let body = plain.term(&t.existential, &mut env)?;
        let n = &t.name;
        let _ = write!(
            helper,
            "\n    ({n} : {}) (t{i} : ∀ {binders}, ({n}{names}) = {body})",
            t.lean()
        );
        tested.push(format!("(fun {binders} => {body}) (fun{names} => rfl)"));
    }
    for &i in &stated {
        let _ = write!(helper, "\n    (h{i} : {})", r.hypotheses[i]);
    }
    helper.push_str(" :\n    False := by\n");
    // Those that read positions are stated for every one, and only in a
    // products or signs pass: they are more for Lean to match.
    let signs = tactic.contains("{signs}");
    let every = signs || tactic.contains("{products}");
    let mut fact = |positions: &[Sort], proof: String| {
        let _ = match positions.is_empty() {
            true => writeln!(helper, "  have := {proof}"),
            false if every => writeln!(
                helper,
                "  have := fun{} => {proof}",
                position_binders(positions, position)
            ),
            false => Ok(()),
        };
    };
    for (positions, a, b, sort) in &reader.products {
        let (lemma, above) = match sort {
            Sort::Real => ("entiaRatSigns", "entiaRatAbove"),
            _ => ("entiaIntSigns", "entiaIntAbove"),
        };
        fact(positions, format!("{lemma} {a} {b}"));
        if signs {
            fact(positions, format!("{above} {a} {b}"));
        }
    }
    for (positions, x, d) in &reader.fractions {
        fact(positions, format!("entiaRatScale {x} {d} (by decide)"));
    }
    for (positions, x, y) in &reader.divisions {
        fact(positions, format!("entiaDivMod {x} {y}"));
    }
    let commands = parse(script)?;
    for (i, (_, n, e)) in reader.named.iter().enumerate() {
        if !read(n) {
            continue;
        }
        let mut values = instances(&mut plain, e)?;
        values.extend(outer_instances(&mut plain, e, &commands)?);
        for (value, body) in values {
            let _ = writeln!(
                helper,
                "  have : {body} → {n} := fun h => by rw [e{i}]; exact ⟨{value}, h⟩"
            );
        }
    }
    // `{subst}`: the names given back their existentials.
    let subst: String = (0..reader.named.len())
        .map(|i| format!("subst e{i}\n  "))
        .collect();
    let (lemmas, products) = if tactic.contains("{products}") {
        // A products pass never makes a theorem one that cannot be stated:
        // without its lemmas the theorem is the one before V5b.
        products(&reader, index, &r.binders).unwrap_or_default()
    } else {
        Default::default()
    };
    let witnesses = if tactic.contains("{witnesses}") {
        witnesses(&mut plain, &reader.named, &read)?
    } else {
        String::new()
    };
    let instances = match tactic.contains("{instances}") {
        true => solver_steps(&mut plain, &reader, &r, script),
        false => String::new(),
    };
    let chains = match tactic.contains("{chains}") {
        true => chains(&mut plain, &reader.named, kept.as_deref(), &commands)?,
        false => String::new(),
    };
    let reached = match tactic.contains("{reached}") {
        true => reached(&mut plain, kept.as_deref(), &commands)?,
        false => String::new(),
    };
    let places = match tactic.contains("{places}") {
        true => places(kept.as_deref(), &commands)?,
        false => String::new(),
    };
    let compared = match tactic.contains("{compared}") {
        true => {
            // The witnesses taken before it.
            let taken: Vec<usize> = (0..reader.named.len())
                .filter(|&i| !witnesses.is_empty() && read(&reader.named[i].1))
                .collect();
            compared(&mut plain, kept.as_deref(), &commands, &taken)?
        }
        false => String::new(),
    };
    let ranks = if tactic.contains("{ranks}") {
        ranks(&mut plain, &reader.named, &r, &commands)?
    } else {
        String::new()
    };
    // A test over positions that nothing stated reads.
    let unread: Vec<String> = (0..reader.tested.len())
        .filter(|&i| !read(&reader.tested[i].name))
        .map(|i| format!("t{i}"))
        .collect();
    let core = match unread.is_empty() {
        true => String::new(),
        false => format!("clear {}\n  ", unread.join(" ")),
    };
    let _ = writeln!(
        helper,
        "  {}",
        tactic
            .replace("{core}", &core)
            .replace("{compared}", &compared)
            .replace("{signs}", "")
            .replace("{tested}", "")
            .replace("{subst}", &subst)
            .replace("{witnesses}", &witnesses)
            .replace("{ranks}", &ranks)
            .replace("{chains}", &chains)
            .replace("{reached}", &reached)
            .replace("{places}", &places)
            .replace("{instances}", &instances)
            .replace("{products}", &products)
    );
    let mut proof = format!("obligation{index}Named");
    for (n, _) in &r.binders {
        let _ = write!(proof, " {n}");
    }
    for body in &bodies {
        let _ = write!(proof, " {}", body.as_deref().unwrap_or("True"));
    }
    for _ in bodies.iter().flatten() {
        proof.push_str(" rfl");
    }
    for t in &tested {
        let _ = write!(proof, " {t}");
    }
    for i in &stated {
        let _ = write!(proof, " h{i}");
    }
    Ok(format!(
        "{lemmas}{helper}\n{main} :=\n  {proof}\n\n#print axioms obligation{index}\n"
    ))
}

/// `{instances}`: the hypotheses taken apart and the instances of their
/// rules the solver's own proof takes (`instances`), as Lean steps, then
/// the hypotheses with rules cleared, so that what is left is about those
/// instances. A step that fails when the solver gives none.
fn solver_steps(plain: &mut Reader, reader: &Reader, r: &Rendered, script: &str) -> String {
    let none = "fail \"no instances\"\n  ".to_string();
    let Some(taken) = instances::take_apart(script, &reader.named) else {
        return none;
    };
    let Some(found) = instances::solver_instances(&taken.script) else {
        return none;
    };
    for (symbol, sort) in &taken.constants {
        plain.symbols.insert(symbol.clone(), (Vec::new(), *sort));
    }
    let mut out = String::new();
    for step in &taken.steps {
        let _ = write!(out, "{step}\n  ");
    }
    for instance in &found {
        let values = |vars: &[String]| -> Option<Vec<(String, S)>> {
            vars.iter()
                .map(|v| {
                    instance
                        .values
                        .iter()
                        .find(|(n, _)| n == v)
                        .map(|(n, e)| (n.clone(), e.clone()))
                })
                .collect()
        };
        if let Some((proof, vars)) = taken.rule(&instance.rule) {
            let Some(values) = values(vars) else { continue };
            let rendered: Result<Vec<String>, String> = values
                .iter()
                .map(|(_, e)| plain.term(e, &mut Vec::new()))
                .collect();
            if let Ok(rendered) = rendered {
                let _ = write!(out, "have := {proof} {}\n  ", rendered.join(" "));
            }
        } else if let Some(existential) = taken.existential(&instance.rule) {
            let key = normalized(existential);
            let Some(i) = reader.named.iter().position(|(k, _, _)| *k == key) else {
                continue;
            };
            let n = &reader.named[i].1;
            let S::List(items) = existential else {
                continue;
            };
            let [_, S::List(vars), body] = items.as_slice() else {
                continue;
            };
            let mut names = Vec::new();
            let mut sorts = Vec::new();
            for v in vars {
                if let S::List(pair) = v
                    && let [S::Atom(x), sort] = pair.as_slice()
                    && let Ok(sort) = Sort::read(sort)
                {
                    names.push(x.clone());
                    sorts.push(sort);
                }
            }
            let Some(values) = values(&names) else {
                continue;
            };
            let rendered: Result<Vec<String>, String> = values
                .iter()
                .map(|(_, e)| plain.term(e, &mut Vec::new()))
                .collect();
            let Ok(rendered) = rendered else { continue };
            let mut env: Vec<Bound> = names
                .iter()
                .zip(&sorts)
                .zip(&rendered)
                .map(|((x, sort), value)| Bound {
                    symbol: x.clone(),
                    sort: *sort,
                    value: Some(value.clone()),
                })
                .collect();
            let Ok(body) = plain.term(body, &mut env) else {
                continue;
            };
            let _ = write!(
                out,
                "have : {body} → {n} := fun h => by rw [e{i}]; exact ⟨{}, h⟩\n  ",
                rendered.join(", ")
            );
        }
    }
    let mut cleared: Vec<String> = taken
        .quantified
        .iter()
        .filter(|&&i| {
            r.hypotheses
                .get(i)
                .is_some_and(|h| h.contains("(∀ ") || h.contains("(∃ "))
        })
        .map(|i| format!("h{i}"))
        .collect();
    cleared.extend(taken.cleared.iter().cloned());
    if !cleared.is_empty() {
        let _ = write!(out, "clear {}\n  ", cleared.join(" "));
    }
    out
}

/// A rule over the items of lists inside lists, as its counterexample is
/// written: a position in `range` and one inside it, and so on, where the
/// last part does not hold.
struct Chain {
    links: Vec<(String, Sort, S)>,
    last: S,
}

impl Chain {
    /// Of `exists ((x Int)) (and range (or false (not inner)))`, where
    /// `inner` may be `(ite (exists ...) false true)` in turn.
    fn of(e: &S) -> Option<Chain> {
        let S::List(items) = e else { return None };
        let [S::Atom(q), S::List(vars), body] = items.as_slice() else {
            return None;
        };
        let [S::List(pair)] = vars.as_slice() else {
            return None;
        };
        let ([S::Atom(x), sort], "exists") = (pair.as_slice(), q.as_str()) else {
            return None;
        };
        let S::List(body) = body else { return None };
        let [S::Atom(and), range, S::List(part)] = body.as_slice() else {
            return None;
        };
        let [S::Atom(or), S::Atom(no), S::List(not)] = part.as_slice() else {
            return None;
        };
        let ([S::Atom(n), inner], "and", "or", "false") =
            (not.as_slice(), and.as_str(), or.as_str(), no.as_str())
        else {
            return None;
        };
        if n != "not" {
            return None;
        }
        let link = (x.clone(), Sort::read(sort).ok()?, range.clone());
        if let Some(mut chain) = negated(inner).and_then(Chain::of) {
            chain.links.insert(0, link);
            return Some(chain);
        }
        Some(Chain {
            links: vec![link],
            last: inner.clone(),
        })
    }

    /// Its ranges at `values`, and last what does not hold there.
    fn at(&self, plain: &mut Reader, values: &[String]) -> Result<Vec<String>, String> {
        let mut env = Vec::new();
        let mut out = Vec::new();
        for ((x, sort, range), value) in self.links.iter().zip(values) {
            env.push(Bound {
                symbol: x.clone(),
                sort: *sort,
                value: Some(value.clone()),
            });
            out.push(plain.term(range, &mut env)?);
        }
        out.push(format!("(¬ {})", plain.term(&self.last, &mut env)?));
        Ok(out)
    }
}

/// `e` of `(ite e false true)`.
fn negated(e: &S) -> Option<&S> {
    let S::List(items) = e else { return None };
    match items.as_slice() {
        [S::Atom(ite), e, S::Atom(t), S::Atom(f)]
            if ite == "ite" && t == "false" && f == "true" =>
        {
            Some(e)
        }
        _ => None,
    }
}

/// `{chains}`: the positions at which a rule over lists inside lists does
/// not hold, given names, and every other rule read at those positions.
/// `grind` finds the outer one by itself; a rule inside a rule it reads
/// only where something matches, which nothing does at an item that a
/// change set apart. A step that fails where there is no such rule.
fn chains(
    plain: &mut Reader,
    named: &[(S, String, S)],
    kept: Option<&[usize]>,
    commands: &[S],
) -> Result<String, String> {
    let of = |e: &S| {
        let key = normalized(e);
        let k = named.iter().position(|(n, _, _)| *n == key)?;
        Some((k, Chain::of(e)?))
    };
    let mut rules = Vec::new();
    let mut broken = Vec::new();
    let mut at = 0;
    for command in commands {
        let S::List(items) = command else { continue };
        let [S::Atom(assert), fact] = items.as_slice() else {
            continue;
        };
        if assert != "assert" {
            continue;
        }
        let place = at;
        at += 1;
        if kept.is_some_and(|kept| !kept.contains(&place)) {
            continue;
        }
        if let Some(rule) = negated(fact).and_then(of) {
            rules.push(rule);
        } else if let S::List(items) = fact
            && let [S::Atom(not), inner] = items.as_slice()
            && not == "not"
            && let Some(rule) = negated(inner).and_then(of)
        {
            broken.push((place, rule));
        }
    }
    if broken.is_empty() || rules.is_empty() {
        return Ok("fail \"no rule over lists\"\n  ".to_string());
    }
    let mut out = String::new();
    for (h, (k, chain)) in broken {
        let mut values = Vec::new();
        let _ = write!(
            out,
            "have b{h}_0 := entiaNotIteFT h{h}\n  rw [e{k}] at b{h}_0\n  "
        );
        let depth = chain.links.len();
        for level in 0..depth {
            let x = format!("«entia place {h} {level}»");
            let next = level + 1;
            let _ = write!(
                out,
                "obtain ⟨{x}, a{h}_{level}, c{h}_{level}⟩ := b{h}_{level}\n  "
            );
            let rest = format!("(c{h}_{level}.resolve_left id)");
            let _ = match next == depth {
                true => write!(out, "have b{h}_{next} := {rest}\n  "),
                false => write!(out, "have b{h}_{next} := entiaNotIteFT {rest}\n  "),
            };
            values.push(x);
        }
        for (k, rule) in &rules {
            let depth = rule.links.len();
            if depth > values.len() {
                continue;
            }
            let steps = rule.at(plain, &values[..depth])?;
            let mut proof = format!("Or.inr a{depth}");
            for level in (0..depth).rev() {
                proof = format!("⟨{}, a{level}, {proof}⟩", values[level]);
                if level > 0 {
                    proof = format!("Or.inr (fun h => entiaIteFT h {proof})");
                }
            }
            let names: Vec<String> = (0..=depth).map(|i| format!("a{i}")).collect();
            let _ = write!(
                out,
                "have : {} → {} := fun {} => by rw [e{k}]; exact {proof}\n  ",
                steps.join(" → "),
                named[*k].1,
                names.join(" ")
            );
        }
    }
    Ok(out)
}

/// `{reached}`: every rule "for all positions" read at the first and at the
/// last position its own conditions allow (the term a condition says a
/// position equals, else an end of its range). `grind` reads a rule only
/// where something of it matches, and nothing does where what it says of
/// every round is about no round (`n > 0`, known in any round that ran). A
/// step that fails where no rule has such a position.
fn reached(plain: &mut Reader, kept: Option<&[usize]>, commands: &[S]) -> Result<String, String> {
    let facts = commands.iter().filter_map(|command| match command {
        S::List(items) => match items.as_slice() {
            [S::Atom(assert), fact] if assert == "assert" => Some(fact),
            _ => None,
        },
        S::Atom(_) => None,
    });
    let mut out = String::new();
    for (h, fact) in facts.enumerate() {
        if kept.is_some_and(|kept| !kept.contains(&h)) {
            continue;
        }
        for proof in reached_in(plain, fact, &format!("h{h}"), &mut Vec::new(), 0)? {
            let _ = write!(out, "have := {proof}\n  ");
        }
    }
    Ok(match out.is_empty() {
        true => "fail \"no rule reached\"\n  ".to_string(),
        false => out,
    })
}

/// The assertions of a script that are `kept`, each with its number.
fn asserted<'s>(kept: Option<&[usize]>, commands: &'s [S]) -> Vec<(usize, &'s S)> {
    (commands.iter())
        .filter_map(|command| match command {
            S::List(items) => match items.as_slice() {
                [S::Atom(assert), fact] if assert == "assert" => Some(fact),
                _ => None,
            },
            S::Atom(_) => None,
        })
        .enumerate()
        .filter(|(h, _)| kept.is_none_or(|kept| kept.contains(h)))
        .collect()
}

/// How many places after `position` the place `s` is.
fn after(s: &S, position: &str) -> Option<usize> {
    match s {
        S::Atom(a) => (a == position).then_some(0),
        S::List(items) => match items.as_slice() {
            [S::Atom(plus), at, S::Atom(one)] if plus == "+" && one == "1" => {
                Some(after(at, position)? + 1)
            }
            _ => None,
        },
    }
}

/// The position of a rule about one, by its name, and what is said of it.
fn rule(s: &S) -> Option<(&str, &S)> {
    let S::List(items) = s else { return None };
    let [S::Atom(forall), S::List(vars), body] = items.as_slice() else {
        return None;
    };
    let [S::List(var)] = vars.as_slice() else {
        return None;
    };
    match var.as_slice() {
        [S::Atom(n), S::Atom(int)] if forall == "forall" && int == "Int" => Some((n, body)),
        _ => None,
    }
}

/// `{compared}`: every rule "for all positions" read at each place it compares
/// its position with, as the places of the items appended to a list, also where
/// items removed before moved them. `grind` reads a rule only at places
/// something else names. A fact that says one thing or another (a place found, or
/// none) is taken apart first. After `{witnesses}`, also at each witness taken
/// and next to it. A step that fails where no rule compares.
fn compared(
    plain: &mut Reader,
    kept: Option<&[usize]>,
    commands: &[S],
    witnesses: &[usize],
) -> Result<String, String> {
    let (mut cases, mut out) = (String::new(), String::new());
    for (h, fact) in asserted(kept, commands) {
        let parts = match fact {
            S::List(items) => match items.as_slice() {
                [S::Atom(or), parts @ ..] if or == "or" && parts.len() == 2 => parts,
                _ => std::slice::from_ref(fact),
            },
            S::Atom(_) => continue,
        };
        let mut found = Vec::new();
        for part in parts {
            compared_in(plain, part, &format!("h{h}"), witnesses, &mut found)?;
        }
        if found.is_empty() {
            continue;
        }
        if parts.len() == 2 {
            let _ = write!(cases, "all_goals rcases h{h} with h{h} | h{h}\n  ");
        }
        for proof in found {
            let _ = write!(out, "all_goals try have := {proof}\n  ");
        }
    }
    // The definitions the witnesses were taken from say nothing more.
    for i in witnesses {
        let _ = write!(out, "all_goals clear e{i}\n  ");
    }
    Ok(match out.is_empty() {
        true => "fail \"no rule that compares\"\n  ".to_string(),
        false => cases + &out,
    })
}

/// The instances [`compared`] takes of the rules `fact` holds, as terms from its
/// proof `proof`.
fn compared_in(
    plain: &mut Reader,
    fact: &S,
    proof: &str,
    witnesses: &[usize],
    out: &mut Vec<String>,
) -> Result<(), String> {
    /// The places `s` compares `position` with, each with how many after it.
    fn places<'s>(s: &'s S, position: &str, out: &mut Vec<(&'s S, usize)>) {
        let S::List(items) = s else { return };
        if matches!(items.first(), Some(S::Atom(h)) if h == "forall" || h == "exists") {
            return;
        }
        if let [S::Atom(eq), a, b] = items.as_slice()
            && eq == "="
        {
            for (at, place) in [(a, b), (b, a)] {
                if let Some(k) = after(at, position)
                    && !text(place).contains(position)
                    && !out.contains(&(place, k))
                {
                    out.push((place, k));
                }
            }
        }
        items.iter().for_each(|i| places(i, position, out));
    }
    let S::List(items) = fact else {
        return Ok(());
    };
    if let [S::Atom(and), parts @ ..] = items.as_slice()
        && and == "and"
    {
        for (k, part) in parts.iter().enumerate() {
            let last = if k + 1 == parts.len() { "" } else { ".1" };
            let of = format!("({proof}){}{last}", ".2".repeat(k));
            compared_in(plain, part, &of, witnesses, out)?;
        }
    } else if let Some((position, body)) = rule(fact) {
        let mut found = Vec::new();
        places(body, position, &mut found);
        for (place, k) in found {
            // Not one that reads what a rule around it is about.
            if let Ok(place) = plain.term(place, &mut Vec::new()) {
                out.push(format!("({proof}) ({place} - {k})"));
            }
        }
        for i in witnesses {
            for place in [
                format!("x{i}"),
                format!("(x{i} + 1)"),
                format!("(x{i} - 1)"),
            ] {
                out.push(format!("({proof}) {place}"));
            }
        }
    }
    Ok(())
}

/// `{places}`: a goal that something holds for every position, as after an
/// item was removed from a list, is read at one position, and every rule "for all
/// positions" at each place the goal reads there: the position and those
/// after it (an item that was removed moves the rest up). A step that fails
/// where the goal is no such rule.
fn places(kept: Option<&[usize]>, commands: &[S]) -> Result<String, String> {
    /// The last of the places after `position` that `s` reads.
    fn last(s: &S, position: &str) -> usize {
        let inner = match s {
            S::Atom(_) => 0,
            S::List(items) => items.iter().map(|i| last(i, position)).max().unwrap_or(0),
        };
        inner.max(after(s, position).unwrap_or(0))
    }
    let facts = asserted(kept, commands);
    let goal = facts.iter().find_map(|(h, fact)| match fact {
        S::List(items) => match items.as_slice() {
            [S::Atom(not), inner] if not == "not" => rule(inner).map(|(n, body)| (*h, n, body)),
            _ => None,
        },
        S::Atom(_) => None,
    });
    let Some((goal, position, body)) = goal else {
        return Ok("fail \"no rule to prove\"\n  ".to_string());
    };
    let n = name(position)?;
    let mut out = format!("refine h{goal} (fun {n} => ?_)\n  ");
    for (h, _) in facts.iter().filter(|(_, fact)| rule(fact).is_some()) {
        for k in 0..=last(body, position) {
            let _ = write!(out, "have := h{h} ({n} + {k})\n  ");
        }
    }
    Ok(out)
}

/// The instances [`reached`] takes of the rules `fact` holds, as terms
/// from its proof `proof`: of a rule, of each part of an `and`, and of
/// what an implication leads to. `under` implications are around it.
fn reached_in(
    plain: &mut Reader,
    fact: &S,
    proof: &str,
    env: &mut Vec<Bound>,
    under: usize,
) -> Result<Vec<String>, String> {
    let S::List(items) = fact else {
        return Ok(Vec::new());
    };
    match items.as_slice() {
        [S::Atom(and), parts @ ..] if and == "and" => {
            let mut out = Vec::new();
            for (k, part) in parts.iter().enumerate() {
                let last = if k + 1 == parts.len() { "" } else { ".1" };
                let of = format!("({proof}){}{last}", ".2".repeat(k));
                out.extend(reached_in(plain, part, &of, env, under)?);
            }
            Ok(out)
        }
        [S::Atom(implies), _, then] if implies == "=>" => {
            let inner = format!("({proof}) c{under}");
            let found = reached_in(plain, then, &inner, env, under + 1)?;
            Ok(found
                .into_iter()
                .map(|p| format!("fun c{under} => {p}"))
                .collect())
        }
        [S::Atom(forall), S::List(vars), body] if forall == "forall" => {
            let start = env.len();
            let mut out = Vec::new();
            for last in [false, true] {
                if let Some(values) = positions_reached(plain, vars, body, env, last)? {
                    let at = format!("({proof}) {}", values.join(" "));
                    let mut inner = reached_in(plain, body, &at, env, under)?;
                    if inner.is_empty() {
                        inner.push(at);
                    }
                    inner.retain(|i| !out.contains(i));
                    out.append(&mut inner);
                }
                env.truncate(start);
            }
            Ok(out)
        }
        _ => Ok(Vec::new()),
    }
}

/// A value for each position `vars` of a rule from the conditions of its
/// `body` ([`reached`]), in their order, and each added to `env`: the
/// `last` of a range or its first, the other end where it has only one.
/// `None` when they do not give one for every position.
fn positions_reached(
    plain: &mut Reader,
    vars: &[S],
    body: &S,
    env: &mut Vec<Bound>,
    last: bool,
) -> Result<Option<Vec<String>>, String> {
    fn conditions<'s>(e: &'s S, out: &mut Vec<&'s S>) {
        match e {
            S::List(items)
                if items
                    .first()
                    .is_some_and(|i| matches!(i, S::Atom(a) if a == "and")) =>
            {
                items[1..].iter().for_each(|i| conditions(i, out));
            }
            _ => out.push(e),
        }
    }
    let mut left = Vec::new();
    for var in vars {
        let S::List(pair) = var else { return Ok(None) };
        let [S::Atom(x), sort] = pair.as_slice() else {
            return Ok(None);
        };
        left.push((x.clone(), Sort::read(sort)?));
    }
    let order: Vec<String> = left.iter().map(|(x, _)| x.clone()).collect();
    let mut allowed = Vec::new();
    if let S::List(items) = body
        && let [S::Atom(implies), when, _] = items.as_slice()
        && implies == "=>"
    {
        conditions(when, &mut allowed);
    }
    let start = env.len();
    // The kinds of condition in the order they are used in, each with where
    // the position stands in it and what is added to the other side.
    let mut kinds = [
        ("=", 1, 0),
        ("=", 2, 0),
        ("<=", 2, 0),
        ("<", 2, 1),
        ("<=", 1, 0),
        ("<", 1, -1),
    ];
    if last {
        kinds[2..].rotate_left(2);
    }
    while !left.is_empty() {
        let found = kinds.iter().find_map(|(op, place, more)| {
            allowed.iter().find_map(|c| {
                let S::List(items) = c else { return None };
                let [S::Atom(o), _, _] = items.as_slice() else {
                    return None;
                };
                let S::Atom(x) = &items[*place] else {
                    return None;
                };
                let k = left.iter().position(|(y, _)| y == x)?;
                let value = &items[3 - place];
                (o == op
                    && (*more == 0 || left[k].1 == Sort::Int)
                    && !left.iter().any(|(y, _)| mentions(value, y)))
                .then_some((k, value, *more))
            })
        });
        let Some((k, value, more)) = found else {
            return Ok(None);
        };
        let value = plain.term(value, env)?;
        let value = match more {
            0 => format!("({value})"),
            more => format!("({value} + ({more}))"),
        };
        let (symbol, sort) = left.remove(k);
        env.push(Bound {
            symbol,
            sort,
            value: Some(value),
        });
    }
    let value = |x: &String| {
        let mut bound = env[start..].iter();
        bound.find(|b| b.symbol == *x).and_then(|b| b.value.clone())
    };
    Ok(order.iter().map(value).collect())
}

/// `s` as it was written.
fn text(s: &S) -> String {
    match s {
        S::Atom(a) => a.clone(),
        S::List(items) => {
            let inner: Vec<String> = items.iter().map(text).collect();
            format!("({})", inner.join(" "))
        }
    }
}

/// The assertions of `script` (by their place among its assertions) that
/// the solver needs to find it has no model: an unsat core, made small.
/// `None` when the solver does not find one. It only chooses what a proof
/// starts from; Lean still proves the theorem.
fn core(script: &str) -> Option<Vec<usize>> {
    core_made(script, None)
}

/// [`core`], made as small as it can be or as `only` says.
fn core_made(script: &str, only: Option<Smaller<'_>>) -> Option<Vec<usize>> {
    let mut out = String::new();
    let mut count = 0;
    for command in parse(script).ok()? {
        match &command {
            S::List(items) if matches!(items.first(), Some(S::Atom(h)) if h == "assert") => {
                let [_, e] = items.as_slice() else {
                    return None;
                };
                let _ = writeln!(out, "(declare-const |core {count}| Bool)");
                let _ = writeln!(out, "(assert (=> |core {count}| {}))", text(e));
                count += 1;
            }
            other => {
                let _ = writeln!(out, "{}", text(other));
            }
        }
    }
    z3::with_z3_config(&z3::Config::new(), || {
        let solver = z3::Solver::new();
        let mut params = crate::limits();
        params.set_bool("core.minimize", only.is_none());
        solver.set_params(&params).ok()?;
        crate::load(&solver, out).then_some(())?;
        let assumptions: Vec<z3::ast::Bool> = (0..count)
            .map(|k| z3::ast::Bool::new_const(format!("core {k}")))
            .collect();
        match solver.check_assumptions(&assumptions) {
            z3::SatResult::Unsat => {}
            _ => return None,
        }
        let read = |solver: &z3::Solver, among: &[usize]| -> Vec<usize> {
            let core = solver.get_unsat_core();
            let read = |k: &&usize| core.iter().any(|c| *c == assumptions[**k]);
            among.iter().filter(read).copied().collect()
        };
        let mut used = read(&solver, &(0..count).collect::<Vec<_>>());
        // The solver's own core still held assertions that nothing needs,
        // which ones depending on the names in the script, and one too
        // many can keep `grind` from ending: each is left out in turn.
        params.set_u32("rlimit", crate::BUDGET / 10);
        solver.set_params(&params).ok()?;
        let mut needed = Vec::new();
        for k in used.clone() {
            if let Some(only) = &only {
                if (only.known)(&used, &needed) {
                    break;
                }
                if !(only.tries)(k) {
                    continue;
                }
            }
            let without: Vec<usize> = used.iter().filter(|&&u| u != k).copied().collect();
            if without.len() == used.len() {
                continue;
            }
            let given: Vec<_> = without.iter().map(|&u| assumptions[u].clone()).collect();
            if solver.check_assumptions(&given) == z3::SatResult::Unsat {
                used = read(&solver, &without);
            } else {
                needed.push(k);
            }
        }
        Some(used)
    })
}

/// The most comparisons whose products are given to Lean.
const SLACKS: usize = 12;

/// When the script is not linear: for every two of its comparisons (or
/// their negations), that the product of how far each holds is at least 0
/// (above 0 when both are strict fractions). These are the steps a proof
/// of a nonlinear fact is made of (`side > 2`, so `side ≥ 3` and
/// `(side - 3) * (side - 3) ≥ 0`, so `side * side ≥ 6 * side - 9 ≥ 9`);
/// Lean's arithmetic then finds the sum of them that gives `False`. Each
/// product is a lemma of its own, proved from the two comparisons alone,
/// so none is trusted. Comparisons that read what a product reads come
/// first. One that reads positions (under a quantifier) is stated for
/// every position, the two comparisons at positions of their own, and only
/// where it reads what a product reads. Gives the lemmas (before the helper theorem) and the lines that
/// use them (in its proof).
fn products(
    reader: &Reader,
    index: usize,
    binders: &[(String, String)],
) -> Result<(String, String), String> {
    let mut lemmas = String::new();
    let mut uses = String::new();
    if reader.nonlinear.is_empty() {
        return Ok((lemmas, uses));
    }
    let mut plain = Reader {
        symbols: reader.symbols.clone(),
        ..Reader::default()
    };
    let relevant = |s: &Slack| !s.symbols.is_disjoint(&reader.nonlinear);
    let chosen: Vec<&Slack> = reader
        .slacks
        .iter()
        .filter(|s| relevant(s))
        .chain(
            reader
                .slacks
                .iter()
                .filter(|s| !relevant(s) && s.positions.is_empty()),
        )
        .filter(|s| s.sort == Sort::Int || scale(s).is_some())
        .take(SLACKS)
        .collect();
    // What it says (the comparison or its negation), how far it holds
    // (`hi - lo` as Lean writes it, `hi - (lo + 1)` for a strict one on
    // `Int`, `k * hi - k * lo` without fractions on `Rat`), and the proof
    // that this is at least 0 (above 0) from `h`.
    let mut read = |s: &Slack, h: &str| -> Result<(String, String, String), String> {
        let mut env: Vec<Bound> = s
            .positions
            .iter()
            .enumerate()
            .map(|(k, (symbol, sort))| Bound {
                symbol: symbol.clone(),
                sort: *sort,
                value: Some(position(k)),
            })
            .collect();
        let says = match s.negated {
            false => s.from.clone(),
            true => format!("(¬ {})", s.from),
        };
        if s.sort == Sort::Real {
            // Lean's arithmetic does not read a fraction times an unknown
            // (`(3 / 2) * b`), so every fraction is scaled away; the
            // lemma's own arithmetic shows that it holds.
            let (lo, hi) = scale(s).ok_or("a comparison that cannot be scaled")?;
            let lo = plain.term(&lo, &mut env)?;
            let hi = plain.term(&hi, &mut env)?;
            return Ok((says, format!("({hi} - {lo})"), "(by grind)".into()));
        }
        let lo = match s.strict {
            true => format!("({} + 1)", s.lo),
            false => s.lo.clone(),
        };
        let proof = match (s.negated, s.strict) {
            (false, _) => h.to_string(),
            // `¬ (a ≤ b)` gives `b < a`, `¬ (a < b)` gives `b ≤ a`.
            (true, true) => format!("(Int.not_le.mp {h})"),
            (true, false) => format!("(Int.not_lt.mp {h})"),
        };
        Ok((
            says,
            format!("({} - {lo})", s.hi),
            format!("(Int.sub_nonneg.mpr {proof})"),
        ))
    };
    // A comparison may read an existential by its name.
    let existentials = reader
        .named
        .iter()
        .map(|(_, n, _)| (n.clone(), "Prop".to_string()))
        .chain(reader.tested.iter().map(|t| (t.name.clone(), t.lean())));
    let binders: Vec<(String, String)> = binders.iter().cloned().chain(existentials).collect();
    let names: Vec<&str> = binders.iter().map(|(n, _)| n.as_str()).collect();
    let mut count = 0;
    for (i, a) in chosen.iter().enumerate() {
        for b in &chosen[i..] {
            if a.sort != b.sort || (a.from == b.from && a.negated != b.negated) {
                continue;
            }
            let (says_a, d_a, p_a) = read(a, "h1")?;
            let (says_b, d_b, p_b) = read(b, "h2")?;
            // The second at positions of its own.
            let own = |k: usize| format!("«of {k}»");
            let apart = |text: String| {
                (0..b.positions.len()).fold(text, |t, k| t.replace(&position(k), &own(k)))
            };
            let (says_b, d_b) = (apart(says_b), apart(d_b));
            let sorts = |s: &Slack| s.positions.iter().map(|(_, s)| *s).collect::<Vec<_>>();
            let (rel, lemma) = match (a.sort, a.strict && b.strict) {
                (Sort::Real, true) => ("<", "Rat.mul_pos"),
                (Sort::Real, false) => ("≤", "Rat.mul_nonneg"),
                _ => ("≤", "Int.mul_nonneg"),
            };
            let weak = |s: &Slack, p: String| match (s.sort, s.strict, a.strict && b.strict) {
                (Sort::Real, true, false) => format!("(Rat.le_of_lt {p})"),
                _ => p,
            };
            let (p_a, p_b) = (weak(a, p_a), weak(b, p_b));
            let _ = write!(lemmas, "theorem obligation{index}Product{count}");
            for (n, ty) in &binders {
                let _ = write!(lemmas, " ({n} : {ty})");
            }
            lemmas.push_str(&position_binders(&sorts(a), position));
            lemmas.push_str(&position_binders(&sorts(b), own));
            let _ = writeln!(
                lemmas,
                " :\n    {says_a} → {says_b} → 0 {rel} {d_a} * {d_b} :=\n  \
                 fun h1 h2 => {lemma} {p_a} {p_b}\n"
            );
            let _ = write!(
                uses,
                "have := obligation{index}Product{count} {}\n  ",
                names.join(" ")
            );
            count += 1;
        }
    }
    Ok((lemmas, uses))
}

/// A comparison on `Rat` times the least number that takes every fraction
/// in it away (`a > 3 / 2` is `2 * a > 3`), as the script would write it:
/// `None` when a fraction is a factor of a product (`x * 1.25`), which
/// Lean's arithmetic would still not read.
fn scale(s: &Slack) -> Option<(S, S)> {
    /// The least common multiple of every denominator in `e`; `None` when
    /// a fraction is a factor of a product or the number is too large.
    fn denominators(e: &S, k: u128) -> Option<u128> {
        match e {
            S::Atom(a) => match decimal(a) {
                Some((_, d)) => lcm(k, d),
                None => Some(k),
            },
            S::List(items) => {
                if let Some(S::Atom(h)) = items.first()
                    && h == "*"
                    && items[1..]
                        .iter()
                        .any(|i| matches!(i, S::Atom(a) if decimal(a).is_some_and(|(_, d)| d > 1)))
                {
                    return None;
                }
                items.iter().try_fold(k, |k, i| denominators(i, k))
            }
        }
    }
    fn gcd(a: u128, b: u128) -> u128 {
        if b == 0 { a } else { gcd(b, a % b) }
    }
    fn lcm(a: u128, b: u128) -> Option<u128> {
        (a / gcd(a, b)).checked_mul(b)
    }
    /// `k * e`, with every number in a sum multiplied out; `None` when a
    /// number is too large.
    fn times(e: &S, k: u128) -> Option<S> {
        let factor = || {
            S::List(vec![
                S::Atom("*".into()),
                S::Atom(format!("{k}.0")),
                e.clone(),
            ])
        };
        Some(match e {
            S::Atom(a) => match decimal(a) {
                Some((n, d)) => S::Atom(format!("{}.0", n.checked_mul(k / d)?)),
                None => factor(),
            },
            S::List(items) => match items.first() {
                Some(S::Atom(h)) if h == "+" || h == "-" => S::List(
                    std::iter::once(Some(items[0].clone()))
                        .chain(items[1..].iter().map(|i| times(i, k)))
                        .collect::<Option<Vec<_>>>()?,
                ),
                _ => factor(),
            },
        })
    }
    let k = denominators(&s.lo_e, 1)?;
    let k = denominators(&s.hi_e, k)?;
    if k == 1 {
        return Some((s.lo_e.clone(), s.hi_e.clone()));
    }
    Some((times(&s.lo_e, k)?, times(&s.hi_e, k)?))
}

/// Whether the script multiplies two terms that are not numbers: only then
/// do the tries with [`products`] differ from the ones without.
fn nonlinear(script: &str) -> bool {
    let mut reader = Reader {
        naming: true,
        ..Reader::default()
    };
    render(&mut reader, script).is_ok_and(|_| !reader.nonlinear.is_empty())
}

/// For each named existential over one `Int`: when it holds, its witness
/// `xI` is taken, and every other named existential is given its body at
/// `xI`, `xI + 1` and `xI - 1` (an item and its neighbours, as when a list
/// loses or gains one).
fn witnesses(
    plain: &mut Reader,
    named: &[(S, String, S)],
    read: &dyn Fn(&str) -> bool,
) -> Result<String, String> {
    let mut out = String::new();
    let single = |e: &S| -> Option<(String, Sort)> {
        let S::List(items) = e else { return None };
        let [_, S::List(vars), _] = items.as_slice() else {
            return None;
        };
        let [S::List(pair)] = vars.as_slice() else {
            return None;
        };
        let [S::Atom(x), sort] = pair.as_slice() else {
            return None;
        };
        let sort = Sort::read(sort).ok()?;
        (sort == Sort::Int).then(|| (x.clone(), sort))
    };
    for (i, (_, n, e)) in named.iter().enumerate() {
        if single(e).is_none() || !read(n) {
            continue;
        }
        let _ = write!(
            out,
            "all_goals by_cases w{i} : {n}\n  \
             all_goals try (rw [e{i}] at w{i}; obtain ⟨x{i}, hx{i}⟩ := w{i})\n  "
        );
        for (j, (_, m, f)) in named.iter().enumerate() {
            let Some((y, sort)) = single(f).filter(|_| j != i && read(m)) else {
                continue;
            };
            let S::List(items) = f else { continue };
            let body = &items[2];
            for t in [
                format!("x{i}"),
                format!("(x{i} + 1)"),
                format!("(x{i} - 1)"),
            ] {
                let mut env = vec![Bound {
                    symbol: y.clone(),
                    sort,
                    value: Some(t.clone()),
                }];
                let b = plain.term(body, &mut env)?;
                let _ = write!(
                    out,
                    "all_goals try (have : {b} → {m} := fun h => by rw [e{j}]; exact ⟨{t}, h⟩)\n  "
                );
            }
        }
    }
    Ok(out)
}

/// For each named existential over one `Int`: when it holds, its witness
/// `xI` is taken; the rounds a loop appended at the places it names
/// (`rank xI`, SPEC.md §7.46.7), and the places in other lists of those
/// rounds (`place (rank xI)`), are the terms every other named existential
/// is given its body at; whether such a round is one a formula compares it
/// with is a case of its own; and a fact "for every round that appends"
/// (one that names `rank (place p)`) is given each such round, where its
/// conditions follow (each proved by `grind` on its own).
fn ranks(
    plain: &mut Reader,
    named: &[(S, String, S)],
    r: &Rendered,
    commands: &[S],
) -> Result<String, String> {
    let mut out = String::new();
    let fns: Vec<&str> = r.binders.iter().map(|(n, _)| n.as_str()).collect();
    let rank: Vec<&str> = fns
        .iter()
        .copied()
        .filter(|n| n.starts_with("«rank "))
        .collect();
    let place = |rank: &str| format!("«place {}", &rank["«rank ".len()..]);
    let lean_body =
        |plain: &mut Reader, e: &S| -> Result<String, String> { plain.term(e, &mut Vec::new()) };
    let places: Vec<String> = rank
        .iter()
        .map(|r| place(r))
        .filter(|p| fns.contains(&p.as_str()))
        .collect();
    // What a round is compared with: `(= (|rank N| _) y)`, `y` closed.
    fn compared(s: &S, out: &mut Vec<(String, S)>) {
        let S::List(items) = s else { return };
        if let [S::Atom(eq), a, b] = items.as_slice()
            && eq == "="
        {
            for (x, y) in [(a, b), (b, a)] {
                if let S::List(app) = x
                    && let [S::Atom(f), _] = app.as_slice()
                    && f.starts_with("|rank ")
                    && !reads(y, "|each ")
                    && !reads(y, "|sum ")
                {
                    let key = (f.clone(), y.clone());
                    if !out.contains(&key) {
                        out.push(key);
                    }
                }
            }
        }
        items.iter().for_each(|i| compared(i, out));
    }
    fn reads(s: &S, name: &str) -> bool {
        match s {
            S::Atom(a) => a.starts_with(name),
            S::List(items) => items.iter().any(|i| reads(i, name)),
        }
    }
    let mut targets = Vec::new();
    commands.iter().for_each(|c| compared(c, &mut targets));
    let single = |e: &S| -> Option<String> {
        let S::List(items) = e else { return None };
        let [_, S::List(vars), _] = items.as_slice() else {
            return None;
        };
        let [S::List(pair)] = vars.as_slice() else {
            return None;
        };
        let [S::Atom(x), sort] = pair.as_slice() else {
            return None;
        };
        (Sort::read(sort).ok()? == Sort::Int).then(|| x.clone())
    };
    // The facts "for every round that appends" (`picked`): by their names.
    let every: Vec<usize> = r
        .hypotheses
        .iter()
        .enumerate()
        .filter(|(_, h)| {
            h.starts_with("(∀ (") && places.iter().any(|p| h.contains(&format!("({p} «each")))
        })
        .map(|(k, _)| k)
        .collect();
    for (i, (_, n, e)) in named.iter().enumerate() {
        // Only an existential over the places of an appended list.
        let text = lean_body(plain, e)?;
        let read: Vec<&&str> = rank
            .iter()
            .filter(|r| text.contains(&format!("({r} ")))
            .collect();
        // And only one the obligation itself reads: an assumed one says
        // that no such place is there.
        let goal = r.hypotheses.last().is_some_and(|h| h.contains(n.as_str()));
        if single(e).is_none() || read.is_empty() || !goal {
            continue;
        }
        let _ = write!(
            out,
            "all_goals by_cases w{i} : {n}\n  \
             all_goals try (rw [e{i}] at w{i}; obtain ⟨x{i}, hx{i}⟩ := w{i})\n  "
        );
        let mut terms = Vec::new();
        for r in &read {
            let at = format!("({r} x{i})");
            for p in &places {
                terms.push(format!("({p} {at})"));
            }
            terms.push(at);
        }
        for (j, (_, m, f)) in named.iter().enumerate() {
            let Some(y) = single(f).filter(|_| j != i) else {
                continue;
            };
            let S::List(items) = f else { continue };
            let body = &items[2];
            for t in &terms {
                let mut env = vec![Bound {
                    symbol: y.clone(),
                    sort: Sort::Int,
                    value: Some(t.clone()),
                }];
                let b = plain.term(body, &mut env)?;
                let _ = write!(
                    out,
                    "all_goals try (have : {b} → {m} := fun h => by rw [e{j}]; exact ⟨{t}, h⟩)\n  "
                );
            }
        }
        for (k, (f, y)) in targets.iter().enumerate() {
            let lean = format!("«{}»", f.trim_matches('|'));
            if !read.iter().any(|r| **r == lean) {
                continue;
            }
            let y = plain.term(y, &mut Vec::new())?;
            let _ = write!(
                out,
                "all_goals try by_cases c{i}_{k} : ({lean} x{i}) = {y}\n  "
            );
        }
        for &h in &every {
            for r in &read {
                let _ = write!(
                    out,
                    "all_goals try (have := h{h} ({r} x{i}) (by grind))\n  "
                );
            }
        }
    }
    Ok(out)
}

/// For an existential `exists ((x Int)) (and (and (<= lo x) (<= x hi)) ...)`
/// with `lo` and `hi` written as numbers a few apart: each number and the
/// body at it.
fn instances(reader: &mut Reader, e: &S) -> Result<Vec<(String, String)>, String> {
    let S::List(items) = e else {
        return Ok(Vec::new());
    };
    let [_, S::List(vars), body] = items.as_slice() else {
        return Ok(Vec::new());
    };
    let [S::List(pair)] = vars.as_slice() else {
        return Ok(Vec::new());
    };
    let [S::Atom(x), sort] = pair.as_slice() else {
        return Ok(Vec::new());
    };
    let Some((lo, hi)) = range(body, x) else {
        return Ok(Vec::new());
    };
    if hi < lo || hi - lo > 32 {
        return Ok(Vec::new());
    }
    let sort = Sort::read(sort)?;
    let mut out = Vec::new();
    for k in lo..=hi {
        let value = format!("({k} : Int)");
        let mut env = vec![Bound {
            symbol: x.clone(),
            sort,
            value: Some(value.clone()),
        }];
        out.push((value, reader.term(body, &mut env)?));
    }
    Ok(out)
}

/// The most terms [`outer_instances`] gives an existential its body at.
const OUTER_INSTANCES: usize = 8;

/// For an existential `exists ((x Int)) ...` whose `x` is an outer position
/// of a function of several positions (an item of a list inside an item of
/// a list, SPEC.md §7.43.5), its body at each closed term the script gives
/// as an outer position of such a function, outside every quantifier: the
/// items the script reads. Also its body at each closed term it compares
/// `x` with: the item a change set apart from the others (`if x = k then
/// new else old`). These are the instances `grind` would have to find by
/// matching inside an existential it has named, and at a compared term
/// nothing it reads need be there to match.
fn outer_instances(
    reader: &mut Reader,
    e: &S,
    commands: &[S],
) -> Result<Vec<(String, String)>, String> {
    let S::List(items) = e else {
        return Ok(Vec::new());
    };
    let [_, S::List(vars), body] = items.as_slice() else {
        return Ok(Vec::new());
    };
    let [S::List(pair)] = vars.as_slice() else {
        return Ok(Vec::new());
    };
    let [S::Atom(x), sort] = pair.as_slice() else {
        return Ok(Vec::new());
    };
    let sort = Sort::read(sort)?;
    if sort != Sort::Int {
        return Ok(Vec::new());
    }
    // The functions the script declares with several positions (not
    // `<=`, `and`, ...).
    let outer: BTreeSet<&String> = reader
        .symbols
        .iter()
        .filter(|(_, (args, _))| args.len() >= 2)
        .map(|(f, _)| f)
        .collect();
    // Whether `x`, or with `x` given, a closed term is an outer position
    // of one of them.
    fn outer_places(e: &S, outer: &BTreeSet<&String>, bound: &mut Vec<String>, out: &mut Vec<S>) {
        let S::List(items) = e else { return };
        if let [S::Atom(q), S::List(vars), rest @ ..] = items.as_slice()
            && (q == "forall" || q == "exists")
        {
            let depth = bound.len();
            for v in vars {
                if let S::List(pair) = v
                    && let Some(S::Atom(name)) = pair.first()
                {
                    bound.push(name.clone());
                }
            }
            rest.iter().for_each(|r| outer_places(r, outer, bound, out));
            bound.truncate(depth);
            return;
        }
        if let [S::Atom(f), args @ ..] = items.as_slice()
            && outer.contains(f)
        {
            for a in &args[..args.len() - 1] {
                if closed(a, bound) && !out.contains(a) {
                    out.push(a.clone());
                }
            }
        }
        items
            .iter()
            .for_each(|i| outer_places(i, outer, bound, out));
    }
    fn closed(e: &S, bound: &[String]) -> bool {
        match e {
            S::Atom(a) => !bound.contains(a),
            S::List(items) => items.iter().all(|i| closed(i, bound)),
        }
    }
    /// The closed terms `x` is compared with.
    fn compared(e: &S, x: &str, bound: &mut Vec<String>, out: &mut Vec<S>) {
        let S::List(items) = e else { return };
        if let [S::Atom(eq), a, b] = items.as_slice()
            && eq == "="
        {
            for (a, b) in [(a, b), (b, a)] {
                if matches!(a, S::Atom(a) if a == x) && closed(b, bound) && !out.contains(b) {
                    out.push(b.clone());
                }
            }
        }
        if let [S::Atom(q), S::List(vars), rest @ ..] = items.as_slice()
            && (q == "forall" || q == "exists")
        {
            let depth = bound.len();
            bound.extend(vars.iter().filter_map(|v| match v {
                S::List(pair) => match pair.first() {
                    Some(S::Atom(name)) => Some(name.clone()),
                    _ => None,
                },
                S::Atom(_) => None,
            }));
            rest.iter().for_each(|r| compared(r, x, bound, out));
            bound.truncate(depth);
            return;
        }
        items.iter().for_each(|i| compared(i, x, bound, out));
    }
    // `x` itself, bound by nothing inside the body.
    let mut at = Vec::new();
    outer_places(body, &outer, &mut Vec::new(), &mut at);
    let read = at.contains(&S::Atom(x.clone()));
    let mut found = Vec::new();
    compared(body, x, &mut vec![x.clone()], &mut found);
    for c in commands.iter().filter(|_| read) {
        if let S::List(items) = c
            && let [S::Atom(assert), fact] = items.as_slice()
            && assert == "assert"
        {
            outer_places(fact, &outer, &mut Vec::new(), &mut found);
        }
    }
    let mut out = Vec::new();
    for t in found.iter().take(OUTER_INSTANCES) {
        let value = reader.term(t, &mut Vec::new())?;
        let mut env = vec![Bound {
            symbol: x.clone(),
            sort,
            value: Some(value.clone()),
        }];
        out.push((value, reader.term(body, &mut env)?));
    }
    Ok(out)
}

/// `lo` and `hi` of a body `(and (and (<= lo x) (<= x hi)) ...)`.
fn range(body: &S, x: &str) -> Option<(i64, i64)> {
    let S::List(items) = body else { return None };
    let [S::Atom(and), S::List(bounds), ..] = items.as_slice() else {
        return None;
    };
    if and != "and" {
        return None;
    }
    let [S::Atom(and2), S::List(low), S::List(high)] = bounds.as_slice() else {
        return None;
    };
    if and2 != "and" {
        return None;
    }
    let lo = match low.as_slice() {
        [S::Atom(le), S::Atom(n), S::Atom(v)] if le == "<=" && v == x => n.parse().ok()?,
        _ => return None,
    };
    let hi = match high.as_slice() {
        [S::Atom(le), S::Atom(v), S::Atom(n)] if le == "<=" && v == x => n.parse().ok()?,
        _ => return None,
    };
    Some((lo, hi))
}

/// Lemmas the proofs use, proved in the same file.
pub const PREAMBLE: &str = "\
set_option maxRecDepth 4096
set_option autoImplicit false
set_option linter.unusedVariables false
open Classical

theorem entiaIteFT {c : Prop} [Decidable c] (h : if c then False else True) : ¬c :=
  fun hc => by simp [hc] at h

theorem entiaNotIteFT {c : Prop} [Decidable c] (h : ¬(if c then False else True)) : c :=
  Classical.byContradiction fun hc => h (by simp [hc])

theorem entiaIteTF {c : Prop} [Decidable c] (h : if c then True else False) : c :=
  Classical.byContradiction fun hc => by simp [hc] at h

theorem entiaNotIteTF {c : Prop} [Decidable c] (h : ¬(if c then True else False)) : ¬c :=
  fun hc => h (by simp [hc])

theorem entiaIntSigns (a b : Int) :
    (0 ≤ a → 0 ≤ b → 0 ≤ a * b) ∧ (a ≤ 0 → b ≤ 0 → 0 ≤ a * b) ∧
    (0 ≤ a → b ≤ 0 → a * b ≤ 0) ∧ (a ≤ 0 → 0 ≤ b → a * b ≤ 0) :=
  ⟨Int.mul_nonneg, Int.mul_nonneg_of_nonpos_of_nonpos, Int.mul_nonpos_of_nonneg_of_nonpos,
   fun h1 h2 => by have := Int.mul_nonpos_of_nonneg_of_nonpos h2 h1; rwa [Int.mul_comm] at this⟩

theorem entiaIntAbove (a b : Int) : 1 ≤ a → 1 ≤ b → a ≤ a * b ∧ b ≤ a * b := fun ha hb => by
  have := Int.mul_nonneg (Int.sub_nonneg.mpr ha) (Int.sub_nonneg.mpr hb); grind

theorem entiaRatScale (x d : Rat) (h : d ≠ 0) : d * (x * d⁻¹) = x := by
  rw [Rat.mul_comm x, ← Rat.mul_assoc, Rat.mul_inv_cancel _ h, Rat.one_mul]

theorem entiaDivMod (a b : Int) :
    b * (a / b) + a % b = a ∧ (b ≠ 0 → 0 ≤ a % b) ∧ (b > 0 → a % b < b) ∧ (b < 0 → a % b < -b) :=
  ⟨Int.mul_ediv_add_emod a b, Int.emod_nonneg a, Int.emod_lt_of_pos a,
   fun h => by have := Int.emod_lt a (b := b) (by omega); omega⟩

theorem entiaRatSigns (a b : Rat) :
    (0 ≤ a → 0 ≤ b → 0 ≤ a * b) ∧ (a ≤ 0 → b ≤ 0 → 0 ≤ a * b) ∧
    (0 ≤ a → b ≤ 0 → a * b ≤ 0) ∧ (a ≤ 0 → 0 ≤ b → a * b ≤ 0) := by
  refine ⟨Rat.mul_nonneg, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have := Rat.mul_nonneg (a := -a) (b := -b) (by grind) (by grind); grind
  · have := Rat.mul_nonneg (a := a) (b := -b) h1 (by grind); grind
  · have := Rat.mul_nonneg (a := -a) (b := b) (by grind) h2; grind

theorem entiaRatAbove (a b : Rat) : 0 < a → 0 < b → 0 < a * b := Rat.mul_pos
";

/// The first and last line of a script's theorems in a file, or why it
/// cannot be stated.
pub type Lines = Result<(usize, usize), String>;

/// How Lean is asked to prove a theorem, tried in order, each with a budget
/// of its own: an obligation not proved by one is tried with the next.
pub const TRIES: [&str; 21] = [
    "grind",
    "{products}grind",
    "{products}grind +splitImp (splits := 100)",
    "grind +splitImp",
    "grind (splits := 100)",
    "grind +splitImp (splits := 100) (gen := 3)",
    "{subst}grind (splits := 100)",
    "{subst}grind +splitImp (splits := 100) (gen := 3)",
    "{witnesses}all_goals grind (splits := 100)",
    "{witnesses}all_goals grind +splitImp (splits := 100) (gen := 3)",
    "{core}first | contradiction | grind +splitImp (splits := 100) (gen := 3)",
    "{core}grind (splits := 100) (gen := 6)",
    "{core}{ranks}all_goals grind (splits := 100)",
    "{instances}grind +splitImp -ring (splits := 200)",
    "{tested}{core}{signs}grind +splitImp (splits := 100) (gen := 3)",
    "{core}{chains}grind +splitImp (splits := 100) (gen := 3)",
    "{core}{reached}grind +splitImp (splits := 100) (gen := 3)",
    "{witnesses}all_goals try simp_all\n  all_goals grind",
    "{core}{places}grind +splitImp (splits := 100) (gen := 3)",
    "{core}{compared}all_goals grind +splitImp (splits := 100) (gen := 3)",
    "{core}{witnesses}{compared}all_goals grind +splitImp (splits := 100) (gen := 3)",
];

/// One Lean file: the preamble, then a theorem per script, each proved by
/// its tactic (one of [`TRIES`]). Gives the file and, for each script, the
/// lines its theorems take (`Err`: it cannot be stated, with why).
pub fn file(scripts: &[(&str, &str)]) -> (String, Vec<Lines>) {
    let mut out = String::from(PREAMBLE);
    let _ = writeln!(out, "set_option maxHeartbeats {HEARTBEATS}\n");
    let mut lines = Vec::new();
    for (i, (script, tactic)) in scripts.iter().enumerate() {
        match theorem(i, script, tactic) {
            Ok(text) => {
                let start = out.lines().count() + 1;
                out.push_str(&text);
                out.push('\n');
                let end = out.lines().count();
                lines.push(Ok((start, end)));
            }
            Err(why) => lines.push(Err(why)),
        }
    }
    (out, lines)
}

/// The lines Lean reported an error at, or a theorem that rests on
/// `sorry`, from its output for a file given on standard input
/// (`<stdin>:12:3: error: ...`).
pub fn error_lines(output: &str) -> Vec<usize> {
    output
        .lines()
        .filter_map(|l| {
            let rest = l.strip_prefix("<stdin>:")?;
            let (line, rest) = rest.split_once(':')?;
            let (_, rest) = rest.split_once(':')?;
            let rest = rest.trim_start();
            (rest.starts_with("error") || rest.contains("declaration uses 'sorry'"))
                .then(|| line.parse().ok())?
        })
        .collect()
}

/// The diagnostic of an obligation Lean did not re-check.
pub fn not_rechecked(p: &Proved, why: Option<&str>) -> Diagnostic {
    let message = match why {
        None => format!(
            "the solver proved {}, but Lean could not re-check that proof within its budget",
            p.what
        ),
        Some(why) => format!(
            "the solver proved {}, but the proof cannot be stated in Lean ({why})",
            p.what
        ),
    };
    let d = Diagnostic::new(Code::NotRechecked, &p.path, p.span, message);
    match &p.rule {
        Some(rule) => d.with_rule(rule.clone(), Vec::new()),
        None => d,
    }
}

/// The axioms a re-checked theorem may rest on: Lean's own (`sorryAx`,
/// for one, is not among them).
pub const TRUSTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// What `#print axioms` said of each theorem: its name and the axioms it
/// rests on (`'t' depends on axioms: [a, b]`, `'t' does not depend on any
/// axioms`).
pub fn axioms(output: &str) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    for line in output.lines() {
        let Some(rest) = line.strip_prefix('\'') else {
            continue;
        };
        let Some((name, rest)) = rest.split_once('\'') else {
            continue;
        };
        if rest == " does not depend on any axioms" {
            out.insert(name.to_string(), Vec::new());
        } else if let Some(list) = rest
            .strip_prefix(" depends on axioms: [")
            .and_then(|l| l.strip_suffix(']'))
        {
            let used = list.split(',').map(|a| a.trim().to_string()).collect();
            out.insert(name.to_string(), used);
        }
    }
    out
}

/// Has Lean prove every script, trying each of [`TRIES`] on what is left;
/// gives each script's outcome.
///
/// A script Lean proved before, on this machine, is first tried with the
/// tactic that proved it then (kept in the cache folder, see
/// [`Remembered`]): only the order of the tries changes, each is still
/// proved and checked by Lean, and one that is not proved that way is
/// tried with every one of [`TRIES`] as without it. Each try has its own
/// budget, so the order does not change which scripts are proved; it
/// only saves the time of tries that fail before the one that does not.
pub fn recheck(lean: &[String], scripts: &[&str]) -> Result<Vec<Outcome>, String> {
    recheck_remembering(lean, scripts, Remembered::open().as_ref())
}

/// [`recheck`], with the tactics kept in `remembered` (none: every script
/// is tried with [`TRIES`] in order, and nothing is kept).
fn recheck_remembering(
    lean: &[String],
    scripts: &[&str],
    remembered: Option<&Remembered>,
) -> Result<Vec<Outcome>, String> {
    let mut outcome = vec![Outcome::NotProved; scripts.len()];
    let mut proved_by: Vec<Option<&str>> = vec![None; scripts.len()];
    // The tries to start with: the remembered one, else those suggested
    // for the script's kind, one pass each.
    let first: Vec<Vec<&str>> = (0..scripts.len())
        .map(|i| match remembered.and_then(|r| r.tactic(scripts[i])) {
            Some(tactic) => vec![tactic],
            None => suggested(scripts[i]),
        })
        .collect();
    // What a try of `TRIES` already gave a script before the tries in
    // order (only "not proved"): Lean, with the same theorem and the same
    // budget, gives it again, so that try is not run a second time.
    let mut failed: Vec<Vec<&str>> = vec![Vec::new(); scripts.len()];
    for pass in 0.. {
        let known: Vec<(usize, &str)> = (0..scripts.len())
            .filter(|&i| outcome[i] == Outcome::NotProved)
            .filter_map(|i| Some((i, *first[i].get(pass)?)))
            .collect();
        if known.is_empty() {
            break;
        }
        // Only a proof counts from these tries: anything else (not
        // proved, cannot be stated with that tactic, Lean that stops)
        // leaves the script to every try in order, as without them.
        let Ok(ran) = run(lean, scripts, &known) else {
            continue;
        };
        for (i, o) in ran {
            let tactic = known.iter().find(|(k, _)| *k == i).map(|(_, t)| *t);
            match o {
                Outcome::Rechecked => {
                    proved_by[i] = tactic;
                    outcome[i] = o;
                }
                Outcome::NotProved => failed[i].extend(tactic.filter(|t| TRIES.contains(t))),
                _ => {}
            }
        }
    }
    for tactic in TRIES {
        let left: Vec<usize> = (0..scripts.len())
            .filter(|&i| outcome[i] == Outcome::NotProved)
            .collect();
        if left.is_empty() {
            break;
        }
        // With no product of two unknowns, `{products}` adds nothing.
        let left: Vec<usize> = left
            .into_iter()
            .filter(|&i| !tactic.contains("{products}") || nonlinear(scripts[i]))
            .filter(|&i| !tactic.contains("{ranks}") || scripts[i].contains("|rank "))
            .collect();
        // A try that did not prove the script before gives what it gave.
        let (again, left): (Vec<usize>, Vec<usize>) =
            left.into_iter().partition(|&i| failed[i].contains(&tactic));
        for i in again {
            outcome[i] = Outcome::NotProved;
        }
        let left: Vec<(usize, &str)> = left.into_iter().map(|i| (i, tactic)).collect();
        if left.is_empty() {
            continue;
        }
        for (i, o) in run(lean, scripts, &left)? {
            if o == Outcome::Rechecked {
                proved_by[i] = Some(tactic);
            }
            outcome[i] = o;
        }
    }
    if let Some(remembered) = remembered {
        for (script, tactic) in scripts.iter().zip(&proved_by) {
            // The first try needs no remembering: it comes first anyway.
            match tactic {
                Some(tactic) if *tactic != TRIES[0] => remembered.keep(script, tactic),
                Some(_) => remembered.forget(script),
                None => {}
            }
        }
    }
    Ok(outcome)
}

/// From how many places its sums are read at a script has more facts than
/// Lean goes through ([`suggested`]).
const MANY_SUMS: usize = 16;

/// From how many bytes on a script is long for Lean to read ([`suggested`]).
const LONG: usize = 8_000;

/// The tries of [`TRIES`] to start with, in order, each in a pass of its
/// own, for a script nothing is remembered of, when its kind is known to
/// need them: a count or sum read for every
/// position of an outer reading (SPEC.md §7.46.6) is stated for all those
/// positions, and is found by E-matching only a few generations deep.
/// An item of a list inside an item of a list (SPEC.md §7.43.5) is a
/// function of two positions or more: what is known of it follows from
/// facts for every position of both lists, found with implications split
/// or, through a named `exists` over an outer position, a few generations
/// deeper still.
/// Like a remembered tactic, they only order the tries.
fn suggested(script: &str) -> Vec<&'static str> {
    // Lists a loop appended to (SPEC.md §7.46.7): the rounds at the places
    // a formula names; where the formula also relates such a list to
    // another loop's (SPEC.md §7.46.9), the facts it needs, kept apart
    // from the many it has.
    if script.contains("|rank ") {
        return vec![TRIES[13], TRIES[10]];
    }
    if script.contains("|sum all ") {
        // A product read at those positions needs its own facts too.
        return match nonlinear(script) {
            true => vec![TRIES[14], TRIES[10]],
            false => vec![TRIES[10], TRIES[14]],
        };
    }
    // Which rounds of a loop that may end early ran (SPEC.md §7.46.10):
    // each round brings the promises of its calls, and the many a proof
    // does not need multiply with every loop around.
    if script.contains("|ran ") {
        return vec![TRIES[10], TRIES[16]];
    }
    // Sums read at many places (SPEC.md §7.46.2): each place brings its
    // own facts, and the few a proof needs are found from those the solver
    // used.
    if script.matches("(declare-const |sum at ").count() >= MANY_SUMS {
        return vec![TRIES[10]];
    }
    // A long one, as after many changes of a list: Lean takes longer to read
    // it than to prove it, so first what the solver used of it.
    if script.len() >= LONG {
        return vec![TRIES[10], TRIES[18], TRIES[19], TRIES[20], TRIES[11]];
    }
    let inner = script
        .lines()
        .any(|l| l.starts_with("(declare-fun |") && l.contains("[]") && l.contains(" (Int Int"));
    if !inner {
        // A sum of products after a change, and the tests of a round that have
        // names (SPEC.md §7.19.8): each `if` in them is split.
        let splits = script.contains("(declare-const |sum at ") && nonlinear(script)
            || script.contains("|the test ");
        return match splits {
            true => vec![TRIES[5]],
            false => Vec::new(),
        };
    }
    // `grind` does not split a choice whose condition is a test over a list.
    if script.contains("(ite (ite (exists") || script.contains("(ite (exists") {
        return vec![TRIES[17], TRIES[10], TRIES[15]];
    }
    // A named `exists` over an outer position chains through facts for
    // every position of other lists; otherwise the facts the solver used
    // are enough, with implications split. A rule over the items of the
    // inner lists may have to be read where it would not hold.
    match outer_named(script) {
        true => vec![TRIES[11], TRIES[10], TRIES[15]],
        false => vec![TRIES[10], TRIES[15], TRIES[5]],
    }
}

/// Whether a closed `exists` of the script, which a theorem names, is over
/// an outer position, so that [`outer_instances`] gives it instances.
fn outer_named(script: &str) -> bool {
    let mut reader = Reader {
        naming: true,
        ..Reader::default()
    };
    let (Ok(_), Ok(commands)) = (render(&mut reader, script), parse(script)) else {
        return false;
    };
    let mut plain = Reader {
        symbols: reader.symbols.clone(),
        ..Reader::default()
    };
    reader
        .named
        .iter()
        .any(|(_, _, e)| outer_instances(&mut plain, e, &commands).is_ok_and(|v| !v.is_empty()))
}

/// Which tactic of [`TRIES`] proved a script, kept between runs: a file
/// per script in the cache folder ([`cache_folder`]), named by a hash of
/// the Lean release, the budget and the script, holding the tactic. It
/// only orders the tries of [`recheck`]; whatever a file says, the
/// tactic must be one of [`TRIES`] and Lean must prove the theorem with
/// it, so a wrong or old file costs one failed try and nothing else.
struct Remembered(std::path::PathBuf);

impl Remembered {
    fn open() -> Option<Self> {
        Self::in_folder(cache_folder()?.join(format!("lean-tactics-{LEAN_VERSION}")))
    }

    fn in_folder(dir: std::path::PathBuf) -> Option<Self> {
        std::fs::create_dir_all(&dir).ok()?;
        Some(Remembered(dir))
    }

    fn path(&self, script: &str) -> std::path::PathBuf {
        let mut hash = Fnv::default();
        hash.add(LEAN_VERSION);
        hash.add(env!("CARGO_PKG_VERSION"));
        hash.add(&HEARTBEATS.to_string());
        hash.add(PREAMBLE);
        hash.add(script);
        self.0.join(format!("{:016x}", hash.0))
    }

    /// The tactic that proved `script` before, if one of [`TRIES`] did.
    fn tactic(&self, script: &str) -> Option<&'static str> {
        let text = std::fs::read_to_string(self.path(script)).ok()?;
        TRIES.into_iter().find(|t| *t == text)
    }

    /// Forgets what was kept for `script`, if anything.
    fn forget(&self, script: &str) {
        let path = self.path(script);
        if path.is_file() {
            let _ = std::fs::remove_file(path);
        }
    }

    /// Keeps `tactic` for `script`, written to a file of its own and then
    /// renamed, so that a run at the same time reads all or nothing.
    fn keep(&self, script: &str, tactic: &str) {
        let path = self.path(script);
        if std::fs::read_to_string(&path).is_ok_and(|t| t == tactic) {
            return;
        }
        let part = path.with_extension(format!("{}.part", std::process::id()));
        if std::fs::write(&part, tactic).is_err() || std::fs::rename(&part, &path).is_err() {
            let _ = std::fs::remove_file(&part);
        }
    }
}

/// What Lean made of one script.
#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    Rechecked,
    NotProved,
    /// It cannot be stated in Lean, and why.
    CannotState(String),
}

/// Runs Lean on the scripts `which`, each with its tactic, one file per
/// processor in parallel; gives each script's outcome.
fn run(
    lean: &[String],
    scripts: &[&str],
    which: &[(usize, &str)],
) -> Result<Vec<(usize, Outcome)>, String> {
    use std::io::Write as _;
    let parts = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(which.len())
        .max(1);
    let chunks: Vec<Vec<(usize, &str)>> = (0..parts)
        .map(|k| which.iter().copied().skip(k).step_by(parts).collect())
        .collect();
    type Ran<'a> = Result<
        (
            Vec<(usize, &'a str)>,
            Vec<Lines>,
            String,
            std::process::ExitStatus,
        ),
        String,
    >;
    let results: Vec<Ran> = std::thread::scope(|scope| {
        let handles: Vec<_> = chunks
            .iter()
            .map(|chunk| {
                let texts: Vec<(&str, &str)> =
                    chunk.iter().map(|&(i, t)| (scripts[i], t)).collect();
                scope.spawn(move || {
                    let (file, lines) = file(&texts);
                    let mut child = std::process::Command::new(&lean[0])
                        .args(&lean[1..])
                        .arg("--stdin")
                        .stdin(std::process::Stdio::piped())
                        .stdout(std::process::Stdio::piped())
                        .stderr(std::process::Stdio::piped())
                        .spawn()
                        .map_err(|e| format!("cannot start Lean ({}): {e}", lean.join(" ")))?;
                    let mut stdin = child.stdin.take().expect("piped");
                    let writer = std::thread::spawn(move || stdin.write_all(file.as_bytes()));
                    let output = child
                        .wait_with_output()
                        .map_err(|e| format!("Lean did not finish: {e}"))?;
                    let _ = writer.join();
                    let text = format!(
                        "{}{}",
                        String::from_utf8_lossy(&output.stdout),
                        String::from_utf8_lossy(&output.stderr)
                    );
                    Ok((chunk.clone(), lines, text, output.status))
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| {
                h.join()
                    .unwrap_or_else(|_| Err("Lean's runner panicked".into()))
            })
            .collect()
    });
    let mut out = Vec::new();
    for result in results {
        let (chunk, lines, output, status) = result?;
        let errors = error_lines(&output);
        // Lean ends with 0, or with 1 when a theorem has errors; anything
        // else (a crash, a kill) fails the whole run, whatever it printed.
        match status.code() {
            Some(0) => {}
            Some(1) if !errors.is_empty() => {}
            _ => {
                return Err(format!(
                    "Lean stopped before checking every proof ({status}):\n{output}"
                ));
            }
        }
        let axioms = axioms(&output);
        // An error outside every theorem (the preamble, or Lean itself)
        // fails the whole run.
        let inside = |l: &usize| lines.iter().flatten().any(|(s, e)| (s..=e).contains(&l));
        if let Some(l) = errors.iter().find(|l| !inside(l)) {
            return Err(format!("Lean rejected line {l} of the proofs:\n{output}"));
        }
        if errors.is_empty() && output.contains("error") {
            return Err(format!("Lean could not check the proofs:\n{output}"));
        }
        for (k, (&(i, _), at)) in chunk.iter().zip(&lines).enumerate() {
            out.push((
                i,
                match at {
                    Err(why) => Outcome::CannotState(why.clone()),
                    Ok((start, end)) if errors.iter().any(|l| (start..=end).contains(&l)) => {
                        Outcome::NotProved
                    }
                    // Proved only when Lean says what the theorem rests
                    // on, and that is no more than Lean's own axioms.
                    Ok(_) => match axioms.get(&format!("obligation{k}")) {
                        Some(used) if used.iter().all(|a| TRUSTED_AXIOMS.contains(&a.as_str())) => {
                            Outcome::Rechecked
                        }
                        _ => Outcome::NotProved,
                    },
                },
            ));
        }
    }
    Ok(out)
}

/// The folder where `--certify` keeps what Lean compiled, between runs
/// (SPEC.md §7.48.5): `ENTIA_CACHE` when it is set; else on Windows
/// `%LOCALAPPDATA%\entia`, on macOS `~/Library/Caches/entia`, elsewhere
/// `$XDG_CACHE_HOME/entia` or `~/.cache/entia`. Created when missing;
/// `None` when there is none or it cannot be created.
pub fn cache_folder() -> Option<std::path::PathBuf> {
    use std::path::PathBuf;
    let var = |name: &str| {
        std::env::var_os(name)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    let dir = if let Some(dir) = var("ENTIA_CACHE") {
        dir
    } else if cfg!(windows) {
        var("LOCALAPPDATA")?.join("entia")
    } else if cfg!(target_os = "macos") {
        var("HOME")?.join("Library").join("Caches").join("entia")
    } else {
        var("XDG_CACHE_HOME")
            .or_else(|| var("HOME").map(|h| h.join(".cache")))?
            .join("entia")
    };
    std::fs::create_dir_all(&dir).ok()?;
    Some(dir)
}

/// A 64-bit FNV-1a hash: the same in every build, unlike the standard
/// library's, so a cache folder named by it stays found.
#[derive(Debug, Clone, Copy)]
pub struct Fnv(pub u64);

impl Default for Fnv {
    fn default() -> Self {
        Fnv(0xcbf2_9ce4_8422_2325)
    }
}

impl Fnv {
    /// Adds `text`, and a separator so that `("ab", "c")` and `("a", "bc")`
    /// differ.
    pub fn add(&mut self, text: &str) {
        for b in text.bytes().chain([0xff]) {
            self.0 ^= u64::from(b);
            self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
        }
    }
}

/// How to run Lean: `ENTIA_LEAN` when it is set, else the release
/// `certify::LEAN_VERSION` through elan when elan is installed, else
/// `lean`; it must be that release.
pub fn lean_command() -> Result<Vec<String>, String> {
    let runs = |cmd: &[String]| {
        std::process::Command::new(&cmd[0])
            .args(&cmd[1..])
            .arg("--version")
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
    };
    let candidates: Vec<Vec<String>> = match std::env::var("ENTIA_LEAN") {
        Ok(cmd) => vec![cmd.split_whitespace().map(String::from).collect()],
        Err(_) => vec![
            [
                "elan",
                "run",
                &format!("leanprover/lean4:v{LEAN_VERSION}"),
                "lean",
            ]
            .map(String::from)
            .to_vec(),
            vec!["lean".to_string()],
        ],
    };
    let mut seen = Vec::new();
    for cmd in candidates.into_iter().filter(|c| !c.is_empty()) {
        if let Some(version) = runs(&cmd) {
            if version.contains(&format!("version {LEAN_VERSION}")) {
                return Ok(cmd);
            }
            seen.push(format!("`{}` is {}", cmd.join(" "), version.trim()));
        }
    }
    Err(format!(
        "--certify needs Lean {LEAN_VERSION}: install elan (https://github.com/leanprover/elan), \
         or set ENTIA_LEAN to a `lean` of that release{}",
        match seen.is_empty() {
            true => String::new(),
            false => format!(" ({})", seen.join("; ")),
        }
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Of what was proved where `if`s end, Lean gets what a later proof needs,
    /// through any number of others, and what a script does not tell apart.
    #[test]
    fn only_what_a_proof_rests_on_is_relied_on() {
        let span = Span {
            start: entia_diagnostics::Position { line: 1, column: 1 },
            end: entia_diagnostics::Position { line: 1, column: 1 },
        };
        let proof = |name: &str, script: &str, gives, rests_on: &[(&str, usize)]| Proved {
            path: "a.entia".into(),
            span,
            what: name.into(),
            rule: None,
            script: script.into(),
            settling: Some(Settling {
                reading: 1,
                gives,
                rests_on: (rests_on.iter())
                    .map(|(line, fact)| (line.to_string(), *fact))
                    .collect(),
            }),
        };
        let x = "(declare-const x Int)\n";
        let first = proof("first", "(assert false)", Some(0), &[]);
        let unused = proof("unused", "(assert false)", Some(1), &[]);
        let second = format!("{x}(assert (> x 5))\n(assert (not (> x 4)))\n");
        let second = proof("second", &second, Some(2), &[("(assert (> x 5))", 0)]);
        let last = format!("{x}(assert (> x 4))\n(assert (< x 90))\n(assert (not (> x 3)))\n");
        let rests = [("(assert (> x 4))", 2), ("(assert (< x 90))", 1)];
        let last = proof("last", &last, None, &rests);
        let left = |proved: Vec<Proved>| -> Vec<String> {
            relied_on(proved).into_iter().map(|p| p.what).collect()
        };
        let all = vec![first, unused, second, last];
        assert_eq!(left(all.clone()), ["first", "second", "last"]);
        // Nor is Lean given what it is not to check.
        let given = relied_on(all.clone());
        assert!(!given[2].script.contains("90"), "{}", given[2].script);
        assert!(given[2].script.contains("(> x 4)"), "{}", given[2].script);
        // A fact the script says in other words is taken to be needed.
        let mut told = all;
        told[3].settling.as_mut().expect("settled").rests_on[1].0 = "(assert (> 90 x))".into();
        assert_eq!(left(told.clone()), ["first", "unused", "second", "last"]);
        assert!(relied_on(told)[3].script.contains("90"));
    }

    #[test]
    fn a_script_reads_as_a_theorem() {
        let script = "(declare-const |n| Int)\n(declare-fun |f| (Int) Bool)\n\
                      (assert (>= |n| 0))\n(assert (not (=> (|f| |n|) (> (+ |n| 1) 0))))";
        let text = statement("t", script, None).expect("stated");
        assert_eq!(
            text,
            "theorem t («n» : Int) («f» : Int → Prop)\n    (h0 : («n» ≥ (0 : Int)))\n    \
             (h1 : (¬ ((«f» «n») → ((«n» + (1 : Int)) > (0 : Int))))) :\n    False"
        );
    }

    /// The theorems are written for the Lean the proofs use.
    #[test]
    fn the_lean_release_is_the_proofs_one() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/lean-toolchain");
        let toolchain = std::fs::read_to_string(path).expect("proofs/lean-toolchain");
        assert_eq!(
            toolchain.trim(),
            format!("leanprover/lean4:v{LEAN_VERSION}")
        );
    }

    /// Hints are only in the proof: the statement is the script word for
    /// word, and the theorem ends with it, given the helper.
    #[test]
    fn the_theorem_states_the_script() {
        let script = "(declare-const |x| Int)(declare-const |y| Int)\
                      (assert (exists ((|i| Int)) (> |i| |x|)))(assert (not (>= (* |x| |y|) 0)))";
        let text = theorem(3, script, TRIES[0]).expect("stated");
        let main = statement("obligation3", script, None).expect("stated");
        assert!(
            text.contains(&format!("{main} :=\n  obligation3Named")),
            "{text}"
        );
        assert!(text.contains("have := entiaIntSigns «x» «y»"), "{text}");
        assert!(text.contains("(«∃0» : Prop)"), "{text}");
    }

    /// `{core}` keeps the named existentials the solver's core reads, with
    /// their definitions (and instances), and clears the others: here the
    /// core is the two facts about `x`, and `«∃1»` (about `y`) is left out
    /// of the proof (SPEC.md §7.48.1). The statement still has them all.
    #[test]
    fn core_keeps_only_the_named_existentials_it_reads() {
        let script = "(declare-const |x| Int)(declare-const |y| Int)\
                      (assert (exists ((|i| Int)) (and (>= |i| 0) (<= |i| 1) (> |i| |x|))))\
                      (assert (not (exists ((|j| Int)) (and (>= |j| 0) (<= |j| 1) (> |j| |y|)))))\
                      (assert (> |x| 5))";
        let text = theorem(0, script, TRIES[10]).expect("stated");
        assert!(text.contains("(e0 : «∃0» = "), "{text}");
        // Neither the assertion that is not needed nor the name only it reads.
        assert!(!text.contains("(e1 : "), "{text}");
        assert!(!text.contains("(h1 : "), "{text}");
        assert!(text.contains("(h2 : "), "{text}");
        // Without `{core}`, every one keeps its definition and instances.
        let text = theorem(0, script, TRIES[5]).expect("stated");
        assert!(!text.contains("clear"), "{text}");
    }

    /// The obligation `answersPickAnOption` of the questionnaire app's
    /// `answer` command (the solver's script, focused, as recorded): with
    /// the definitions of named existentials its core does not read,
    /// `grind` gave up on it in every try (E0314); from its core alone
    /// it is proved at once. Needs Lean, as the test below.
    #[test]
    fn core_without_unread_existentials_proves_the_questionnaire_answer() {
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let script = include_str!("../testdata/core-reads-few-named.smt2");
        let ran = run(&lean, &[script], &[(0, TRIES[10])]).expect("Lean ran");
        assert_eq!(ran, vec![(0, Outcome::Rechecked)]);
    }

    /// Two `if`s that test the same existential at the position a rule is
    /// read at test one named predicate, so that `grind` decides both at
    /// once; and a product at such a position is as large as each of its
    /// factors. Needs Lean, as the test below.
    #[test]
    fn existentials_and_products_at_positions_are_read() {
        let tested = "(exists ((k Int)) (and (<= 0 k) (< k n) (= (f x k) y)))";
        let script = format!(
            "(declare-const n Int)(declare-const y Int)(declare-const w Int)\
             (declare-fun f (Int Int) Int)(declare-fun q (Int) Int)\
             (assert (>= w 1))\
             (assert (forall ((x Int)) (=> (>= x 0) (>= (q x) 1))))\
             (assert (not (forall ((x Int)) (=> (>= x 0) \
             (> (+ (ite {tested} (* w (q x)) 1) (ite {tested} 0 1)) 0)))))"
        );
        let text = theorem(0, &script, TRIES[14]).expect("stated");
        assert_eq!(text.matches("(t0 : ").count(), 1, "{text}");
        assert!(!text.contains("(t1 : "), "{text}");
        assert!(text.contains("entiaIntAbove"), "{text}");
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let ran = run(&lean, &[script.as_str()], &[(0, TRIES[14])]).expect("Lean ran");
        assert_eq!(ran, vec![(0, Outcome::Rechecked)]);
    }

    /// The core guarantee: a script with a model (as a wrong answer of the
    /// solver would give) is never re-checked, and a true one is. Needs
    /// Lean; skipped without it unless `ENTIA_REQUIRE_LEAN` is set (the
    /// `certify` step of scripts/check.sh sets it).
    #[test]
    fn a_false_proof_is_not_rechecked() {
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let wrong = "(declare-const x Int)(assert (> x 0))(assert (< x 10))";
        let right = "(declare-const x Int)(assert (> x 0))(assert (< x 1))";
        let outcome = recheck(&lean, &[wrong, right]).expect("Lean ran");
        assert_eq!(outcome, vec![Outcome::NotProved, Outcome::Rechecked]);
    }

    /// A remembered tactic only orders the tries: one that does not prove
    /// the script costs a try, and the script is then tried with every
    /// tactic as without it; a false script stays not re-checked whatever
    /// is remembered; what is kept is what proved it; and a file that
    /// names no tactic of [`TRIES`] is not read. Needs Lean, as the test
    /// above.
    #[test]
    fn a_remembered_tactic_only_orders_the_tries() {
        let dir = std::env::temp_dir().join(format!("entia-remembered-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let remembered = Remembered::in_folder(dir.clone()).expect("a folder");
        let square =
            "(declare-const side Int)(assert (> side 2))(assert (not (> (* side side) 4)))";
        let wrong = "(declare-const x Int)(assert (> x 0))(assert (< x 10))";
        let linear = "(declare-const x Int)(assert (> x 0))(assert (< x 1))";
        std::fs::write(remembered.path(linear), "sorry").expect("written");
        assert_eq!(remembered.tactic(linear), None);
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                let _ = std::fs::remove_dir_all(&dir);
                return;
            }
            Err(why) => panic!("{why}"),
        };
        // `grind` alone does not prove `square` (it needs the products).
        remembered.keep(square, TRIES[0]);
        remembered.keep(wrong, TRIES[9]);
        let outcome =
            recheck_remembering(&lean, &[square, wrong, linear], Some(&remembered)).expect("ran");
        assert_eq!(
            outcome,
            vec![Outcome::Rechecked, Outcome::NotProved, Outcome::Rechecked]
        );
        assert_eq!(remembered.tactic(square), Some(TRIES[1]));
        assert_eq!(remembered.tactic(wrong), Some(TRIES[9]));
        assert!(!remembered.path(linear).exists());
        // Remembered, `square` is proved by its tactic at the first try.
        let outcome = recheck_remembering(&lean, &[square], Some(&remembered)).expect("ran");
        assert_eq!(outcome, vec![Outcome::Rechecked]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A remembered try that fails in any way (here Lean stops, as it
    /// would for a tactic that crashes it; one that cannot be stated takes
    /// the same way) leaves the script to every try in order: it is
    /// re-checked as without the folder, and the remembered tactic is
    /// replaced. Needs Lean and a shell.
    #[cfg(unix)]
    #[test]
    fn a_failing_remembered_try_is_not_final() {
        use std::os::unix::fs::PermissionsExt as _;
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let dir = std::env::temp_dir().join(format!("entia-failing-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let remembered = Remembered::in_folder(dir.join("tactics")).expect("a folder");
        // A Lean that stops (exit 134) on any file with a `{witnesses}` try.
        let stops = dir.join("lean.sh");
        std::fs::write(
            &stops,
            format!(
                "#!/bin/sh\ninput=$(cat)\ncase \"$input\" in *all_goals*) exit 134;; esac\n\
                 printf '%s\\n' \"$input\" | exec {} \"$@\"\n",
                lean.join(" ")
            ),
        )
        .expect("written");
        std::fs::set_permissions(&stops, std::fs::Permissions::from_mode(0o755)).expect("mode");
        let stops = vec![stops.to_string_lossy().into_owned()];
        let linear = "(declare-const x Int)(assert (> x 0))(assert (< x 1))";
        remembered.keep(linear, TRIES[8]);
        let outcome = recheck_remembering(&stops, &[linear], Some(&remembered)).expect("ran");
        assert_eq!(outcome, vec![Outcome::Rechecked]);
        // Proved by the first try, so nothing is remembered any more.
        assert!(!remembered.path(linear).exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A try that did not prove a script before the tries in order (here
    /// a remembered one) is not run again among them: Lean would give the
    /// same answer. `square` is not proved by `grind` alone, so Lean runs
    /// twice (the remembered `grind`, then the products), not three times.
    /// Needs Lean and a shell.
    #[cfg(unix)]
    #[test]
    fn a_failed_try_is_not_run_again() {
        use std::os::unix::fs::PermissionsExt as _;
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let dir = std::env::temp_dir().join(format!("entia-tried-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let remembered = Remembered::in_folder(dir.join("tactics")).expect("a folder");
        // A Lean that notes each run.
        let counted = dir.join("lean.sh");
        let runs = dir.join("runs");
        std::fs::write(
            &counted,
            format!(
                "#!/bin/sh\necho run >> '{}'\nexec {} \"$@\"\n",
                runs.display(),
                lean.join(" ")
            ),
        )
        .expect("written");
        std::fs::set_permissions(&counted, std::fs::Permissions::from_mode(0o755)).expect("mode");
        let counted = vec![counted.to_string_lossy().into_owned()];
        let square =
            "(declare-const side Int)(assert (> side 2))(assert (not (> (* side side) 4)))";
        remembered.keep(square, TRIES[0]);
        let outcome = recheck_remembering(&counted, &[square], Some(&remembered)).expect("ran");
        assert_eq!(outcome, vec![Outcome::Rechecked]);
        assert_eq!(remembered.tactic(square), Some(TRIES[1]));
        let runs = std::fs::read_to_string(&runs).expect("runs noted");
        assert_eq!(runs.lines().count(), 2);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A product of two unknowns: Lean is given the products of the
    /// script's comparisons, and re-checks the proof (V5b). Needs Lean,
    /// as the test above.
    #[test]
    fn products_of_two_unknowns_are_rechecked() {
        let square =
            "(declare-const side Int)(assert (> side 2))(assert (not (> (* side side) 4)))";
        let area = "(declare-const a Real)(declare-const b Real)\
                    (assert (and (> a 1.5) (> b 2.0)))(assert (<= (* a b) 3.0))";
        let text = theorem(0, square, TRIES[1]).expect("stated");
        assert!(
            text.contains(
                "theorem obligation0Product0 («side» : Int) :\n    \
                 («side» > (2 : Int)) → («side» > (2 : Int)) → \
                 0 ≤ («side» - ((2 : Int) + 1)) * («side» - ((2 : Int) + 1))"
            ),
            "{text}"
        );
        assert!(
            text.contains("have := obligation0Product0 «side»"),
            "{text}"
        );
        // Fractions are scaled away: `a > 3 / 2` is `2 * a - 3`.
        let text = theorem(0, area, TRIES[1]).expect("stated");
        assert!(text.contains("(((2 : Rat) * «a») - (3 : Rat))"), "{text}");
        assert!(nonlinear(square) && nonlinear(area));
        assert!(!nonlinear("(declare-const x Int)(assert (> (* 2 x) 2))"));
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let wrong = "(declare-const side Int)(assert (> side 2))(assert (not (> (* side side) 9)))";
        let outcome = recheck(&lean, &[square, area, wrong]).expect("Lean ran");
        assert_eq!(
            outcome,
            vec![Outcome::Rechecked, Outcome::Rechecked, Outcome::NotProved]
        );
    }

    /// A product inside a `forall` (a field of every entity a loop
    /// changes): what the comparisons say of it is stated for every
    /// position, as it is outside one (regression: `E0314` for loops in
    /// loops once whole actions were proved at once). Needs Lean, as the
    /// test above.
    #[test]
    fn products_at_every_position_are_rechecked() {
        // `size` and `cost` of every item in a list in a list, by `n`.
        let program = |size: &str, goal: &str| {
            format!(
                "(declare-const n Int)(declare-fun size (Int Int) Int)\
                 (declare-fun cost (Int) Int)\
                 (assert (>= n 1))\
                 (assert (forall ((i Int)(j Int)) (> (size i j) {size})))\
                 (assert (forall ((i Int)) (>= (cost i) 2)))\
                 (assert (not {goal}))"
            )
        };
        let one = program("3", "(forall ((a Int)(b Int)) (> (* (size a b) n) 3))");
        // The two factors at positions of their own.
        let two = program(
            "3",
            "(forall ((a Int)(b Int)(c Int)) (>= (* (size a b) (cost c)) 8))",
        );
        // An `exists` that is false at every position.
        let named = program("3", "(not (exists ((a Int)) (< (* (cost a) n) 2)))");
        let wrong = program("3", "(forall ((a Int)(b Int)) (> (* (size a b) n) 4))");
        assert!([&one, &two, &named].iter().all(|s| nonlinear(s)));
        let text = theorem(0, &one, TRIES[1]).expect("stated");
        assert!(
            text.contains(
                "have := fun («at 0» : Int) («at 1» : Int) => \
                 entiaIntSigns («size» «at 0» «at 1») «n»"
            ),
            "{text}"
        );
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let outcome = recheck(&lean, &[&one, &two, &named, &wrong]).expect("Lean ran");
        assert_eq!(
            outcome,
            vec![
                Outcome::Rechecked,
                Outcome::Rechecked,
                Outcome::Rechecked,
                Outcome::NotProved
            ]
        );
    }

    /// What a rule says of every position without naming it (`n > 0`, known
    /// in any round of a loop that ran) is read at a position its
    /// conditions allow (regression: `E0314` for a command's `ensures` read
    /// after a loop in a loop). Needs Lean, as the test above.
    #[test]
    fn a_rule_about_no_position_is_rechecked() {
        let program = |rule: &str| {
            format!(
                "(declare-const n Int)(declare-const m Int)(declare-const go Bool)\
                 (assert go)(assert (>= m 1)){rule}(assert (not (> n 0)))"
            )
        };
        let good = [
            // The first round of one loop and a round named in the other.
            "(assert (forall ((i Int)(j Int)) (=> (and true (and (<= 1 i) (<= i 3)) \
             (and (<= 1 j) (<= j 2)) (= j 2)) (> n 0))))",
            // To an end that is not a number, and from one round to the next.
            "(assert (forall ((i Int)(j Int)) (=> (and (<= 1 i) (<= i m) (<= i j) (<= j m)) \
             (> n 0))))",
            // Ends that are left out, a last one only.
            "(assert (forall ((i Int)(j Int)) (=> (and (< 0 i) (< j i)) (> n 0))))",
            // Inside other rules, and beside them.
            "(assert (=> go (and (>= m 0) (forall ((i Int)) (=> (= i 4) \
             (forall ((j Int)) (=> (and (<= i j)) (> n 0))))) (>= m 1))))",
        ]
        .map(program);
        // No round has the position the rule is about.
        let wrong = program(
            "(assert (forall ((i Int)(j Int)) (=> (and (<= 1 i) (<= i 3) (= j 2) (<= j 1)) \
             (> n 0))))",
        );
        let lean = match lean_command() {
            Ok(lean) => lean,
            Err(why) if std::env::var_os("ENTIA_REQUIRE_LEAN").is_none() => {
                eprintln!("skipped: {why}");
                return;
            }
            Err(why) => panic!("{why}"),
        };
        let tried: Vec<(usize, &str)> = (0..5).map(|i| (i, TRIES[16])).collect();
        let scripts: Vec<&str> = good.iter().chain([&wrong]).map(String::as_str).collect();
        let ran = run(&lean, &scripts, &tried).expect("Lean ran");
        for (i, o) in ran {
            let right = if i < 4 {
                Outcome::Rechecked
            } else {
                Outcome::NotProved
            };
            assert_eq!(o, right, "{}", scripts[i]);
        }
    }

    /// A fraction too fine for a number too large is not scaled (the
    /// comparison is left out), never a wrong or overflowing number.
    #[test]
    fn large_numbers_are_not_scaled() {
        let script = "(declare-const x Real)(declare-const y Real)\
                      (assert (> (+ x 0.0000000001) 123456789012345678901234567890.0))\
                      (assert (> (* x y) 1.5))";
        let mut reader = Reader {
            naming: true,
            ..Reader::default()
        };
        render(&mut reader, script).expect("stated");
        let big = reader.slacks.first().expect("a comparison");
        assert!(scale(big).is_none());
        let small = reader
            .slacks
            .iter()
            .find(|s| s.from.contains("«y»"))
            .expect("one");
        assert!(scale(small).is_some());
        let text = theorem(0, script, TRIES[1]).expect("stated");
        assert!(text.contains("Product0"), "{text}");
    }

    #[test]
    fn axioms_are_read() {
        let out = "'obligation0' depends on axioms: [propext, sorryAx]\n\
                   <stdin>:3:1: warning: x\n'obligation1' does not depend on any axioms\n";
        let read = axioms(out);
        assert_eq!(read["obligation0"], vec!["propext", "sorryAx"]);
        assert!(read["obligation1"].is_empty());
    }

    #[test]
    fn decimals_are_fractions() {
        assert_eq!(decimal("12.50"), Some((25, 2)));
        assert_eq!(decimal("3.0"), Some((3, 1)));
        assert_eq!(decimal("3"), None);
    }

    #[test]
    fn what_cannot_be_stated_says_so() {
        assert!(theorem(0, "(declare-const x Int)(assert (= (/ x 2) 1))", "grind").is_err());
        assert!(theorem(0, "(declare-const x String)", "grind").is_err());
    }

    #[test]
    fn errors_are_read_by_line() {
        let out = "<stdin>:12:2: error: `grind` failed\n<stdin>:3:1: warning: unused\n\
                   <stdin>:20:8: warning: declaration uses 'sorry'\n";
        assert_eq!(error_lines(out), vec![12, 20]);
    }
}
