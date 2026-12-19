//! Runs of any length (SPEC.md §7.47.4): whether some run, however long,
//! gets to the example of an action, asked of Z3's solver for Horn
//! clauses (Spacer). The aggregates a program can make are the least set
//! that holds the ones every constructor makes and the one every change
//! action makes from one in it, when the aggregate before it keeps its
//! invariants; the question is whether the example's aggregate is in it.
//!
//! - Z3 finds a derivation (`unsat` for the clauses): some run gets there.
//!   Nothing is shown from it: the run itself is looked for by `search`,
//!   longer and longer, so that what is shown is read as every other run
//!   is.
//! - Z3 finds a set that holds every aggregate made and keeps out the
//!   example (`sat`, its model): no run of any length gets there. Its
//!   parts that Entia can write are offered as helper invariants, which
//!   `helper` then checks as it checks its own (§7.47.2).
//!
//! Only aggregates whose fields are numbers, truth values, texts, options
//! and values of those are asked: the solver for Horn clauses reads no
//! lists, and no functions of positions, sums or text functions.

use super::*;
use crate::sums::{S, parse, print};

/// The resource limit of the search over runs of any length: the same on
/// every machine.
const ANY_BUDGET: u32 = 20_000_000;

/// The name of the set of aggregates a program can make in the clauses.
const MADE: &str = "|reach made|";

/// What the search over runs of any length says.
pub(in crate::reach) enum Any {
    /// Some run gets there.
    Reached,
    /// No run gets there: `lemmas` are the parts of the set Z3 found
    /// that Entia can write (each an SMT-LIB term over `x!0`, `x!1`, ...,
    /// the parts of the aggregate in the order `flatten` gives them).
    Unreached { lemmas: Vec<Lemma> },
    /// Not asked, or no answer.
    Unknown,
}

/// What a part of an aggregate is, as Entia names it.
#[derive(Clone, Debug, PartialEq)]
pub(in crate::reach) enum Slot {
    /// An `Int` field, by its name.
    Int(String),
    /// A `Bool` field.
    Bool(String),
    /// Whether an option field holds something.
    Set(String),
    /// A `String` field: only compared for being the same.
    Text(String),
    /// The state of a dimension, by its index.
    Tag(usize),
    /// A part Entia has no simple word for (a text, a part of a value).
    Other,
}

/// The parts of an aggregate as SMT terms with their sorts.
pub(in crate::reach) type Parts = Vec<(String, &'static str)>;

/// The parts of `sym` as SMT terms with their sorts, and what each is;
/// `None` for a list or an aggregate.
fn flatten(
    sym: &Sym,
    name: Option<&str>,
    out: &mut Vec<(String, &'static str)>,
    slots: &mut Vec<Slot>,
) -> Option<()> {
    let slot = |kind: fn(String) -> Slot| name.map_or(Slot::Other, |n| kind(n.to_string()));
    match sym {
        Sym::Bool(t) => {
            out.push((t.clone(), "Bool"));
            slots.push(slot(Slot::Bool));
        }
        Sym::Int(t) => {
            out.push((t.clone(), "Int"));
            slots.push(slot(Slot::Int));
        }
        Sym::Dec(t) => {
            out.push((t.clone(), "Real"));
            slots.push(Slot::Other);
        }
        Sym::Text(t) => {
            out.push((t.clone(), "Int"));
            slots.push(slot(Slot::Text));
        }
        Sym::Option { some, value } => {
            out.push((some.clone(), "Bool"));
            slots.push(slot(Slot::Set));
            flatten(value, None, out, slots)?;
        }
        Sym::Record(_, fields) => {
            for field in fields {
                flatten(field, None, out, slots)?;
            }
        }
        Sym::Choice { tag, cases } => {
            out.push((tag.clone(), "Int"));
            slots.push(Slot::Other);
            for case in cases {
                flatten(case, None, out, slots)?;
            }
        }
        Sym::Entity { fields, tags, .. } => {
            for field in fields {
                flatten(field, None, out, slots)?;
            }
            for tag in tags {
                out.push((tag.clone(), "Int"));
                slots.push(Slot::Other);
            }
        }
        Sym::List(_) | Sym::Items(..) | Sym::Aggregate(_) => return None,
    }
    Some(())
}

/// The parts of an aggregate between two calls, with what each is.
pub(in crate::reach) fn flat_state(
    aggregate: &Aggregate,
    state: &State,
) -> Option<(Parts, Vec<Slot>)> {
    let mut out = Vec::new();
    let mut slots = Vec::new();
    for (k, (field, sym)) in aggregate.fields.iter().zip(&state.fields).enumerate() {
        // The identity is a text: never part of a helper.
        let name = (k != aggregate.key).then_some(field.name.as_str());
        flatten(sym, name, &mut out, &mut slots)?;
    }
    for (d, tag) in state.tags.iter().enumerate() {
        out.push((tag.clone(), "Int"));
        slots.push(Slot::Tag(d));
    }
    Some((out, slots))
}

/// An aggregate about which nothing is known but that it keeps its
/// types' rules and its invariants, its parts named after `prefix`.
pub(in crate::reach) fn fresh_state(
    unit: &mut Unit<'_>,
    aggregate: &Aggregate,
    prefix: &str,
    assumed: &mut Vec<String>,
) -> State {
    let program = unit.program;
    let index = program
        .aggregates
        .iter()
        .position(|a| a.name == aggregate.name)
        .expect("a declared aggregate");
    let fields: Vec<Sym> = aggregate
        .fields
        .iter()
        .zip(&program.aggregate_fields[index])
        .map(|(f, ty)| unit.any(ty, &format!("{prefix}{}", f.name), false))
        .collect();
    let mut tags = Vec::new();
    for dim in &aggregate.dims {
        let tag = unit.constant(&format!("{prefix}{}", dim.name), "Int", None);
        assumed.push(format!("(and (<= 0 {tag}) (< {tag} {}))", dim.states.len()));
        tags.push(tag);
    }
    let state = State { fields, tags };
    unit.valid(
        &Ty::Aggregate(aggregate.name.clone()),
        &Sym::Aggregate(state.fields.clone()),
        assumed,
    );
    for rule in 0..aggregate.rules.len() {
        let term = unit.rule_on(&aggregate.rules, rule, &state);
        assumed.push(term);
    }
    state
}

/// Asks whether some run of any length ends with `target` breaking the
/// invariant of `goal`.
pub(in crate::reach) fn any_length(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    goal: &RuleAt,
) -> Any {
    let mut unit = Unit::new(program, &[]);
    let mut clauses = Vec::new();
    let mut sorts: Option<Vec<&'static str>> = None;
    // A call left out (not read exactly) makes the set Z3 finds say
    // nothing of the runs with it.
    let mut complete = true;
    let mut made = Vec::new();
    let steps: Vec<(&ProofStep, bool)> = aggregate
        .run_steps
        .iter()
        .map(|s| (s, false))
        .chain([(target, true)])
        .collect();
    for (k, (step, query)) in steps.into_iter().enumerate() {
        let consts = unit.consts.len();
        let extra = unit.extra.len();
        let outer = unit.approximate;
        // A call of an unknown kept function (SPEC.md §7.50.6) is not read
        // exactly either.
        let outer_kept = std::mem::replace(&mut unit.kept_called, false);
        unit.approximate = false;
        let prefix = format!("#{k} ");
        let mut facts = Vec::new();
        let before = match step.create {
            true => None,
            false => {
                let state = fresh_state(&mut unit, aggregate, &prefix, &mut facts);
                let Some((parts, _)) = flat_state(aggregate, &state) else {
                    return Any::Unknown;
                };
                let args: Vec<String> = parts.iter().map(|(t, _)| t.clone()).collect();
                facts.push(format!("({MADE} {})", args.join(" ")));
                Some(state)
            }
        };
        let read = unit.read_step(
            aggregate,
            step,
            before.as_ref(),
            &|n| format!("{prefix}{n}"),
            false,
            &mut facts,
        );
        facts.push(read.ok.clone());
        let mut real = !has_unknown(step);
        for (i, (param, ty)) in read.env.params.iter().zip(&step.refined).enumerate() {
            if !matches!(role(step, i), Role::Argument) {
                continue;
            }
            let mut unmade = false;
            match unit.entity_made(param, &mut made, &mut unmade) {
                Some(term) => facts.push(term),
                None => real &= plain(program, ty, 0),
            }
            real &= !unmade;
        }
        let head = match query {
            true => {
                let term = unit.rule_at(&read.env, &aggregate.rules, goal);
                real &= !term.contains("#unknown");
                facts.push(format!("(not {term})"));
                "false".to_string()
            }
            false => {
                let Some((parts, _)) = flat_state(aggregate, &read.after) else {
                    return Any::Unknown;
                };
                let these: Vec<&'static str> = parts.iter().map(|(_, s)| *s).collect();
                if sorts.as_ref().is_some_and(|s| *s != these) {
                    return Any::Unknown;
                }
                sorts = Some(these);
                let args: Vec<String> = parts.into_iter().map(|(t, _)| t).collect();
                format!("({MADE} {})", args.join(" "))
            }
        };
        real &= !unit.approximate && !unit.kept_called;
        unit.approximate = outer;
        unit.kept_called |= outer_kept;
        if !real {
            if query {
                return Any::Unknown;
            }
            complete = false;
            continue;
        }
        facts.extend(unit.extra[extra..].iter().cloned());
        let mut bound: Vec<String> = Vec::new();
        for (name, sort) in &unit.consts[consts..] {
            let var = format!("({name} {sort})");
            if !bound.contains(&var) {
                bound.push(var);
            }
        }
        let body = format!("(=> (and true {}) {head})", facts.join(" "));
        clauses.push(match bound.is_empty() {
            true => format!("(assert {body})"),
            false => format!("(assert (forall ({}) {body}))", bound.join(" ")),
        });
    }
    // What the clauses cannot read.
    if !unit.funs.is_empty()
        || !unit.kept_funs.is_empty()
        || !unit.sums.facts.is_empty()
        || !unit.sums.prefixes.is_empty()
        || unit.uses_length
        || unit.uses_trim
        || unit.uses_to_int
    {
        return Any::Unknown;
    }
    let Some(sorts) = sorts else {
        return Any::Unknown;
    };
    let mut script = format!("(declare-fun {MADE} ({}) Bool)\n", sorts.join(" "));
    for clause in &clauses {
        script.push_str(clause);
        script.push('\n');
    }
    let Some(solver) = z3::Solver::new_for_logic("HORN") else {
        return Any::Unknown;
    };
    let mut params = z3::Params::new();
    params.set_u32("rlimit", ANY_BUDGET);
    if solver.set_params(&params).is_err() || solver.load_smtlib2(script).is_err() {
        return Any::Unknown;
    }
    match solver.check() {
        z3::SatResult::Unsat => Any::Reached,
        z3::SatResult::Sat if complete => {
            let Some(model) = solver.get_model() else {
                return Any::Unknown;
            };
            // What each part of an aggregate is.
            let mut scratch = Unit::new(program, &[]);
            let state = fresh_state(&mut scratch, aggregate, "", &mut Vec::new());
            let Some((_, slots)) = flat_state(aggregate, &state) else {
                return Any::Unknown;
            };
            Any::Unreached {
                lemmas: lemmas(&model.to_string())
                    .into_iter()
                    .filter_map(|smt| {
                        let text = lemma_text(&smt, &slots, aggregate)?;
                        Some(Lemma { smt, text })
                    })
                    .collect(),
            }
        }
        _ => Any::Unknown,
    }
}

/// The parts of the set of a model: the conjuncts of its definition,
/// which Z3 prints as `reach made -> { body }`, the parts of the
/// aggregate written `(:var i)`.
fn lemmas(model: &str) -> Vec<String> {
    let Some(start) = model.find("reach made -> {") else {
        return Vec::new();
    };
    let rest = &model[start + "reach made -> {".len()..];
    let Some(end) = rest.rfind('}') else {
        return Vec::new();
    };
    let mut body = rest[..end].trim().to_string();
    while let Some(at) = body.find("(:var ") {
        let Some(close) = body[at..].find(')') else {
            return Vec::new();
        };
        let index = body[at + "(:var ".len()..at + close].trim().to_string();
        body.replace_range(at..at + close + 1, &format!("x!{index}"));
    }
    let Some(body) = parse(&body) else {
        return Vec::new();
    };
    // One clause per lemma: what Z3 writes as a disjunction of cases is
    // multiplied out first.
    let Some(clauses) = cnf(&body, true) else {
        return Vec::new();
    };
    let mut out: Vec<String> = Vec::new();
    for mut clause in clauses {
        clause.dedup();
        let text = match clause.len() {
            1 => print(&clause[0]),
            _ => {
                let mut items = vec![S::Atom("or".to_string())];
                items.extend(clause);
                print(&S::List(items))
            }
        };
        if !out.contains(&text) {
            out.push(text);
        }
    }
    out
}

/// The most clauses a lemma is multiplied out into.
const CLAUSES: usize = 64;

/// `s` (or its negation, when not `positive`) as clauses of literals.
fn cnf(s: &S, positive: bool) -> Option<Vec<Vec<S>>> {
    let op = match s {
        S::List(items) => match items.first() {
            Some(S::Atom(op)) => op.as_str(),
            _ => "",
        },
        S::Atom(a) if a == "true" || a == "false" => {
            let truth = (a == "true") == positive;
            return Some(match truth {
                true => Vec::new(),
                false => vec![Vec::new()],
            });
        }
        S::Atom(_) => "",
    };
    let args = |s: &S| match s {
        S::List(items) => items[1..].to_vec(),
        S::Atom(_) => Vec::new(),
    };
    let all = |parts: Vec<S>, positive: bool| -> Option<Vec<Vec<S>>> {
        let mut out = Vec::new();
        for part in &parts {
            out.extend(cnf(part, positive)?);
        }
        Some(out)
    };
    let any = |parts: Vec<S>, positive: bool| -> Option<Vec<Vec<S>>> {
        let mut out: Vec<Vec<S>> = vec![Vec::new()];
        for part in &parts {
            let these = cnf(part, positive)?;
            let mut next = Vec::new();
            for a in &out {
                for b in &these {
                    next.push(a.iter().chain(b).cloned().collect());
                }
            }
            if next.len() > CLAUSES {
                return None;
            }
            out = next;
        }
        Some(out)
    };
    match (op, positive) {
        ("and", true) | ("or", false) => all(args(s), positive),
        ("or", true) | ("and", false) => any(args(s), positive),
        ("not", _) => cnf(args(s).first()?, !positive),
        ("=>", _) => {
            let parts = args(s);
            let [a, b] = parts.as_slice() else {
                return None;
            };
            let either = S::List(vec![
                S::Atom("or".to_string()),
                S::List(vec![S::Atom("not".to_string()), a.clone()]),
                b.clone(),
            ]);
            cnf(&either, positive)
        }
        _ => Some(vec![vec![match positive {
            true => s.clone(),
            false => S::List(vec![S::Atom("not".to_string()), s.clone()]),
        }]]),
    }
}

/// `lemma` with `x!i` replaced by the `i`th part of an aggregate.
pub(in crate::reach) fn instantiate(
    lemma: &str,
    parts: &[(String, &'static str)],
) -> Option<String> {
    fn go(s: &S, parts: &[(String, &'static str)]) -> Option<S> {
        Some(match s {
            S::Atom(a) => match a.strip_prefix("x!") {
                Some(i) => S::Atom(parts.get(i.parse::<usize>().ok()?)?.0.clone()),
                None => s.clone(),
            },
            S::List(items) => S::List(items.iter().map(|i| go(i, parts)).collect::<Option<_>>()?),
        })
    }
    Some(print(&go(&parse(lemma)?, parts)?))
}

// ---- writing a lemma as Entia -----------------------------------------------

/// A sum of `Int` fields times numbers, and a number.
#[derive(Default, Clone)]
struct Linear {
    terms: BTreeMap<usize, i128>,
    constant: i128,
}

fn number(s: &S) -> Option<i128> {
    match s {
        S::Atom(a) => a.parse().ok(),
        S::List(items) => match items.as_slice() {
            [S::Atom(minus), n] if minus == "-" => number(n)?.checked_neg(),
            _ => None,
        },
    }
}

fn linear(s: &S) -> Option<Linear> {
    if let Some(n) = number(s) {
        return Some(Linear {
            terms: BTreeMap::new(),
            constant: n,
        });
    }
    match s {
        S::Atom(a) => {
            let i = a.strip_prefix("x!")?.parse().ok()?;
            Some(Linear {
                terms: BTreeMap::from([(i, 1)]),
                constant: 0,
            })
        }
        S::List(items) => {
            let (S::Atom(op), args) = items.split_first()? else {
                return None;
            };
            let parts: Vec<Linear> = args.iter().map(linear).collect::<Option<_>>()?;
            match (op.as_str(), parts.as_slice()) {
                ("+", _) => {
                    let mut out = Linear::default();
                    for p in parts {
                        out.constant = out.constant.checked_add(p.constant)?;
                        for (i, c) in p.terms {
                            *out.terms.entry(i).or_default() += c;
                        }
                    }
                    Some(out)
                }
                ("-", [one]) => scaled(one, -1),
                ("-", [a, b]) => {
                    let mut out = a.clone();
                    let b = scaled(b, -1)?;
                    out.constant = out.constant.checked_add(b.constant)?;
                    for (i, c) in b.terms {
                        *out.terms.entry(i).or_default() += c;
                    }
                    Some(out)
                }
                ("*", [a, b]) if a.terms.is_empty() => scaled(b, a.constant),
                ("*", [a, b]) if b.terms.is_empty() => scaled(a, b.constant),
                _ => None,
            }
        }
    }
}

fn scaled(l: &Linear, by: i128) -> Option<Linear> {
    Some(Linear {
        terms: l
            .terms
            .iter()
            .map(|(i, c)| Some((*i, c.checked_mul(by)?)))
            .collect::<Option<_>>()?,
        constant: l.constant.checked_mul(by)?,
    })
}

/// A comparison `left op right` with `op` one of `>=`, `<=`, `=`.
fn comparison(op: &str, left: &S, right: &S) -> Option<(Linear, &'static str)> {
    let mut l = linear(left)?;
    let r = scaled(&linear(right)?, -1)?;
    l.constant = l.constant.checked_add(r.constant)?;
    for (i, c) in r.terms {
        *l.terms.entry(i).or_default() += c;
    }
    l.terms.retain(|_, c| *c != 0);
    // l op 0, with < and > made <= and >= (whole numbers).
    Some(match op {
        ">=" => (l, ">="),
        "<=" => (l, "<="),
        "=" => (l, "="),
        ">" => {
            l.constant -= 1;
            (l, ">=")
        }
        "<" => {
            l.constant += 1;
            (l, "<=")
        }
        _ => return None,
    })
}

fn negated(op: &'static str, mut l: Linear) -> Option<(Linear, &'static str)> {
    // not (l >= 0) is l <= -1; not (l <= 0) is l >= 1.
    match op {
        ">=" => {
            l.constant += 1;
            Some((l, "<="))
        }
        "<=" => {
            l.constant -= 1;
            Some((l, ">="))
        }
        _ => None,
    }
}

/// One literal of a clause.
enum Literal {
    /// The dimension is in one of these states.
    Tag(usize, Vec<usize>),
    /// Entia text.
    Data(String),
}

/// `l op 0` as Entia writes it: the fields with a positive number on the
/// left, the others and the number on the right.
fn linear_text(l: &Linear, op: &str, names: &dyn Fn(usize) -> Option<String>) -> Option<String> {
    let side = |terms: Vec<(usize, i128)>| -> Option<Vec<String>> {
        terms
            .into_iter()
            .map(|(i, c)| {
                let name = names(i)?;
                Some(match c {
                    1 => name,
                    c => format!("{c} * {name}"),
                })
            })
            .collect()
    };
    let positive: Vec<(usize, i128)> = l
        .terms
        .iter()
        .filter(|(_, c)| **c > 0)
        .map(|(i, c)| (*i, *c))
        .collect();
    let negative: Vec<(usize, i128)> = l
        .terms
        .iter()
        .filter(|(_, c)| **c < 0)
        .map(|(i, c)| (*i, -*c))
        .collect();
    let (mut left, mut right, mut op, mut constant) =
        (side(positive)?, side(negative)?, op, -l.constant);
    if left.is_empty() {
        // n op right: written the other way round.
        std::mem::swap(&mut left, &mut right);
        constant = -constant;
        op = match op {
            ">=" => "<=",
            "<=" => ">=",
            other => other,
        };
    }
    if left.is_empty() {
        return None;
    }
    // The side with more fields first: `spent + reserved <= limit`.
    if right.len() > left.len() {
        std::mem::swap(&mut left, &mut right);
        constant = -constant;
        op = match op {
            ">=" => "<=",
            "<=" => ">=",
            other => other,
        };
    }
    if constant != 0 || right.is_empty() {
        match (right.is_empty(), constant < 0) {
            (true, _) => right.push(constant.to_string()),
            (false, true) => {
                let last = right.pop().expect("a term");
                right.push(format!("{last} - {}", -constant));
            }
            (false, false) => right.push(constant.to_string()),
        }
    }
    Some(format!("{} {op} {}", left.join(" + "), right.join(" + ")))
}

fn literal(s: &S, slots: &[Slot], aggregate: &Aggregate, positive: bool) -> Option<Literal> {
    let var = |a: &str| -> Option<usize> { a.strip_prefix("x!")?.parse().ok() };
    let name_of = |i: usize| match slots.get(i)? {
        Slot::Int(name) => Some(name.clone()),
        _ => None,
    };
    match s {
        S::List(items) if matches!(items.first(), Some(S::Atom(a)) if a == "not") => {
            literal(items.get(1)?, slots, aggregate, !positive)
        }
        S::Atom(a) => match slots.get(var(a)?)? {
            Slot::Bool(name) => Some(Literal::Data(match positive {
                true => name.clone(),
                false => format!("not {name}"),
            })),
            Slot::Set(name) => Some(Literal::Data(match positive {
                true => format!("not ({name} is none)"),
                false => format!("{name} is none"),
            })),
            _ => None,
        },
        S::List(items) => {
            let [S::Atom(op), left, right] = items.as_slice() else {
                return None;
            };
            // Two texts are the same.
            if let (S::Atom(a), S::Atom(b)) = (left, right)
                && op == "="
                && let (Some(i), Some(j)) = (var(a), var(b))
                && let (Some(Slot::Text(a)), Some(Slot::Text(b))) =
                    (slots.get(i.min(j)), slots.get(i.max(j)))
            {
                return Some(Literal::Data(match positive {
                    true => format!("{a} = {b}"),
                    false => format!("not ({a} = {b})"),
                }));
            }
            let (l, op) = comparison(op, left, right)?;
            // A test of one dimension alone: the states where it holds.
            if let [(i, c)] = l
                .terms
                .iter()
                .map(|(i, c)| (*i, *c))
                .collect::<Vec<_>>()
                .as_slice()
                && let Slot::Tag(d) = slots.get(*i)?
            {
                let holds = |s: i128| {
                    let v = c * s + l.constant;
                    let truth = match op {
                        ">=" => v >= 0,
                        "<=" => v <= 0,
                        _ => v == 0,
                    };
                    truth == positive
                };
                let states = (0..aggregate.dims[*d].states.len())
                    .filter(|&s| holds(s as i128))
                    .collect();
                return Some(Literal::Tag(*d, states));
            }
            let (l, op) = match positive {
                true => (l, op),
                false => negated(op, l)?,
            };
            Some(Literal::Data(linear_text(&l, op, &name_of)?))
        }
    }
}

/// A lemma as Entia writes it: a clause, its tests of states first,
/// written `status is A implies ...`; `None` when a part has no simple
/// word in Entia.
pub(in crate::reach) fn lemma_text(
    lemma: &str,
    slots: &[Slot],
    aggregate: &Aggregate,
) -> Option<String> {
    let s = parse(lemma)?;
    let parts: Vec<S> = match &s {
        S::List(items) if matches!(items.first(), Some(S::Atom(a)) if a == "or") => {
            items[1..].to_vec()
        }
        other => vec![other.clone()],
    };
    // Per dimension, the states in which the clause needs its data.
    let mut within: Vec<Vec<usize>> = aggregate
        .dims
        .iter()
        .map(|d| (0..d.states.len()).collect())
        .collect();
    let mut data = Vec::new();
    for part in &parts {
        match literal(part, slots, aggregate, true)? {
            Literal::Tag(d, states) => within[d].retain(|s| !states.contains(s)),
            Literal::Data(text) => {
                if !data.contains(&text) {
                    data.push(text);
                }
            }
        }
    }
    let mut tests = Vec::new();
    for (d, states) in within.iter().enumerate() {
        let dim = &aggregate.dims[d];
        if states.is_empty() {
            // Its tests of states always hold: it says nothing.
            return None;
        }
        if states.len() == dim.states.len() {
            continue;
        }
        let each: Vec<String> = states
            .iter()
            .map(|&s| format!("{} is {}", dim.name, dim.states[s].name))
            .collect();
        tests.push(match each.len() {
            1 => each[0].clone(),
            _ => format!("({})", each.join(" or ")),
        });
    }
    let data = match data.len() {
        0 => "false".to_string(),
        1 => data[0].clone(),
        _ => data
            .iter()
            .map(|d| format!("({d})"))
            .collect::<Vec<_>>()
            .join(" or "),
    };
    Some(match (tests.is_empty(), data.as_str()) {
        (true, _) => data,
        (false, "false") => format!("not ({})", tests.join(" and ")),
        (false, _) => format!("{} implies {data}", tests.join(" and ")),
    })
}
