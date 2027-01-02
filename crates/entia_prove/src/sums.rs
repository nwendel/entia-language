//! Sums over a range of positions (SPEC.md §7.46, V3).
//!
//! A loop that only adds to the `var`s declared before it (`total :=
//! total + ...`, also inside an `if`) is read exactly: after the loop each
//! such `var` is what it was plus the sum, over the loop's numbers, of
//! what one round adds. This module writes such a sum as solver terms.
//!
//! What one round adds is a term in the round's number `p`. It is put in
//! a normal form, a polynomial whose atoms are terms (an `if` becomes
//! `b + [c] * (a - b)`, with `[c]` 1 where `c` holds and 0 elsewhere), and
//! the sum is taken monomial by monomial, by the facts of
//! `proofs/Entia/Core/Sums.lean`:
//!
//! - what does not depend on `p` comes out of the sum (`sumRange_mul`,
//!   `sumRange_add`);
//! - `[p = k]` keeps the one round `k` (`sumRange_point`);
//! - `[p < k]`, `[p >= k]` and the like narrow the range (`sumRange_atMost`,
//!   `sumRange_atLeast`);
//! - a term that is `f(p)` before a place `k` and `f(p + 1)` from it on, as
//!   an item removed from a list leaves its terms, is the sum of `f` over
//!   one round more less `f(k)` (`sumRange_remove`), after the places changed
//!   since are taken out (`sumRange_change`);
//! - a term that reads only `p + k`, `p - k` or `k - p` is summed over the
//!   range moved by `k`, or turned round (`sumRange_move`, `sumRange_back`);
//! - a sum over the items a loop appended to a list is one over the rounds
//!   that appended them (`sumRange_made`), of the sum over the items of a round
//!   where one may append several (`sumRange_parts`, SPEC.md §7.46.13), and one
//!   over a list that had items before is a sum for each part
//!   (`sumRange_split`) (SPEC.md §7.46.12);
//! - a sum is at most another over the same rounds where each term is, by no less
//!   than any one of them is (`sumRange_le`, `sumRange_le_by`: as many items that pass
//!   as there are, so all pass, SPEC.md §7.46.23), and what a goal, or what is known,
//!   adds up of several is one such sum (`sumRange_add`, `sumRange_mul`); given only
//!   when a proof fails without it ([`Sums::with_more`]);
//! - any other monomial `m` is `P(hi) - P(lo - 1)` for a function `P`
//!   with `P(t) - P(t - 1) = m(t)` (`sumRange_steps`, `prefix_step`): such a
//!   `P` exists for every `m`, so declaring it and stating that difference
//!   at the ends used adds no assumption. A sum of 0s and 1s is between 0
//!   and the number of rounds (`sumRange_indicator`), and it is at least 1, or 2,
//!   exactly where that many of its rounds are 1 (`two_rounds`, `steps_two_points`,
//!   `steps_within`, SPEC.md §7.46.26).
//!
//! TRUSTED, as the rest of the translation (SPEC.md §7.19.4): that this
//! normal form is equal to the term, and the text it writes.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use crate::{guess, names_of, near};

mod exchanged;

/// An s-expression of SMT-LIB text.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum S {
    Atom(String),
    List(Vec<S>),
}

/// Whether something `holds`, as a script says it.
pub(super) fn sure(holds: bool) -> S {
    S::Atom(holds.to_string())
}

pub(super) fn word(word: &str) -> S {
    S::Atom(word.to_string())
}

/// All of `parts`, or where not `every` one of them any.
pub(super) fn joined(parts: Vec<S>, every: bool) -> S {
    if parts.contains(&sure(!every)) {
        return sure(!every);
    }
    let mut parts: Vec<S> = parts.into_iter().filter(|p| *p != sure(every)).collect();
    match parts.len() {
        0 => sure(every),
        1 => parts.pop().expect("one"),
        _ => {
            let op = word(if every { "and" } else { "or" });
            S::List([op].into_iter().chain(parts).collect())
        }
    }
}

/// The name of the point `i` that a sum is taken to.
fn point_name(i: usize) -> String {
    format!("|sum at {i}|")
}

pub(super) fn parse(text: &str) -> Option<S> {
    let chars: Vec<char> = text.chars().collect();
    let mut at = 0;
    let s = parse_at(&chars, &mut at)?;
    skip_space(&chars, &mut at);
    (at == chars.len()).then_some(s)
}

fn skip_space(chars: &[char], at: &mut usize) {
    while *at < chars.len() && chars[*at].is_whitespace() {
        *at += 1;
    }
}

fn parse_at(chars: &[char], at: &mut usize) -> Option<S> {
    skip_space(chars, at);
    match chars.get(*at)? {
        '(' => {
            *at += 1;
            let mut items = Vec::new();
            loop {
                skip_space(chars, at);
                match chars.get(*at)? {
                    ')' => {
                        *at += 1;
                        return Some(S::List(items));
                    }
                    _ => items.push(parse_at(chars, at)?),
                }
            }
        }
        ')' => None,
        '|' => {
            let start = *at;
            *at += 1;
            while *chars.get(*at)? != '|' {
                *at += 1;
            }
            *at += 1;
            Some(S::Atom(chars[start..*at].iter().collect()))
        }
        _ => {
            let start = *at;
            while *at < chars.len() && !chars[*at].is_whitespace() && !"()|".contains(chars[*at]) {
                *at += 1;
            }
            Some(S::Atom(chars[start..*at].iter().collect()))
        }
    }
}

pub(super) fn print(s: &S) -> String {
    match s {
        S::Atom(a) => a.clone(),
        S::List(items) => {
            let inner: Vec<String> = items.iter().map(print).collect();
            format!("({})", inner.join(" "))
        }
    }
}

/// `s` with what `by` says for each name in it.
pub(super) fn put_for(s: &S, by: &HashMap<&str, S>) -> S {
    match s {
        S::Atom(a) => by.get(a.as_str()).unwrap_or(s).clone(),
        S::List(items) => S::List(items.iter().map(|i| put_for(i, by)).collect()),
    }
}

/// How the name begins of what an item counts for, of which nothing is known: what
/// it is given need not be told apart, so it is one in a sum, whatever is in it.
pub(super) const WEIGHT: &str = "what one counts for of ";

/// The sort of the numbers summed.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Sort {
    Int,
    Real,
}

impl Sort {
    fn word(self) -> &'static str {
        match self {
            Sort::Int => "Int",
            Sort::Real => "Real",
        }
    }
}

/// What a term is: a number, or `None` for a truth value.
type Kind = Option<Sort>;

/// A rational number, kept reduced with a positive denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Rat(i128, i128);

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

impl Rat {
    fn new(n: i128, d: i128) -> Option<Rat> {
        if d == 0 {
            return None;
        }
        let g = gcd(n, d);
        let (n, d) = (n / g, d / g);
        Some(match d < 0 {
            true => Rat(n.checked_neg()?, d.checked_neg()?),
            false => Rat(n, d),
        })
    }
    fn int(n: i128) -> Rat {
        Rat(n, 1)
    }
    fn add(self, o: Rat) -> Option<Rat> {
        let n = self
            .0
            .checked_mul(o.1)?
            .checked_add(o.0.checked_mul(self.1)?)?;
        Rat::new(n, self.1.checked_mul(o.1)?)
    }
    fn mul(self, o: Rat) -> Option<Rat> {
        Rat::new(self.0.checked_mul(o.0)?, self.1.checked_mul(o.1)?)
    }
    fn is_zero(self) -> bool {
        self.0 == 0
    }
}

/// A numeral of SMT-LIB: `5`, `2.5`.
fn numeral(text: &str) -> Option<Rat> {
    if text.is_empty() || !text.chars().all(|c| c.is_ascii_digit() || c == '.') {
        return None;
    }
    match text.split_once('.') {
        None => Some(Rat::int(text.parse().ok()?)),
        Some((whole, part)) => {
            let scale = 10i128.checked_pow(u32::try_from(part.len()).ok()?)?;
            let whole: i128 = whole.parse().ok()?;
            let part: i128 = match part.is_empty() {
                true => 0,
                false => part.parse().ok()?,
            };
            Rat::new(whole.checked_mul(scale)?.checked_add(part)?, scale)
        }
    }
}

/// An atom of a polynomial: a term, or `[c]`, 1 where `c` holds and 0
/// elsewhere (written with the condition alone; its square is itself).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Term(String),
    Ind(String),
}

/// A product of atoms, sorted, an indicator at most once.
type Mono = Vec<Atom>;

/// A sum of monomials with rational coefficients.
#[derive(Debug, Clone, Default)]
struct Poly(BTreeMap<Mono, Rat>);

impl Poly {
    fn constant(r: Rat) -> Poly {
        let mut p = Poly::default();
        if !r.is_zero() {
            p.0.insert(Vec::new(), r);
        }
        p
    }
    fn atom(a: Atom) -> Poly {
        let mut p = Poly::default();
        p.0.insert(vec![a], Rat::int(1));
        p
    }
    fn add(mut self, o: &Poly) -> Option<Poly> {
        for (m, c) in &o.0 {
            let sum = match self.0.get(m) {
                Some(old) => old.add(*c)?,
                None => *c,
            };
            match sum.is_zero() {
                true => self.0.remove(m),
                false => self.0.insert(m.clone(), sum),
            };
        }
        Some(self)
    }
    fn scale(&self, r: Rat) -> Option<Poly> {
        let mut out = Poly::default();
        for (m, c) in &self.0 {
            let c = c.mul(r)?;
            if !c.is_zero() {
                out.0.insert(m.clone(), c);
            }
        }
        Some(out)
    }
    fn mul(&self, o: &Poly) -> Option<Poly> {
        // Of many `if`s it would double with each, and be given up at the end.
        if self.0.len().min(o.0.len()) > 1 && self.0.len() * o.0.len() > MAX_PRODUCT {
            return None;
        }
        let mut out = Poly::default();
        for (m1, c1) in &self.0 {
            for (m2, c2) in &o.0 {
                let mut m: Mono = m1.iter().chain(m2).cloned().collect();
                m.sort();
                // [c] * [c] = [c].
                m.dedup_by(|a, b| a == b && matches!(a, Atom::Ind(_)));
                let one = Poly(BTreeMap::from([(m, c1.mul(*c2)?)]));
                out = out.add(&one)?;
            }
        }
        Some(out)
    }
}

/// How many monomials a normal form may have before the term is summed as it
/// is (a product of many `if`s grows fast).
const MAX_TERMS: usize = 64;

/// How many monomials are multiplied out of two that each have several.
const MAX_PRODUCT: usize = 16 * MAX_TERMS;

/// How many monomials a comparison may be that reads what `if`s left: one that
/// is more is a condition as it is, so that a row of `if`s that each read what
/// those before them left is as many conditions.
const MAX_LIFTED: usize = 16;

/// How many `if`s are taken out of the comparisons and terms of one round
/// ([`lift`]): each makes two of what it is taken out of, so a value that is one of
/// many would take twice the time for each more.
const MAX_LIFTS: usize = 256;

/// `s` as a polynomial in what reads the round and what does not. A sum may
/// have as many parts as were added, each of [`MAX_TERMS`] at most.
fn norm(s: &S, round: &str, lifts: &mut usize) -> Option<Poly> {
    let p = norm_inner(s, round, lifts)?;
    let added = matches!(s, S::List(items)
        if matches!(items.first(), Some(S::Atom(h)) if h == "+" || h == "-"));
    (added || p.0.len() <= MAX_TERMS).then_some(p)
}

fn norm_inner(s: &S, round: &str, lifts: &mut usize) -> Option<Poly> {
    let items = match s {
        S::Atom(a) => {
            return Some(match numeral(a) {
                Some(r) => Poly::constant(r),
                None => Poly::atom(Atom::Term(a.clone())),
            });
        }
        S::List(items) => items,
    };
    let head = match items.first() {
        Some(S::Atom(h)) => h.as_str(),
        _ => return Some(Poly::atom(Atom::Term(print(s)))),
    };
    let args = &items[1..];
    let whole = matches!(head, "+" | "-" | "*" | "/" | "ite");
    // What an item counts for stays one, but for which list it is of by its place.
    let weight = (head.strip_prefix('|')).is_some_and(|h| h.starts_with(WEIGHT));
    if !whole
        && let Some(lifted) = lift(s, round)
        && (!weight || by_place(&lifted, round))
    {
        *lifts = lifts.checked_sub(1)?;
        return norm(&lifted, round, lifts);
    }
    match (head, args.len()) {
        ("+", _) => {
            let mut out = Poly::default();
            for a in args {
                out = out.add(&norm(a, round, lifts)?)?;
            }
            Some(out)
        }
        ("-", 1) => norm(&args[0], round, lifts)?.scale(Rat::int(-1)),
        ("-", n) if n > 1 => {
            let mut out = norm(&args[0], round, lifts)?;
            for a in &args[1..] {
                out = out.add(&norm(a, round, lifts)?.scale(Rat::int(-1))?)?;
            }
            Some(out)
        }
        ("*", _) => {
            let mut out = Poly::constant(Rat::int(1));
            for a in args {
                out = out.mul(&norm(a, round, lifts)?)?;
            }
            Some(out)
        }
        // A `Decimal` without digits after the point.
        ("to_real", 1) if matches!(&args[0], S::Atom(a) if numeral(a).is_some()) => {
            norm(&args[0], round, lifts)
        }
        // A division of reals by a number.
        ("/", 2) => match &args[1] {
            S::Atom(d) => match numeral(d) {
                Some(r) if !r.is_zero() => norm(&args[0], round, lifts)?.scale(Rat::new(r.1, r.0)?),
                _ => Some(Poly::atom(Atom::Term(print(s)))),
            },
            _ => Some(Poly::atom(Atom::Term(print(s)))),
        },
        // b + [c] * (a - b)
        ("ite", 3) => {
            let (a, b) = (norm(&args[1], round, lifts)?, norm(&args[2], round, lifts)?);
            let diff = a.add(&b.scale(Rat::int(-1))?)?;
            b.add(&indicator(&args[0], round, lifts)?.mul(&diff)?)
        }
        _ => Some(Poly::atom(Atom::Term(print(s)))),
    }
}

/// `t`, which reads the round, with its first `if` taken out of it:
/// `f(ite(c, a, b))` is `ite(c, f(a), f(b))`. `None` when there is none.
fn lift(t: &S, round: &str) -> Option<S> {
    // Not out of a binder: its condition may read what it binds.
    fn bound(items: &[S]) -> bool {
        matches!(items.first(), Some(S::Atom(h)) if binds(h))
    }
    fn find(t: &S) -> Option<S> {
        let S::List(items) = t else { return None };
        if bound(items) {
            return None;
        }
        if let [S::Atom(h), _, _, _] = items.as_slice()
            && h == "ite"
        {
            return Some(t.clone());
        }
        items.iter().find_map(find)
    }
    fn put(t: &S, at: &S, by: &S) -> S {
        if t == at {
            return by.clone();
        }
        match t {
            S::List(items) => S::List(items.iter().map(|i| put(i, at, by)).collect()),
            atom => atom.clone(),
        }
    }
    let S::List(items) = t else { return None };
    if bound(items) || !print(t).contains(round) {
        return None;
    }
    // Not the term itself: only an `if` inside it.
    let inner = items.iter().skip(1).find_map(find)?;
    let S::List(parts) = &inner else { return None };
    let (c, a, b) = (&parts[1], &parts[2], &parts[3]);
    Some(S::List(vec![
        S::Atom("ite".to_string()),
        c.clone(),
        put(t, &inner, a),
        put(t, &inner, b),
    ]))
}

/// Whether `s` is an `if` by which places the round is at: before or from another on.
fn by_place(s: &S, round: &str) -> bool {
    let S::List(items) = s else { return false };
    let Some(S::List(test)) = items.get(1) else {
        return false;
    };
    matches!(test.as_slice(), [S::Atom(op), S::Atom(place), end]
        if op == "<" && place == round && !print(end).contains(round))
}

/// `[c]` as a polynomial in the indicators of the conditions `c` is made
/// of.
fn indicator(c: &S, round: &str, lifts: &mut usize) -> Option<Poly> {
    let one = || Poly::constant(Rat::int(1));
    let not = |p: Poly| one().add(&p.scale(Rat::int(-1))?);
    if let S::Atom(a) = c {
        match a.as_str() {
            "true" => return Some(one()),
            "false" => return Some(Poly::default()),
            _ => {}
        }
    }
    let S::List(items) = c else {
        return Some(Poly::atom(Atom::Ind(print(c))));
    };
    let head = match items.first() {
        Some(S::Atom(h)) => h.as_str(),
        _ => return Some(Poly::atom(Atom::Ind(print(c)))),
    };
    let args = &items[1..];
    let logic = matches!(head, "not" | "and" | "or" | "=>" | "ite");
    if !logic && let Some(lifted) = lift(c, round) {
        let Some(left) = lifts.checked_sub(1) else {
            return Some(Poly::atom(Atom::Ind(print(c))));
        };
        *lifts = left;
        let read = indicator(&lifted, round, lifts).filter(|p| p.0.len() <= MAX_LIFTED);
        return Some(read.unwrap_or_else(|| Poly::atom(Atom::Ind(print(c)))));
    }
    let written =
        |s: &S| matches!(s, S::Atom(a) if a == "true" || a == "false" || numeral(a).is_some());
    match head {
        "=" if args.len() == 2 && args.iter().all(written) => {
            let same = match (&args[0], &args[1]) {
                // `2.5` is `2.50`.
                (S::Atom(a), S::Atom(b)) => {
                    numeral(a) == numeral(b) && (numeral(a).is_some() || a == b)
                }
                _ => false,
            };
            Some(Poly::constant(Rat::int(i128::from(same))))
        }
        // [ite(c, a, b)] = [b] + [c] * ([a] - [b])
        "ite" if args.len() == 3 => {
            let (a, b) = (
                indicator(&args[1], round, lifts)?,
                indicator(&args[2], round, lifts)?,
            );
            let diff = a.add(&b.scale(Rat::int(-1))?)?;
            b.add(&indicator(&args[0], round, lifts)?.mul(&diff)?)
        }
        "not" if args.len() == 1 => not(indicator(&args[0], round, lifts)?),
        // Two that may be `none` are equal: neither is there, or both are with what they
        // hold. Each of those says of one what it says of the other.
        "and"
            if let [S::List(same), S::List(held)] = args
                && let [S::Atom(is), a, b] = same.as_slice()
                && let [S::Atom(then), there, of] = held.as_slice()
                && is == "="
                && then == "=>"
                && a == there
                && !written(a)
                && !written(b) =>
        {
            let gone = |s: &S| Atom::Ind(print(&S::List(vec![word("="), s.clone(), sure(false)])));
            let neither = Poly::atom(gone(a)).mul(&Poly::atom(gone(b)))?;
            let both = indicator(a, round, lifts)?.mul(&indicator(b, round, lifts)?)?;
            neither.add(&both.mul(&indicator(of, round, lifts)?)?)
        }
        "and" => {
            let mut out = one();
            for a in args {
                out = out.mul(&indicator(a, round, lifts)?)?;
            }
            Some(out)
        }
        "or" => {
            let mut none = one();
            for a in args {
                none = none.mul(&not(indicator(a, round, lifts)?)?)?;
            }
            not(none)
        }
        "=>" if args.len() == 2 => {
            let (a, b) = (
                indicator(&args[0], round, lifts)?,
                indicator(&args[1], round, lifts)?,
            );
            not(a.mul(&not(b)?)?)
        }
        _ => Some(Poly::atom(Atom::Ind(print(c)))),
    }
    .filter(|p| p.0.len() <= MAX_TERMS)
}

fn rat_text(r: Rat, sort: Sort) -> Option<String> {
    let abs = Rat(r.0.abs(), r.1);
    let text = match sort {
        Sort::Int if abs.1 == 1 => abs.0.to_string(),
        Sort::Int => return None,
        Sort::Real if abs.1 == 1 => format!("{}.0", abs.0),
        Sort::Real => format!("(/ {}.0 {}.0)", abs.0, abs.1),
    };
    Some(match r.0 < 0 {
        true => format!("(- {text})"),
        false => text,
    })
}

fn atom_text(a: &Atom, sort: Sort) -> String {
    match (a, sort) {
        (Atom::Term(t), _) => t.clone(),
        (Atom::Ind(c), Sort::Int) => format!("(ite {c} 1 0)"),
        (Atom::Ind(c), Sort::Real) => format!("(ite {c} 1.0 0.0)"),
    }
}

fn product(atoms: &[Atom], sort: Sort) -> String {
    match atoms {
        [] => rat_text(Rat::int(1), sort).expect("1"),
        [a] => atom_text(a, sort),
        _ => {
            let parts: Vec<String> = atoms.iter().map(|a| atom_text(a, sort)).collect();
            format!("(* {})", parts.join(" "))
        }
    }
}

fn sum_text(parts: Vec<String>, sort: Sort) -> String {
    match parts.len() {
        0 => rat_text(Rat::int(0), sort).expect("0"),
        1 => parts.into_iter().next().expect("one"),
        _ => format!("(+ {})", parts.join(" ")),
    }
}

/// `a` with `from` replaced by `to` wherever it is a whole token.
fn replace_token(text: &str, from: &str, to: &str) -> String {
    text.replace(from, to)
}

/// What one round of an adding loop adds to a `var`: `term` is the
/// `var` after the round, with `marker` standing for it before the round.
/// `None` when the round does more than add a term to it.
pub fn delta(term: &str, marker: &str) -> Option<String> {
    fn go(s: &S, marker: &str) -> Option<S> {
        match s {
            S::Atom(a) if a == marker => Some(S::Atom("0".to_string())),
            S::List(items) => {
                let head = match items.first() {
                    Some(S::Atom(h)) => h.as_str(),
                    _ => return None,
                };
                match (head, items.len()) {
                    ("+" | "-", 3) => {
                        // What is added on either side of what holds the
                        // `var`, or taken from it, however many times.
                        let holds = |i: usize| print(&items[i]).contains(marker);
                        let (inner, other) = match (holds(1), holds(2)) {
                            (true, false) => (&items[1], &items[2]),
                            (false, true) if head == "+" => (&items[2], &items[1]),
                            _ => return None,
                        };
                        let zero = S::Atom("0".to_string());
                        let before = go(inner, marker)?;
                        Some(match (before == zero, head) {
                            (true, "+") => other.clone(),
                            (true, _) => S::List(vec![items[0].clone(), other.clone()]),
                            _ => S::List(vec![items[0].clone(), before, other.clone()]),
                        })
                    }
                    ("ite", 4) => {
                        let cond = print(&items[1]);
                        if cond.contains(marker) {
                            return None;
                        }
                        Some(S::List(vec![
                            S::Atom("ite".to_string()),
                            items[1].clone(),
                            go(&items[2], marker)?,
                            go(&items[3], marker)?,
                        ]))
                    }
                    _ => None,
                }
            }
            S::Atom(_) => None,
        }
    }
    let delta = print(&go(&parse(term)?, marker)?);
    (!delta.contains(marker)).then_some(delta)
}

/// A function `P` declared for a monomial: `P(t) - P(t - 1)` is the
/// monomial at `t`.
#[derive(Debug, Clone)]
pub struct Prefix {
    /// The function's name, quoted.
    pub name: String,
    pub sort: Sort,
    /// The monomial with `PLACE` where the position goes, and `|sum arg
    /// i|` where the `i`th position of an outer reading "for every
    /// position" goes (SPEC.md §7.46.6).
    template: String,
    /// What it is told of those, each a number: `P` takes them first.
    args: Vec<Sort>,
}

impl Prefix {
    /// The monomial at `t`, told `args`.
    fn of(&self, t: &str, args: &[String]) -> String {
        let mut term = self.template.replace(PLACE, t);
        for (i, a) in args.iter().enumerate() {
            let arg = arg(i + 1);
            // A truth value, that is told as a number.
            if let Some(is) = a
                .strip_prefix("(ite ")
                .and_then(|a| a.strip_suffix(" 1 0)"))
            {
                term = term.replace(&format!("(= {arg} 1)"), is);
            }
            term = term.replace(&arg, a);
        }
        term
    }

    /// The sorts of what it takes, as they are declared.
    fn takes(&self) -> String {
        let args: Vec<&str> = (self.args.iter())
            .map(|a| a.word())
            .chain(["Int"])
            .collect();
        args.join(" ")
    }
}

pub(super) const PLACE: &str = "|sum position|";

/// The names the prover gives positions that a formula binds (`each_name`
/// in `lib.rs`): one that is free in a term is the position of an outer
/// reading "for every position".
const EACH: &str = "|each ";

/// Whether what `text` says is of several ways through a body, each under a test:
/// one that reads no position tells no item from another.
pub(super) fn tells_ways_apart(text: &str) -> bool {
    fn any(s: &S) -> bool {
        let S::List(items) = s else { return false };
        matches!(items.as_slice(), [S::Atom(ite), test, ..]
            if ite == "ite" && outer(&print(test)).is_empty())
            || items.iter().any(any)
    }
    text.contains("(ite ") && parse(text).is_some_and(|s| any(&s))
}

/// The positions bound outside `text` that it reads, in the order they
/// first come: every `|each k|` in it that no quantifier in it binds.
pub(super) fn outer(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find(EACH) {
        let tail = &rest[i..];
        let end = tail[1..].find('|').map(|j| j + 2).unwrap_or(tail.len());
        let name = &tail[..end];
        if !out.iter().any(|o| o == name) && !text.contains(&format!("({name} Int)")) {
            out.push(name.to_string());
        }
        rest = &tail[end..];
    }
    out
}

/// The condition `text` with the positions its quantifiers bind named by the order
/// they come in, and without the forms that say no more than what is in them: two
/// that ask the same are then written the same.
pub(super) fn bound_alike(text: &str) -> Option<String> {
    fn inner(s: &S) -> &S {
        let S::List(items) = s else { return s };
        match items.as_slice() {
            [S::Atom(ite), test, S::Atom(yes), S::Atom(no)]
                if ite == "ite" && yes == "true" && no == "false" =>
            {
                inner(test)
            }
            [S::Atom(or), S::Atom(no), one] if or == "or" && no == "false" => inner(one),
            _ => s,
        }
    }
    let asked = parse(text)?;
    let text = print(inner(&asked));
    let free = outer(&text);
    let mut names: Vec<&str> = Vec::new();
    for name in crate::names_in(&text) {
        if name.starts_with(EACH) && !names.contains(&name) && !free.iter().any(|f| f == name) {
            names.push(name);
        }
    }
    let mut out = text.clone();
    for (i, name) in names.iter().enumerate() {
        out = out.replace(name, &format!("|bound {i}|"));
    }
    Some(out)
}

/// `fact` for every value of the outer positions it reads (it holds for
/// each, as it holds by how the functions `P` are chosen).
pub(super) fn for_every(mut fact: String) -> String {
    let free = outer(&fact);
    if free.is_empty() {
        return fact;
    }
    // Named the same way wherever it is stated, so that it is stated once.
    let mut binders = Vec::new();
    for (i, v) in free.iter().enumerate() {
        let name = format!("|sum all {}|", i + 1);
        fact = fact.replace(v.as_str(), &name);
        binders.push(format!("({name} Int)"));
    }
    format!("(forall ({}) {fact})", binders.join(" "))
}

/// `body` for every value of the outer positions it reads and of `w`,
/// instantiated where every term of `pattern` is (each read with the same
/// names). `None` when the pattern does not read them all.
fn for_every_with(mut body: String, w: &str, pattern: &[String]) -> Option<String> {
    let mut pattern: Vec<String> = pattern.to_vec();
    let mut binders = Vec::new();
    for (i, v) in outer(&body).iter().enumerate() {
        let name = format!("|sum all {}|", i + 1);
        body = body.replace(v.as_str(), &name);
        for p in &mut pattern {
            *p = p.replace(v.as_str(), &name);
        }
        binders.push(format!("({name} Int)"));
    }
    binders.push(format!("({w} Int)"));
    let names = pattern.join(" ");
    // A pattern binds every name of the fact, or it is not one.
    let all = (0..binders.len() - 1).all(|i| names.contains(&format!("|sum all {}|", i + 1)));
    // A solver matches on applications, not on `if`s.
    (all && names.contains(w) && !names.contains("(ite ")).then(|| {
        format!(
            "(forall ({}) (! {body} :pattern ({names})))",
            binders.join(" ")
        )
    })
}

/// A term of `cond` that applies a function to `w` itself (`(|item| w)`),
/// to instantiate a fact about the round `w` with: arithmetic and logic
/// are not terms a solver matches on, nor is one that reads a position that
/// `cond` itself goes over, nor a name that is written out where it is read, which
/// may stand for logic.
pub(super) fn handle(cond: &str, w: &str) -> Option<String> {
    handles(cond, w)?.into_iter().next()
}

/// Every term that [`handle`] could give, in the order they come.
fn handles(cond: &str, w: &str) -> Option<Vec<String>> {
    fn reads(s: &S, one: &dyn Fn(&str) -> bool) -> bool {
        match s {
            S::Atom(atom) => one(atom),
            S::List(items) => items.iter().any(|item| reads(item, one)),
        }
    }
    fn find(s: &S, w: &str, bound: &mut Vec<String>, out: &mut Vec<String>) {
        let S::List(items) = s else { return };
        let Some(S::Atom(head)) = items.first() else {
            return;
        };
        let builtin = matches!(
            head.as_str(),
            "=" | "<"
                | "<="
                | ">"
                | ">="
                | "and"
                | "or"
                | "not"
                | "=>"
                | "ite"
                | "+"
                | "-"
                | "*"
                | "/"
                | "div"
                | "mod"
                | "distinct"
                | "forall"
                | "exists"
                | "let"
                | "!"
        );
        if !builtin
            && items[1..].iter().any(|a| *a == S::Atom(w.to_string()))
            && !reads(s, &|name| {
                let written_out = ["|term ", "|list "].iter().any(|n| name.starts_with(n));
                written_out || bound.iter().any(|b| b == name)
            })
        {
            let found = print(s);
            if !out.contains(&found) {
                out.push(found);
            }
            return;
        }
        let around = bound.len();
        if let ("forall" | "exists" | "let", Some(S::List(binders))) = (head.as_str(), items.get(1))
        {
            bound.extend(binders.iter().filter_map(|binder| match binder {
                S::List(parts) => match parts.first() {
                    Some(S::Atom(name)) => Some(name.clone()),
                    _ => None,
                },
                S::Atom(_) => None,
            }));
        }
        items[1..].iter().for_each(|i| find(i, w, bound, out));
        bound.truncate(around);
    }
    let mut out = Vec::new();
    find(&parse(cond)?, w, &mut Vec::new(), &mut out);
    Some(out)
}

/// `t - 1`, written as simply as `t` allows (`n` for `n + 1`, a number
/// for a number), so that the same position is the same term.
fn before(t: &str) -> String {
    match parse(t).as_ref().and_then(linear) {
        Some((x, k)) => rendered(&x, k - 1),
        None => format!("(- {t} 1)"),
    }
}

/// `x + k` as [`linear`] reads it back: `x`, `(+ x 2)`, `(- x 1)`, a number.
fn rendered(x: &str, k: i128) -> String {
    match (x.is_empty(), k) {
        (true, k) if k < 0 => format!("(- {})", k.unsigned_abs()),
        (true, k) => k.to_string(),
        (false, 0) => x.to_string(),
        (false, k) if k > 0 => format!("(+ {x} {k})"),
        (false, k) => format!("(- {x} {})", k.unsigned_abs()),
    }
}

/// The end of a range written as simply as it allows: a number added to
/// an `ite` goes into each side (`count - 1` of a list an `if` may have
/// appended to is `(ite c count count-1)`, so each side is a range of its
/// own), and numbers added to a name are one number (`(+ (- x 1) 1)` is
/// `x`). So the last position of a list is the same term however it was
/// written (positions start at 0, SPEC.md §7.40.2).
fn shifted(t: &str) -> String {
    let Some(S::List(items)) = parse(t) else {
        return t.to_string();
    };
    if let [S::Atom(op), x, S::Atom(c)] = items.as_slice()
        && (op == "+" || op == "-")
        && numeral(c).is_some()
        && let S::List(inner) = x
        && let [S::Atom(ite), cond, a, b] = inner.as_slice()
        && ite == "ite"
    {
        let side = |e: &S| shifted(&format!("({op} {} {c})", print(e)));
        return format!("(ite {} {} {})", print(cond), side(a), side(b));
    }
    match linear(&S::List(items)) {
        Some((x, k)) => rendered(&x, k),
        None => t.to_string(),
    }
}

/// [`shifted`], as often as it changes something: a number added twice to an
/// `ite` is first one number.
pub(super) fn simplest(t: &str) -> String {
    let next = shifted(t);
    match next == t {
        true => next,
        false => simplest(&next),
    }
}

/// The place `n` after `t`, its conditions decided as far as they can be and
/// the number added to each of its ends: the same text for the same place of
/// a list that was changed several times, each under conditions of its own.
fn moved(t: &S, n: i128) -> String {
    fn put(t: &S, n: i128) -> S {
        if let S::List(items) = t {
            match items.as_slice() {
                [S::Atom(op), c, a, b] if op == "ite" => {
                    return S::List(vec![items[0].clone(), c.clone(), put(a, n), put(b, n)]);
                }
                [S::Atom(op), x, S::Atom(c)] if op == "+" || op == "-" => {
                    let by = numeral(c).filter(|c| c.1 == 1).map(|c| c.0);
                    if let Some(by) = by {
                        return put(x, if op == "+" { n + by } else { n - by });
                    }
                }
                _ => {}
            }
        }
        let (x, k) = linear(t).unwrap_or_else(|| (print(t), 0));
        let text = rendered(&x, k + n);
        parse(&text).unwrap_or(S::Atom(text))
    }
    print(&folded(&put(&folded(t), n)))
}

/// `term` with every place that `round` is compared with written as simply as
/// it allows, as the ends of a range are ([`shifted`]): the place of the
/// second item of two that were appended is `count + 1`, however it was
/// counted.
fn simple_places(term: &str, round: &str) -> String {
    fn simple(s: &S, round: &str) -> S {
        let S::List(items) = s else { return s.clone() };
        if let [S::Atom(eq), x, t @ S::List(_)] = items.as_slice()
            && eq == "="
            && print(x).contains(round)
            && !print(t).contains(round)
            && let Some(t) = parse(&shifted(&print(t)))
        {
            return S::List(vec![items[0].clone(), x.clone(), t]);
        }
        S::List(items.iter().map(|i| simple(i, round)).collect())
    }
    // Most terms compare with a name.
    let compared = [format!("(= {round} ("), format!("{round} 1) (")];
    match compared.iter().any(|c| term.contains(c)) {
        true => parse(term).map_or(term.to_string(), |s| print(&simple(&s, round))),
        false => term.to_string(),
    }
}

/// `s` with each largest part that does not read `round` (and is not a
/// number or a truth value, and reads no name a quantifier inside `s`
/// binds) put as an argument: `|sum arg i|` for the `i`th of `args`. So
/// a monomial is the same `P` whatever it is read for: `[f(t) = x]` and
/// `[f(t) = f(p)]` are `P(x, t)` and `P(f(p), t)`, equal where `x =
/// f(p)` (SPEC.md §7.46.6). A truth value, by the `kind` of the term, is put as 1 or
/// 0, as the arguments are numbers.
fn abstracted(
    s: &S,
    round: &str,
    kind: &dyn Fn(&S) -> Kind,
    bound: &mut Vec<String>,
    args: &mut Vec<(String, Sort)>,
) -> S {
    let text = print(s);
    let reads_bound = |t: &str| bound.iter().any(|b| t.contains(b.as_str()));
    let fixed = match s {
        S::Atom(a) => numeral(a).is_some() || a == "true" || a == "false" || a == PLACE,
        S::List(_) => false,
    };
    if !text.contains(round) && !fixed && !reads_bound(&text) {
        let (text, sort) = match kind(s) {
            None => (format!("(ite {text} 1 0)"), None),
            sort => (text, sort),
        };
        let i = match args.iter().position(|(a, _)| *a == text) {
            Some(i) => i,
            None => {
                args.push((text, sort.unwrap_or(Sort::Int)));
                args.len() - 1
            }
        };
        let arg = S::Atom(arg(i + 1));
        let one = S::Atom("1".to_string());
        return match sort {
            None => S::List(vec![S::Atom("=".to_string()), arg, one]),
            Some(_) => arg,
        };
    }
    let S::List(items) = s else {
        return s.clone();
    };
    // The head of an application is a name, not a part.
    let head = match items.first() {
        Some(S::Atom(h)) => h.clone(),
        _ => return s.clone(),
    };
    if matches!(head.as_str(), "forall" | "exists" | "let") {
        let [_, S::List(vars), body] = items.as_slice() else {
            return s.clone();
        };
        let names: Vec<String> = vars
            .iter()
            .filter_map(|v| match v {
                S::List(pair) => match pair.first() {
                    Some(S::Atom(n)) => Some(n.clone()),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let depth = bound.len();
        bound.extend(names);
        // A `let` binds its values outside it: they are read as they are.
        let body = abstracted(body, round, kind, bound, args);
        bound.truncate(depth);
        return S::List(vec![items[0].clone(), S::List(vars.clone()), body]);
    }
    let mut out = vec![items[0].clone()];
    for part in &items[1..] {
        out.push(abstracted(part, round, kind, bound, args));
    }
    S::List(out)
}

/// The name standing for the `i`th argument of a template.
fn arg(i: usize) -> String {
    format!("|sum arg {i}|")
}

/// What is left of a sum with an item removed: `f`, the end of its range and
/// what goes ([`without_one`]).
type Removed = (S, String, String);

/// A term that is `f(round)` before a place `k` and `f(round + 1)` from it
/// on, as an item removed from a list leaves its terms: the sum of it up to
/// `hi` is the sum of `f` over one round more, less `f(k)`
/// (`sumRange_remove`). Where the item is removed only under a condition, the
/// range has one round more only then, and nothing goes otherwise. So each
/// removal takes one term away, however many there are. Gives `f`, the end of
/// its range and what goes; `None` where the last change is no removal.
fn without_one(s: &S, lo: &str, hi: &str, round: &str, sort: Sort) -> Option<Removed> {
    let mut tests = Vec::new();
    splits(s, round, &mut tests);
    let (test, k) = tests
        .into_iter()
        .next()
        .filter(|(t, _)| test_op(t) == "<")?;
    let zero = rat_text(Rat::int(0), sort)?;
    let next = format!("(+ {round} 1)");
    let removed = |s: &S, hi: &S| {
        let (of, after) = (given(s, &test, true), given(s, &test, false));
        if print(&of).replace(round, &next) != print(&after) {
            return None;
        }
        let more = moved(hi, 1);
        let of_text = print(&of);
        let at = |place: &str| of_text.replace(round, place);
        // Outside the range the first or the last one goes.
        let gone = format!(
            "(ite (<= {lo} {more}) (ite (< {k} {lo}) {} (ite (> {k} {more}) {} {})) {zero})",
            at(lo),
            at(&more),
            at(&k)
        );
        Some((of, more, gone))
    };
    // `depth` conditions at most are around a removal: whether there is such
    // an item, and those of an `if` with it in it.
    fn under(
        s: &S,
        hi: &S,
        (lo, round, test, zero): (&str, &str, &S, &str),
        depth: usize,
        removed: &dyn Fn(&S, &S) -> Option<Removed>,
    ) -> Option<Removed> {
        if !print(s).contains(&print(test)) {
            return Some((s.clone(), moved(hi, 0), zero.to_string()));
        }
        if let Some(left) = removed(s, hi) {
            return Some(left);
        }
        let mut asked = Vec::new();
        fixed_tests(s, round, &mut asked);
        asked.truncate(depth);
        asked.iter().find_map(|c| {
            let side = |value: bool| {
                let (s, hi) = (given(s, c, value), given(hi, c, value));
                under(&s, &hi, (lo, round, test, zero), depth - 1, removed)
            };
            let ((of, mut more, mut yes), (other, end, no)) = (side(true)?, side(false)?);
            if of != other {
                return None;
            }
            // The end does not say that the item is gone: the round it has
            // more is taken away on its own.
            if more == moved(&parse(&end)?, 1) {
                let last = print(&of).replace(round, &more);
                yes = format!("(- {yes} (ite (<= {lo} {more}) {last} {zero}))");
                more.clone_from(&end);
            }
            let gone = match yes == no {
                true => yes,
                false => format!("(ite {} {yes} {no})", print(c)),
            };
            if more != end {
                more = format!("(ite {} {more} {end})", print(c));
            }
            Some((of, more, gone))
        })
    }
    under(s, &parse(hi)?, (lo, round, &test, &zero), AROUND, &removed)
}

/// A round of [`Made`], for the item it gave.
struct Given {
    from: String,
    to: String,
    /// Whether it appended one.
    cond: String,
    round: String,
    /// What was read of the place, for this round.
    text: String,
    /// The last place of the list.
    last: String,
}

/// How much is said of the sums and the lists of a proof beyond what each
/// proof reads ([`Sums::with_more`]).
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum More {
    /// How many items rounds appended (SPEC.md §7.46.12), each two sums over
    /// the same rounds against each other, and what the goal adds up of them
    /// against 0 (§7.46.2).
    Compared,
    /// And each sum against 0.
    All,
    /// All, with each sum a number about which only that is known: what is
    /// proved of any such number holds of the sum, and a sum that multiplies
    /// names (`count * count`) is not in the way.
    Opaque,
}

/// How many pairs of sums a proof is told to compare at most.
const MOST_COMPARED: usize = 12;

/// A sum over less than so many numbers that are known is written out.
const MOST_WRITTEN: i64 = 16;

/// And only of a term that is not longer.
const LONGEST_WRITTEN: usize = 1_000;

/// How many conditions that do not read the round a sum is split by at
/// most: each may double it.
const MOST_ASKED: usize = 8;

/// How long a term may be to be summed ([`Sums::sum`]).
const LONGEST_SUMMED: usize = 10_000;

/// The same where only what is quick is wanted (`Sums::quick`).
const LONGEST_QUICK: usize = 2_000;

/// How many conditions around a removal are looked through ([`without_one`]).
const AROUND: usize = 4;

/// `said`, where all of `given` hold.
fn where_all(given: &[String], said: String) -> String {
    match given.is_empty() {
        true => said,
        false => format!("(=> (and {}) {said})", given.join(" ")),
    }
}

/// The name at the start of `head`, a function with the rounds around it.
pub(super) fn outer_name(head: &str) -> &str {
    let end = (head.char_indices().filter(|(_, c)| *c == '|')).nth(1);
    end.map_or(head, |(at, _)| &head[..=at])
}

/// `text` with `around` for the rounds `outer`, all at once.
pub(super) fn in_rounds(text: &str, outer: &[String], around: &[String]) -> String {
    let held = |i: usize| format!("|outer round {i}|");
    let apart =
        (outer.iter().enumerate()).fold(text.to_string(), |t, (i, o)| t.replace(o, &held(i)));
    (around.iter().enumerate()).fold(apart, |t, (i, is)| t.replace(&held(i), is))
}

/// Whether `head` binds names in what follows it.
fn binds(head: &str) -> bool {
    matches!(head, "forall" | "exists" | "let" | "lambda")
}

/// The tests `[round < k]` and `[round = k]` in `s`, with `k` not reading the
/// round, the outermost first, each with its `k`.
fn splits(s: &S, round: &str, out: &mut Vec<(S, String)>) {
    let S::List(items) = s else { return };
    if let [S::Atom(op), S::Atom(x), k] = items.as_slice()
        && (op == "<" || op == "=")
        && x == round
    {
        let k = print(k);
        if !k.contains(round) && !out.iter().any(|(test, _)| test == s) {
            out.push((s.clone(), k));
        }
        return;
    }
    // What a quantifier binds is no place outside it.
    if !matches!(items.first(), Some(S::Atom(h)) if binds(h)) {
        items.iter().for_each(|i| splits(i, round, out));
    }
}

/// `s` with each comparison of the round with a place that does not read it (`(=
/// round place)`, `(< round place)`) put as `is` says of it, where it does.
fn places(s: &S, round: &str, is: &dyn Fn(&str, String) -> Option<String>) -> S {
    let S::List(items) = s else { return s.clone() };
    if let [S::Atom(op), S::Atom(at), place] = items.as_slice()
        && (op == "=" || op == "<")
        && at == round
        && let place = print(place)
        && !place.contains(round)
        && let Some(said) = is(op, place).and_then(|said| parse(&said))
    {
        return said;
    }
    S::List(items.iter().map(|i| places(i, round, is)).collect())
}

/// [`less`], of terms: what `count` is more than `k`, 0 where it is `k`.
pub(super) fn more_than(count: &str, k: &str) -> Option<String> {
    match k {
        _ if count == k => Some("0".to_string()),
        "0" => Some(count.to_string()),
        _ => {
            let (count, k) = (parse(count)?, parse(k)?);
            match (linear(&count), linear(&k)) {
                (Some((x, i)), Some((y, j))) if x == y && i >= j => Some((i - j).to_string()),
                _ => less(&count, &k),
            }
        }
    }
}

/// What `count` adds to `k`; `None` where `k` is no part of it.
fn less(count: &S, k: &S) -> Option<String> {
    fn added<'a>(s: &'a S, out: &mut Vec<&'a S>) {
        match s {
            S::List(items) if matches!(&items[..], [S::Atom(op), _, ..] if op == "+") => {
                items[1..].iter().for_each(|i| added(i, out));
            }
            _ => out.push(s),
        }
    }
    let (mut all, mut of) = (Vec::new(), Vec::new());
    added(count, &mut all);
    added(k, &mut of);
    for part in of {
        let at = all.iter().position(|one| *one == part)?;
        all.remove(at);
    }
    Some(match all.is_empty() {
        true => "0".to_string(),
        false => sum_text(all.into_iter().map(print).collect(), Sort::Int),
    })
}

/// The conditions in `s` that do not read the round, the outermost first.
fn fixed_tests(s: &S, round: &str, out: &mut Vec<S>) {
    let S::List(items) = s else { return };
    let Some(S::Atom(head)) = items.first() else {
        return;
    };
    let tests = match head.as_str() {
        "ite" => &items[1..2],
        "and" | "or" | "not" => &items[1..],
        "forall" | "exists" | "let" | "lambda" => return,
        _ => &[],
    };
    for mut test in tests {
        if print(test).contains(round) {
            continue;
        }
        // One condition, asked as it is or turned around.
        while let S::List(not) = test
            && let [S::Atom(op), inner] = not.as_slice()
            && op == "not"
        {
            test = inner;
        }
        if !out.contains(test) {
            out.push(test.clone());
        }
    }
    for item in items
        .iter()
        .filter(|i| !tests.contains(i) || print(i).contains(round))
    {
        fixed_tests(item, round, out);
    }
}

/// The operator of a test of [`splits`].
fn test_op(test: &S) -> &str {
    match test {
        S::List(items) => match items.first() {
            Some(S::Atom(op)) => op,
            _ => "",
        },
        S::Atom(_) => "",
    }
}

/// `s` where `test` is known to be `value`.
fn given(s: &S, test: &S, value: bool) -> S {
    fn put(s: &S, test: &S, value: bool) -> S {
        match s {
            _ if s == test => S::Atom(value.to_string()),
            S::List(items) => S::List(items.iter().map(|i| put(i, test, value)).collect()),
            S::Atom(_) => s.clone(),
        }
    }
    folded(&put(s, test, value))
}

/// `s` with what `true` and `false` in it decide decided.
fn folded(s: &S) -> S {
    let S::List(items) = s else { return s.clone() };
    // What a quantifier says is left as it is written, the same everywhere.
    if matches!(items.first(), Some(S::Atom(h)) if h == "forall" || h == "exists") {
        return s.clone();
    }
    let items: Vec<S> = items.iter().map(folded).collect();
    let Some(S::Atom(head)) = items.first() else {
        return S::List(items);
    };
    let truth = |s: &S| match s {
        S::Atom(a) if a == "true" => Some(true),
        S::Atom(a) if a == "false" => Some(false),
        _ => None,
    };
    let bool = |b: bool| S::Atom(b.to_string());
    match (head.as_str(), &items[1..]) {
        ("not", [a]) => match truth(a) {
            Some(b) => bool(!b),
            None => S::List(items),
        },
        ("ite", [c, a, b]) => match truth(c) {
            Some(true) => a.clone(),
            Some(false) => b.clone(),
            None if a == b => a.clone(),
            None if truth(a) == Some(true) && truth(b) == Some(false) => c.clone(),
            None => S::List(items),
        },
        ("and" | "or", args) => {
            let neutral = head == "and";
            if args.iter().any(|a| truth(a) == Some(!neutral)) {
                return bool(!neutral);
            }
            let open: Vec<S> = (args.iter())
                .filter(|a| truth(a).is_none())
                .cloned()
                .collect();
            match open.as_slice() {
                [] => bool(neutral),
                [one] => one.clone(),
                _ => S::List([&items[..1], &open[..]].concat()),
            }
        }
        _ => S::List(items),
    }
}

/// How far from 0 the numbers of a model are kept when its sums are to be
/// written out (`Sums::small`): first a few, which is quick and gives
/// short lists, then more.
pub const SMALL: [i128; 2] = [4, 16];

/// The sums of a unit: the functions declared and the facts about them.
#[derive(Debug, Default, Clone)]
pub struct Sums {
    /// What the names are that are declared and are no `Int`.
    kinds: Arc<HashMap<String, Kind>>,
    /// Whether only what is worked out in a moment is wanted
    /// ([`LONGEST_QUICK`]).
    pub quick: bool,
    /// Whether it was not proved before, with fewer facts (`Proving::again`).
    pub again: bool,
    pub lemmas: guess::Lemmas,
    pub prefixes: Vec<Prefix>,
    /// Facts that hold of the functions `P` by how they are chosen (they
    /// assume nothing about the program).
    pub facts: Vec<String>,
    /// Every number a function `P` is applied to: the function and the
    /// term. A constant `|sum at k|` is that term (`Sums::small`); a term
    /// that reads outer positions is kept small for all of them.
    pub points: Vec<(usize, String)>,
    /// What holds where the sum is read (the guards of the rounds around
    /// it): a round of a point outside its range is left out.
    pub known: Vec<String>,
    /// Whether a sum was worked out by what is `known`: it is that sum only
    /// where those hold.
    pub leaned: bool,
    /// The names that stand for how many of something there are.
    pub counts: HashSet<String>,
    /// Whether a sum is worked out in the other order now ([`Sums::exchange`]).
    exchanging: bool,
    /// Whether a list that rounds appended to is read as one, not as the
    /// items it had and theirs ([`Sums::joined`]).
    as_one: bool,
    /// Whether a sum over the places of such a list is left as that
    /// ([`Sums::over_rounds`]).
    by_place: bool,
    /// Whether what is worked out is only for a sum to be compared with.
    of_all: bool,
    /// For a sum of 0s and 1s that reads one outer position: its first
    /// round that is 1 (`|first N|` of that position) and what holds of
    /// it, with `|sum all 1|` where the position goes (`Sums::firsts`).
    pub firsts: Vec<First>,
    /// What sums of 0s and 1s say of their rounds that are 1.
    twos: Vec<TwoRounds>,
    /// The facts of a last step of a range that ends at an outer position: the step names
    /// the position before, which then is one whose range ends before it, and so on
    /// without end ([`Sums::with_two`] leaves them out).
    downwards: Vec<String>,
    /// The sums read, each with its terms: what a proof compares
    /// (`Sums::with_more`).
    wholes: Vec<Whole>,
    /// The lists that rounds appended to: a sum over the items of one is a
    /// sum over the rounds that gave them (SPEC.md §7.46.12).
    pub made: Vec<Made>,
    /// What a proof is told of such lists where it reads a name: that the
    /// number of its items is how many rounds appended one, and that a sum over
    /// its places is one over the rounds (`Sums::with_more`).
    counted: Vec<(String, String)>,
    /// The sums over every place of such lists, each with what it is over the
    /// rounds (`Sums::over_rounds`).
    over: Vec<Over>,
    /// How many names were given to the rounds of `made`.
    renamed: usize,
    /// The goals for which Z3 ran out of time looking for a model
    /// (`solve_script`), and whether it did so too where it looked for none.
    pub endless: std::sync::Arc<std::sync::Mutex<HashMap<String, bool>>>,
    /// The scripts of which no proof was found, and with how many steps at most:
    /// another try with no more of them finds none.
    pub unproved: std::sync::Arc<std::sync::Mutex<HashMap<String, u32>>>,
}

/// A sum of `text`, for `round` over every place up to `last` of a list that
/// rounds appended to: `sum` over those rounds, where `leans` hold.
#[derive(Debug, Clone, PartialEq)]
struct Over {
    last: String,
    round: String,
    text: String,
    sort: Sort,
    sum: String,
    leans: Vec<String>,
}

/// The items that the rounds of a loop appended to a list (SPEC.md
/// §7.46.7): which rounds did, and the round that gave each.
#[derive(Debug, Clone)]
pub struct Made {
    /// The function that gives the round of a place, quoted; none where
    /// every round appends, as the rounds are then in the order of the places.
    pub rank: Option<String>,
    /// The rounds the loop is in, which `rank` takes first.
    pub outer: Vec<String>,
    pub from: String,
    pub to: String,
    pub round: String,
    /// The function that gives the spot of a place among the items of its
    /// round, quoted, where a round may append several (SPEC.md §7.46.13).
    pub spot: Option<String>,
    /// How many items `round` appends.
    pub size: String,
    /// Whether it appends one, where that is at most one.
    pub cond: Option<String>,
    /// How many did, as it is written and by the name in it.
    pub added: String,
    pub name: String,
    /// Whether nothing is known of the order: `rank` gives each round once.
    pub any_order: bool,
}

/// A sum and what it is of: it is at most another over the same rounds where
/// each of its terms is (SPEC.md §7.46.2), as is one of 0s or of 1s.
/// [Lean: `Entia.Sums.sumRange_le`, `Entia.Sums.sumRange_le_by`.]
#[derive(Debug, Clone, PartialEq)]
struct Whole {
    lo: String,
    hi: String,
    /// What a round adds, with [`ROUND`] for the round.
    term: String,
    sort: Sort,
    /// The sum as it is written.
    sum: String,
    /// What must hold for it to be that sum ([`Sums::leaned`]).
    given: Vec<String>,
}

/// How much was known of the sums at some place ([`Sums::stated`]).
#[derive(Debug, Clone)]
pub struct Stated {
    pub facts: usize,
    pub points: usize,
    counted: usize,
    over: usize,
    wholes: usize,
}

/// Whether `s` is `of` with a term for each of its names `holes`, the ones `is`
/// says where it says one already.
pub(super) fn matched(of: &S, s: &S, holes: &[String], is: &mut Vec<Option<S>>) -> bool {
    if let S::Atom(a) = of
        && let Some(i) = holes.iter().position(|h| h == a)
    {
        return match &is[i] {
            Some(there) => there == s,
            None => {
                is[i] = Some(s.clone());
                true
            }
        };
    }
    match (of, s) {
        (S::Atom(a), S::Atom(b)) => a == b,
        (S::List(a), S::List(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| matched(a, b, holes, is))
        }
        _ => false,
    }
}

/// The names in the list `binders` of a quantifier.
fn bound_by(binders: &S) -> Vec<String> {
    let S::List(all) = binders else {
        return Vec::new();
    };
    let name = |binder: &S| match binder {
        S::List(parts) => parts.first().map(print),
        S::Atom(_) => None,
    };
    all.iter().filter_map(name).collect()
}

/// The names that the quantifiers in `s` bind.
fn bound_in(s: &S) -> Vec<String> {
    let S::List(items) = s else { return Vec::new() };
    let mut out: Vec<String> = items.iter().flat_map(bound_in).collect();
    if let [S::Atom(head), binders, ..] = items.as_slice()
        && binds(head)
    {
        out.extend(bound_by(binders));
    }
    out
}

/// Whether `s` reads `of`, for any outer positions.
fn is_in(of: &S, s: &S, holes: &[String]) -> bool {
    matched(of, s, holes, &mut vec![None; holes.len()])
        || matches!(s, S::List(items) if items.iter().any(|i| is_in(of, i, holes)))
}

/// `script` with a name for each of `sums`, a function of the outer positions
/// it reads: nothing is left of how they are written, so what is said of them
/// is compared at any depth. `None` when it reads none of them.
fn named_apart(sums: &[&Whole], script: &str) -> Option<String> {
    struct Named {
        sum: S,
        holes: Vec<String>,
        name: String,
        read: bool,
    }
    fn put(s: &S, all: &mut [Named]) -> S {
        let S::List(items) = s else { return s.clone() };
        for i in 0..all.len() {
            let mut is = vec![None; all[i].holes.len()];
            if !matched(&all[i].sum, s, &all[i].holes, &mut is) {
                continue;
            }
            all[i].read = true;
            let name = S::Atom(all[i].name.clone());
            let args: Vec<S> = is.into_iter().flatten().map(|a| put(&a, all)).collect();
            return match args.is_empty() {
                true => name,
                false => S::List([vec![name], args].concat()),
            };
        }
        S::List(items.iter().map(|i| put(i, all)).collect())
    }
    // One that is a part of another after it.
    let mut sums = sums.to_vec();
    sums.sort_by_key(|whole| std::cmp::Reverse(whole.sum.len()));
    let mut all = Vec::new();
    for (i, whole) in sums.iter().enumerate() {
        all.push(Named {
            sum: parse(&whole.sum)?,
            holes: outer(&whole.sum),
            name: format!("|the sum {i}|"),
            read: false,
        });
    }
    let mut out = String::new();
    for line in script.lines() {
        match line.starts_with("(assert ") {
            true => out.push_str(&print(&put(&parse(line)?, &mut all))),
            false => out.push_str(line),
        }
        out.push('\n');
    }
    let mut declared = String::new();
    for (named, whole) in all.iter().zip(&sums).filter(|(named, _)| named.read) {
        let sort = whole.sort.word();
        let args = vec!["Int"; named.holes.len()].join(" ");
        declared.push_str(&format!("(declare-fun {} ({args}) {sort})\n", named.name));
    }
    (!declared.is_empty()).then(|| declared + &out)
}

/// Rounds from 0 in two parts, each read from 0.
pub(super) struct Parted {
    /// How many there are in the first part, and in the second.
    pub(super) k: String,
    pub(super) added: String,
    /// What was read of a round, in each.
    pub(super) had: String,
    pub(super) theirs: String,
}

/// The name of a round that a fact about a sum binds.
const ROUND: &str = "|sum round|";

/// `a` less `b`.
fn simplest_less(a: &str, b: &str) -> String {
    match b {
        "0" | "0.0" => a.to_string(),
        _ => format!("(- {a} {b})"),
    }
}

impl Whole {
    /// That it is at least, or at most, the sum `sum` over the same rounds of
    /// `term` where each of its terms is, and then by no less than any one of them
    /// is: so where the two sums are the same, each of their terms is
    /// (`sumRange_le_by`).
    /// Each only where it is that sum (`given`, and `also` of the other).
    fn against(&self, term: &str, sum: &str, also: &[String]) -> String {
        let (lo, hi) = (&self.lo, &self.hi);
        let within = format!("(and (<= {lo} {ROUND}) (<= {ROUND} {hi}))");
        // Of a round whose term the proof names.
        let read = handles(&format!("(+ {} {term})", self.term), ROUND).unwrap_or_default();
        let read: Vec<String> = (read.iter().filter(|h| !h.contains("(ite ")))
            .map(|h| format!(":pattern ({h})"))
            .collect();
        let when = |op: &str| {
            let (one, all) = (&self.term, &self.sum);
            let (term, sum) = (simplest_less(one, term), simplest_less(all, sum));
            let by_one = match read.is_empty() {
                true => String::new(),
                false => format!(
                    " (forall (({ROUND} Int)) (! (=> {within} ({op} {sum} {term})) {}))",
                    read.join(" ")
                ),
            };
            let zero = rat_text(Rat::int(0), self.sort).expect("0");
            format!(
                "(=> (forall (({ROUND} Int)) (=> {within} ({op} {term} {zero}))) (and ({op} {sum} \
                 {zero}){by_one}))"
            )
        };
        let said = format!("(and {} {})", when(">="), when("<="));
        let given = [&self.given[..], also].concat();
        for_every(where_all(&given, said))
    }

    /// Of two sums, one over the rounds of the other and maybe more: that it is at least
    /// the other where each of its terms is, and none of the rounds that only it has is
    /// below 0 (`sumRange_more`).
    fn over_more(&self, other: &Whole) -> String {
        let zero = rat_text(Rat::int(0), self.sort).expect("0");
        let when = |one: &Whole, more: &Whole| {
            let (lo, hi) = (&one.lo, &one.hi);
            let (from, to) = (&more.lo, &more.hi);
            let (begins, within) = match from == lo {
                true => (String::new(), format!("(<= {ROUND} {hi})")),
                false => (
                    format!("(<= {from} {lo}) "),
                    format!("(and (<= {lo} {ROUND}) (<= {ROUND} {hi}))"),
                ),
            };
            format!(
                "(=> (and {begins}(<= {} {hi}) (<= {hi} {to}) (forall (({ROUND} Int)) (=> (and (<= \
                 {from} {ROUND}) (<= {ROUND} {to})) (<= (ite {within} {} {zero}) {})))) (<= {} \
                 {}))",
                before(lo),
                one.term,
                more.term,
                one.sum,
                more.sum
            )
        };
        let said = format!("(and {} {})", when(self, other), when(other, self));
        let given = [&self.given[..], &other.given].concat();
        for_every(where_all(&given, said))
    }

    /// It, where all of `also` holds too.
    fn where_also(mut self, also: Vec<String>) -> Whole {
        self.given.extend(also);
        self
    }

    /// The positions around it that it reads.
    fn outer(&self) -> Vec<String> {
        let given = self.given.join(" ");
        let mut outer = outer(&format!("{} {} {} {given}", self.sum, self.lo, self.hi));
        outer.sort();
        outer
    }

    /// What is said of it alone: against 0.
    fn alone(&self) -> String {
        let zero = rat_text(Rat::int(0), self.sort).expect("0");
        self.against(&zero, &zero, &[])
    }

    /// Of a count for each position of an outer reading, that it is at least 1
    /// where one of its rounds counts (`sumRange_one`), for the rounds and
    /// positions whose terms a proof names.
    fn counts_one(&self) -> Option<String> {
        fn counts(s: &S) -> bool {
            match s {
                S::Atom(a) => a == "0" || a == "1",
                S::List(items) => match items.as_slice() {
                    [S::Atom(ite), _, a, b] => ite == "ite" && counts(a) && counts(b),
                    _ => false,
                },
            }
        }
        let outer = self.outer();
        (!outer.is_empty() && counts(&parse(&self.term)?)).then_some(())?;
        let mut handles = vec![handle(&self.term, ROUND)?];
        for o in &outer {
            handles.push(handle(&self.term, o)?);
        }
        let (lo, hi, term, sum) = (&self.lo, &self.hi, &self.term, &self.sum);
        let body =
            format!("(=> (and (<= {lo} {ROUND}) (<= {ROUND} {hi}) (= {term} 1)) (<= 1 {sum}))");
        for_every_with(where_all(&self.given, body), ROUND, &handles)
    }

    /// How many rounds it has, where they are the places of a list.
    fn rounds(&self, counts: &HashSet<String>) -> Option<String> {
        crate::counted_to(&self.hi, counts).filter(|_| self.lo == "0")
    }
}

/// What names stand for: a number for a sum, and those for how many of
/// something there are.
struct Names<'a> {
    is: Vec<Named>,
    counts: &'a HashSet<String>,
}

/// A name, or a function of the positions `holes` around it, and what it stands for.
struct Named {
    name: S,
    holes: Vec<String>,
    is: S,
}

impl Named {
    /// What `fact` says a name is: `(= name is)`, maybe for every position.
    fn of(fact: &str) -> Option<Named> {
        let S::List(items) = parse(fact)? else {
            return None;
        };
        let (holes, said) = match items.as_slice() {
            [S::Atom(all), holes, S::List(said)] if all == "forall" => (bound_by(holes), said),
            _ => (Vec::new(), &items),
        };
        match said.as_slice() {
            [S::Atom(op), name, is] if op == "=" => {
                let of_holes = |parts: &[S]| {
                    matches!(&parts[0], S::Atom(_))
                        && holes.len() == parts.len() - 1
                        && parts[1..].iter().all(|p| holes.contains(&print(p)))
                };
                let named = match name {
                    S::Atom(_) => holes.is_empty(),
                    S::List(parts) => !holes.is_empty() && of_holes(parts),
                };
                named.then(|| Named {
                    name: name.clone(),
                    holes,
                    is: is.clone(),
                })
            }
            _ => None,
        }
    }
}

impl Names<'_> {
    /// What `text` stands for, where it is one of the names.
    fn stands_for(&self, text: &S) -> Option<S> {
        self.is.iter().find_map(|named| {
            let mut is = vec![None; named.holes.len()];
            matched(&named.name, text, &named.holes, &mut is).then(|| {
                let by = (named.holes.iter().map(String::as_str))
                    .zip(is.into_iter().flatten())
                    .collect();
                put_for(&named.is, &by)
            })
        })
    }
}

/// Sums over the same rounds.
struct Alike<'a> {
    sums: Vec<&'a Whole>,
    /// How many rounds that is, where it is the places of a list.
    rounds: Option<String>,
    /// Each as it is written, and last the rounds.
    written: Vec<S>,
    /// The outer positions they read.
    holes: Vec<String>,
}

/// `kept`, those over the same rounds together.
fn alike<'a>(kept: &[&'a Whole], names: &Names<'_>) -> Option<Vec<Alike<'a>>> {
    let mut out: Vec<Alike<'a>> = Vec::new();
    for one in kept {
        let same = |w: &Whole| (&w.lo, &w.hi, w.sort) == (&one.lo, &one.hi, one.sort);
        match out.iter_mut().find(|alike| same(alike.sums[0])) {
            Some(alike) => alike.sums.push(one),
            None => out.push(Alike {
                sums: vec![one],
                rounds: one.rounds(names.counts),
                written: Vec::new(),
                holes: Vec::new(),
            }),
        }
    }
    for alike in &mut out {
        for text in alike.sums.iter().map(|w| &w.sum).chain(&alike.rounds) {
            alike.written.push(parse(text)?);
            for name in outer(text) {
                if !alike.holes.contains(&name) {
                    alike.holes.push(name);
                }
            }
        }
    }
    Some(out)
}

/// What a comparison adds up of sums over the same rounds.
struct Added<'a> {
    names: &'a Names<'a>,
    of: &'a Alike<'a>,
    /// What each outer position is in the comparison.
    is: Vec<Option<S>>,
    /// How many times each of `Alike::written` is added.
    times: Vec<Rat>,
    /// And those that are added as many times as a term says that is no number.
    by_term: Vec<Times>,
}

/// `Alike::written[k]`, `times` times the term `by`.
struct Times {
    k: usize,
    by: S,
    times: Rat,
}

/// How often what is read is added up.
#[derive(Clone)]
struct Often {
    times: Rat,
    by: Option<S>,
    /// Whether what is read is a whole number made a `Decimal`.
    real: bool,
}

impl Often {
    fn once(times: i128) -> Often {
        Often {
            times: Rat::int(times),
            by: None,
            real: false,
        }
    }

    fn times(&self, n: Rat) -> Option<Often> {
        Some(Often {
            times: self.times.mul(n)?,
            ..self.clone()
        })
    }

    fn by(&self, term: &S) -> Often {
        let of = |op: &str, parts: &[&S]| {
            S::List(
                [word(op)]
                    .into_iter()
                    .chain(parts.iter().copied().cloned())
                    .collect(),
            )
        };
        let term = match self.real {
            true => of("to_real", &[term]),
            false => term.clone(),
        };
        Often {
            by: Some(match &self.by {
                Some(by) => of("*", &[by, &term]),
                None => term,
            }),
            ..self.clone()
        }
    }
}

impl<'a> Added<'a> {
    fn none(of: &'a Alike<'a>, names: &'a Names<'a>) -> Self {
        Added {
            names,
            of,
            is: vec![None; of.holes.len()],
            times: vec![Rat::int(0); of.written.len()],
            by_term: Vec::new(),
        }
    }

    /// Whether `text` reads one of them.
    fn reads(&self, text: &S) -> bool {
        let here = (self.of.written.iter()).any(|sum| {
            let mut is = vec![None; self.of.holes.len()];
            matched(sum, text, &self.of.holes, &mut is)
        });
        here || (self.names.stands_for(text)).is_some_and(|is| self.reads(&is))
            || matches!(text, S::List(items) if items.iter().any(|i| self.reads(i)))
    }

    /// Adds what `text` has of each, as often as `often` says, with what else it adds
    /// left out.
    fn add(&mut self, text: &S, often: &Often) -> Option<()> {
        for (k, sum) in self.of.written.iter().enumerate() {
            let mut is = self.is.clone();
            if matched(sum, text, &self.of.holes, &mut is) {
                self.is = is;
                match &often.by {
                    None => self.times[k] = self.times[k].add(often.times)?,
                    Some(by) => self.by_term.push(Times {
                        k,
                        by: by.clone(),
                        times: often.times,
                    }),
                }
                return Some(());
            }
        }
        if let Some(is) = self.names.stands_for(text) {
            return self.add(&is, often);
        }
        let S::List(items) = text else {
            return Some(());
        };
        let minus = often.times(Rat::int(-1))?;
        match items.as_slice() {
            [S::Atom(op), all @ ..] if op == "+" => all.iter().try_for_each(|x| self.add(x, often)),
            [S::Atom(op), x] if op == "-" => self.add(x, &minus),
            [S::Atom(op), x, rest @ ..] if op == "-" => {
                self.add(x, often)?;
                rest.iter().try_for_each(|x| self.add(x, &minus))
            }
            [S::Atom(op), x, y] if op == "*" => {
                let number = |s: &S| numeral(&print(s));
                match (number(x), number(y)) {
                    (Some(n), _) => self.add(y, &often.times(n)?),
                    (_, Some(n)) => self.add(x, &often.times(n)?),
                    _ => match (self.reads(x), self.reads(y)) {
                        (false, true) => self.add(y, &often.by(x)),
                        (true, false) => self.add(x, &often.by(y)),
                        _ => Some(()),
                    },
                }
            }
            [S::Atom(op), x] if op == "to_real" => {
                let often = Often {
                    real: true,
                    ..often.clone()
                };
                self.add(x, &often)
            }
            _ => Some(()),
        }
    }

    /// The terms of `by_term`, with the names of the outer positions that the sums
    /// have. `None` where one reads another.
    fn named(&self) -> Option<Vec<Times>> {
        let named = |t: &Times| {
            let mut by = HashMap::new();
            for (hole, is) in self.of.holes.iter().zip(&self.is) {
                if let Some(S::Atom(is)) = is {
                    by.insert(is.as_str(), word(hole));
                }
            }
            let own = put_for(&t.by, &by);
            let known = (outer(&print(&own)).iter()).all(|name| self.of.holes.contains(name));
            let outside = (outer(&print(&t.by)).iter()).all(|name| by.contains_key(name.as_str()));
            (known && outside).then_some(Times { by: own, ..*t })
        };
        self.by_term.iter().map(named).collect()
    }
}

/// What becomes of a comparison of two sums as they are.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Two {
    /// It is left to the pairs of sums that are compared anyway.
    Left,
    /// It is said as the others: of those pairs only some are.
    Said,
}

/// The sums over the same rounds that a comparison in `goal` adds up, each
/// some times, and a number for each round, as one sum of what a round adds
/// to them (`sumRange_add`, `sumRange_mul`): so it is compared with 0.
fn added_up(goal: &S, kept: &[Alike<'_>], names: &Names<'_>, two: Two, out: &mut Vec<Whole>) {
    let S::List(items) = goal else { return };
    if let [S::Atom(op), l, r] = items.as_slice()
        && matches!(op.as_str(), "=" | "<=" | ">=" | "<" | ">")
    {
        for alike in kept {
            for (l, r, when) in in_each_case(l, r, alike, names) {
                out.extend(together(&l, &r, alike, names, two).map(|whole| whole.where_also(when)));
            }
        }
    }
    items
        .iter()
        .for_each(|i| added_up(i, kept, names, two, out));
}

/// The same for what is left of a comparison in `goal` where a sum in it is what one of
/// `equal` says it is.
fn added_up_with(
    goal: &S,
    equal: &[(S, S)],
    kept: &[Alike<'_>],
    names: &Names<'_>,
    out: &mut Vec<Whole>,
) {
    let S::List(items) = goal else { return };
    let added = |l: &S, r: &S, of| {
        let mut added = Added::none(of, names);
        added.add(l, &Often::once(1))?;
        added.add(r, &Often::once(-1))?;
        Some(added.times)
    };
    let and = |a: &S, b: &S| S::List(vec![S::Atom("+".to_string()), a.clone(), b.clone()]);
    if let [S::Atom(op), l, r] = items.as_slice()
        && matches!(op.as_str(), "=" | "<=" | ">=" | "<" | ">")
    {
        for of in kept {
            for (l, r, when) in in_each_case(l, r, of, names) {
                let Some(asked) = added(&l, &r, of) else {
                    continue;
                };
                for (a, b) in equal {
                    let Some(known) = added(a, b, of) else {
                        continue;
                    };
                    // Once more or once less: so that the sum is gone.
                    let gone = |by: i128| {
                        asked.iter().zip(&known).take(of.sums.len()).any(|(x, y)| {
                            !x.is_zero() && y.mul(Rat::int(by)).is_some_and(|y| y == *x)
                        })
                    };
                    let (l, r) = match (gone(1), gone(-1)) {
                        (true, _) => (and(&l, b), and(&r, a)),
                        (_, true) => (and(&l, a), and(&r, b)),
                        _ => continue,
                    };
                    for of in kept {
                        for (l, r, also) in in_each_case(&l, &r, of, names) {
                            let whole = together(&l, &r, of, names, Two::Left);
                            out.extend(whole.map(|w| w.where_also([&when[..], &also].concat())));
                        }
                    }
                }
            }
        }
    }
    items
        .iter()
        .for_each(|i| added_up_with(i, equal, kept, names, out));
}

/// The equalities that `script` says of what `is` says it is about.
fn equalities(script: &str, is: &dyn Fn(&S) -> bool) -> Vec<(S, S)> {
    fn of(s: &S, is: &dyn Fn(&S) -> bool, out: &mut Vec<(S, S)>) {
        let S::List(items) = s else { return };
        match items.as_slice() {
            [S::Atom(op), a, b] if op == "=" && is(a) && is(b) => out.push((a.clone(), b.clone())),
            [S::Atom(op), _, said] if op == "=>" => of(said, is, out),
            [S::Atom(op), all @ ..] if op == "and" => all.iter().for_each(|s| of(s, is, out)),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for line in script.lines() {
        if let Some(said) = line
            .strip_prefix("(assert ")
            .and_then(|l| l.strip_suffix(')'))
            && !said.starts_with("(= (- (|sum ")
            && let Some(said) = parse(said)
        {
            of(&said, is, &mut out);
        }
    }
    out
}

/// How many tests of a comparison are read both ways.
const MOST_CASES: usize = 3;

/// `l` and `r` for each way that the tests around the sums they add up come out, with
/// how those do.
fn in_each_case(l: &S, r: &S, of: &Alike<'_>, names: &Names<'_>) -> Vec<(S, S, Vec<String>)> {
    /// The first test around what `text` adds up, a sum of `of` being one.
    fn test(text: &S, of: &Alike<'_>, names: &Names<'_>) -> Option<S> {
        let one = |sum: &S| matched(sum, text, &of.holes, &mut vec![None; of.holes.len()]);
        if of.written.iter().any(one) {
            return None;
        }
        if let Some(is) = names.stands_for(text) {
            return test(&is, of, names);
        }
        match text {
            S::List(items) => match items.as_slice() {
                [S::Atom(op), c, a, b] if op == "ite" => {
                    let sum = |sum: &S| is_in(sum, a, &of.holes) || is_in(sum, b, &of.holes);
                    let around = of.written.iter().any(sum) && outer(&print(c)).is_empty();
                    around.then(|| c.clone())
                }
                [S::Atom(op), all @ ..] if matches!(op.as_str(), "+" | "-" | "*" | "to_real") => {
                    all.iter().find_map(|x| test(x, of, names))
                }
                _ => None,
            },
            S::Atom(_) => None,
        }
    }
    let mut out = vec![(l.clone(), r.clone(), Vec::new())];
    for _ in 0..MOST_CASES {
        let Some(c) =
            (out.iter()).find_map(|(l, r, _)| test(l, of, names).or_else(|| test(r, of, names)))
        else {
            break;
        };
        let written = print(&c);
        out = (out.iter())
            .flat_map(|(l, r, when)| {
                [(true, written.clone()), (false, format!("(not {written})"))].map(|(is, said)| {
                    let when = [&when[..], &[said]].concat();
                    (given(l, &c, is), given(r, &c, is), when)
                })
            })
            .collect();
    }
    out
}

/// `l` less `r` as one sum over the rounds of `of`; `None` where it is one of
/// them, or the difference of `two`, which are compared as they are.
fn together(l: &S, r: &S, of: &Alike<'_>, names: &Names<'_>, two: Two) -> Option<Whole> {
    let sums = &of.sums;
    let mut added = Added::none(of, names);
    added.add(l, &Often::once(1))?;
    added.add(r, &Often::once(-1))?;
    let by_term = added.named()?;
    let mut times = added.times;
    let each = match of.rounds {
        Some(_) => times.pop().expect("the rounds"),
        None => Rat::int(0),
    };
    let read: Vec<(&Whole, Rat)> = (sums.iter().copied().zip(times))
        .filter(|(_, n)| !n.is_zero())
        .collect();
    let simple = match read.as_slice() {
        [] => true,
        [_] => each.is_zero(),
        [(_, a), (_, b)] => two == Two::Left && each.is_zero() && a.add(*b)?.is_zero(),
        _ => false,
    } && by_term.is_empty();
    if simple {
        return None;
    }
    let (first, sort) = (sums[0], sums[0].sort);
    let (mut terms, mut added, mut given) = (Vec::new(), Vec::new(), Vec::new());
    for (whole, n) in &read {
        let n = rat_text(*n, sort)?;
        terms.push(format!("(* {n} {})", whole.term));
        added.push(format!("(* {n} {})", whole.sum));
        given.extend(whole.given.iter().cloned());
    }
    let rounds = || {
        let rounds = first.rounds(names.counts)?;
        Some(match sort {
            Sort::Int => rounds,
            Sort::Real => format!("(to_real {rounds})"),
        })
    };
    for Times { k, by, times } in &by_term {
        let n = format!("(* {} {})", rat_text(*times, sort)?, print(by));
        match sums.get(*k) {
            Some(whole) => {
                terms.push(format!("(* {n} {})", whole.term));
                added.push(format!("(* {n} {})", whole.sum));
                given.extend(whole.given.iter().cloned());
            }
            None => {
                added.push(format!("(* {n} {})", rounds()?));
                terms.push(n);
            }
        }
    }
    if !each.is_zero() {
        let n = rat_text(each, sort)?;
        let rounds = rounds()?;
        added.push(format!("(* {n} {rounds})"));
        terms.push(n);
    }
    Some(Whole {
        lo: first.lo.clone(),
        hi: first.hi.clone(),
        term: sum_text(terms, sort),
        sort,
        sum: sum_text(added, sort),
        given,
    })
}

/// The constants `goal` gives the functions `fact` applies to
/// `|sum all 1|` (other than `|first N|`): `|a|` for `(|items[]| |a|)`. After
/// them those at which it reads anything else of the same list: `|b|` for
/// `(|items[].name| |b|)`, where the fact is of `|items[].key|`.
fn named(fact: &str, goal: &str) -> Vec<String> {
    let at = " |sum all 1|)";
    let mut heads: Vec<&str> = Vec::new();
    let mut from = 0;
    while let Some(i) = fact[from..].find(at) {
        let end = from + i;
        if let Some(open) = fact[..end].rfind('(') {
            let head = &fact[open + 1..end];
            if head.starts_with('|')
                && head.ends_with('|')
                && !head.starts_with("|first ")
                && !heads.contains(&head)
            {
                heads.push(head);
            }
        }
        from = end + at.len();
    }
    let mut out: Vec<String> = Vec::new();
    for head in &heads {
        let call = format!("({head} ");
        let mut from = 0;
        while let Some(i) = goal[from..].find(&call) {
            let start = from + i + call.len();
            from = start;
            let rest = &goal[start..];
            let Some(r) = rest.strip_prefix('|') else {
                continue;
            };
            let Some(j) = r.find('|') else { continue };
            if !r[j + 1..].starts_with(')') {
                continue;
            }
            let arg = &rest[..j + 2];
            if !arg.starts_with(EACH) && !arg.starts_with("|sum ") && !out.iter().any(|o| o == arg)
            {
                out.push(arg.to_string());
            }
        }
    }
    let lists: Vec<&str> = heads.iter().filter_map(|head| list_of(head)).collect();
    for call in goal.split("(|").skip(1) {
        let Some((name, rest)) = call.split_once("| |") else {
            continue;
        };
        let Some((arg, _)) = rest.split_once('|') else {
            continue;
        };
        let arg = format!("|{arg}|");
        let read = list_of(name).is_some_and(|list| lists.contains(&list));
        if read && !arg.starts_with(EACH) && !arg.starts_with("|sum ") && !out.contains(&arg) {
            out.push(arg);
        }
    }
    out
}

/// The list whose items the function `name` reads at its first argument:
/// `items[]` for `items[].name`, `items[].parts[]` and `count(items[].parts)`.
fn list_of(name: &str) -> Option<&str> {
    let name = name.trim_matches('|');
    if name.contains('|') {
        return None;
    }
    let name = name.strip_prefix("the list ").unwrap_or(name);
    let name = name.strip_prefix("count(").unwrap_or(name);
    Some(&name[..name.find("[]")? + 2])
}

/// That a sum of 0s and 1s is at least 1 exactly where a round of its range is 1, and at
/// least 2 exactly where two are (SPEC.md §7.46.26).
/// [Lean: `Entia.Sums.two_rounds`, `Entia.Sums.steps_two_points`, `Entia.Sums.steps_within`.]
#[derive(Debug, Clone)]
struct TwoRounds {
    /// The function `P` of the sum.
    prefix: usize,
    /// The functions that give two such rounds, quoted: of what `P` is told, so that
    /// one of those rounds, which says the same, names no others.
    names: [String; 2],
    /// What those take.
    takes: String,
    /// The facts, each with the names written as in `names`.
    facts: Vec<String>,
}

/// The first round of a sum's range that is 1, as a function of the outer
/// position the sum reads (SPEC.md §7.46.8).
#[derive(Debug, Clone)]
pub struct First {
    /// The function's name, quoted.
    pub name: String,
    /// The function `P` of the sum.
    pub prefix: usize,
    /// When the sum is at least 1, the round is in the range, is 1, and
    /// the sum before it is 0; `|sum all 1|` is the outer position.
    pub fact: String,
}

/// `script` with the rounds of each loop from a number, `(ite (<= from
/// to) (+ (- to from) 1) 0)`, written `(ite (<= 0 n) n 0)` with `n` as
/// simple as it gets (a loop over a list's positions, `0 to count - 1`,
/// runs `(ite (<= 0 count) count 0)` rounds), or `None` when there is no
/// such loop. The same numbers either way, so a model of one is a model
/// of the other; Z3 finds examples more readily in this form (positions
/// start at 0, SPEC.md §7.40.2).
pub(crate) fn simple_rounds(script: &str) -> Option<String> {
    fn rewrite(s: &S, changed: &mut bool) -> S {
        let S::List(items) = s else {
            return s.clone();
        };
        let items: Vec<S> = items.iter().map(|i| rewrite(i, changed)).collect();
        if let [S::Atom(ite), S::List(test), S::List(plus), S::Atom(zero)] = items.as_slice()
            && ite == "ite"
            && zero == "0"
            && let [S::Atom(le), from, to] = test.as_slice()
            && le == "<="
            && let [S::Atom(add), S::List(minus), S::Atom(one)] = plus.as_slice()
            && add == "+"
            && one == "1"
            && let [S::Atom(sub), to2, from2] = minus.as_slice()
            && sub == "-"
            && to2 == to
            && from2 == from
            && let Some((f, i)) = linear(from)
            && f.is_empty()
            && let Some((x, k)) = linear(to)
        {
            *changed = true;
            let n = rendered(&x, k - i + 1);
            return parse(&format!("(ite (<= 0 {n}) {n} 0)")).unwrap_or(S::List(items));
        }
        S::List(items)
    }
    let mut changed = false;
    let mut out = String::new();
    for line in script.lines() {
        match line.contains("(ite (<= ").then(|| parse(line)).flatten() {
            Some(s) => {
                let mut here = false;
                let s = rewrite(&s, &mut here);
                changed |= here;
                out.push_str(&if here { print(&s) } else { line.to_string() });
            }
            None => out.push_str(line),
        }
        out.push('\n');
    }
    changed.then_some(out)
}

/// `t` as a name plus a number (`x`, `(+ x 2)`, `(- x 1)`, `3`; the name
/// empty for a number).
fn linear(t: &S) -> Option<(String, i128)> {
    let whole = |s: &S| match s {
        S::Atom(a) => numeral(a).filter(|n| n.1 == 1).map(|n| n.0),
        S::List(_) => None,
    };
    match t {
        S::Atom(a) => Some(match numeral(a) {
            Some(Rat(n, 1)) => (String::new(), n),
            Some(_) => return None,
            None => (a.clone(), 0),
        }),
        S::List(items) => match items.as_slice() {
            [S::Atom(op), x, c] if (op == "+" || op == "-") && whole(c).is_some() => {
                let (x, k) = linear(x)?;
                let c = whole(c)?;
                Some((x, if op == "+" { k + c } else { k - c }))
            }
            [S::Atom(op), c, x] if op == "+" && whole(c).is_some() => {
                let (x, k) = linear(x)?;
                Some((x, k + whole(c)?))
            }
            _ => Some((print(t), 0)),
        },
    }
}

/// `s` as a place and the whole number above 0 added to it, where it is written so.
pub(super) fn place_and_number(s: &S) -> Option<(String, i128)> {
    let S::List(items) = s else { return None };
    // A `Decimal` is written with its point.
    let whole = |s: &S| matches!(s, S::Atom(a) if a.chars().all(|c| c.is_ascii_digit()));
    if !items.iter().any(whole) {
        return None;
    }
    linear(s).filter(|(x, k)| !x.is_empty() && *k > 0)
}

/// Whether `a < b` follows from `known` at a glance: the same name, or a
/// fact `x <= y` with `a`'s name in `x` and `b`'s in `y`.
fn below(a: &str, b: &str, known: &[String]) -> bool {
    let (Some((x, i)), Some((y, j))) = (
        parse(a).as_ref().and_then(linear),
        parse(b).as_ref().and_then(linear),
    ) else {
        return false;
    };
    if x == y {
        return i < j;
    }
    fn facts(s: &S, out: &mut Vec<(S, S)>) {
        let S::List(items) = s else { return };
        match items.as_slice() {
            [S::Atom(and), rest @ ..] if and == "and" => rest.iter().for_each(|r| facts(r, out)),
            [S::Atom(le), l, r] if le == "<=" => out.push((l.clone(), r.clone())),
            _ => {}
        }
    }
    let mut pairs = Vec::new();
    for k in known {
        if let Some(s) = parse(k) {
            facts(&s, &mut pairs);
        }
    }
    pairs.iter().any(|(l, r)| match (linear(l), linear(r)) {
        // a = x + i <= y' + (r_c - l_c) + i < b
        (Some((lx, lc)), Some((ry, rc))) => lx == x && ry == y && rc + i - lc < j,
        _ => false,
    })
}

impl Sums {
    pub fn of(program: &guess::Proving<'_>) -> Self {
        Sums {
            again: program.again,
            lemmas: program.lemmas.clone(),
            ..Sums::default()
        }
    }

    /// Notes what the declared `name` is, or gives.
    pub(super) fn declared(&mut self, name: &str, sort: &str) {
        let kind = match sort {
            "Bool" => None,
            "Real" => Some(Sort::Real),
            _ => return,
        };
        if !self.kinds.contains_key(name) {
            Arc::make_mut(&mut self.kinds).insert(name.to_string(), kind);
        }
    }

    /// What the term `s` is.
    fn kind(&self, s: &S) -> Kind {
        let named = |name: &str| self.kinds.get(name).copied();
        let items = match s {
            S::Atom(a) if a == "true" || a == "false" => return None,
            S::Atom(a) if a.contains('.') && numeral(a).is_some() => return Some(Sort::Real),
            S::Atom(a) => return named(a).unwrap_or(Some(Sort::Int)),
            S::List(items) => items,
        };
        let Some(S::Atom(head)) = items.first() else {
            return Some(Sort::Int);
        };
        match head.as_str() {
            "and" | "or" | "not" | "=>" | "=" | "distinct" | "<" | "<=" | ">" | ">=" | "forall"
            | "exists" | "|isInt|" => None,
            "/" | "to_real" => Some(Sort::Real),
            "let" => self.kind(items.last().expect("a body")),
            "ite" | "+" | "-" | "*" => {
                let parts = &items[if head == "ite" { 2 } else { 1 }..];
                let mut kinds = parts.iter().map(|part| self.kind(part));
                kinds
                    .find(|kind| *kind != Some(Sort::Int))
                    .unwrap_or(Some(Sort::Int))
            }
            name => match self.prefixes.iter().find(|p| p.name == name) {
                Some(prefix) => Some(prefix.sort),
                None => named(name).unwrap_or(Some(Sort::Int)),
            },
        }
    }

    fn prefix(&mut self, template: String, sort: Sort, args: Vec<Sort>) -> usize {
        if let Some(k) = self
            .prefixes
            .iter()
            .position(|p| p.template == template && p.sort == sort && p.args == args)
        {
            return k;
        }
        let name = format!("|sum {}|", self.prefixes.len() + 1);
        self.prefixes.push(Prefix {
            name,
            sort,
            template,
            args,
        });
        self.prefixes.len() - 1
    }

    /// `P(args, t)`, with the fact `P(args, t) - P(args, t - 1) =
    /// m(args, t)`, for every value of the outer positions it reads.
    fn at(&mut self, k: usize, args: &[String], t: &str) -> String {
        let p = &self.prefixes[k];
        let applied = |t: &str| match args.is_empty() {
            true => format!("({} {t})", p.name),
            false => format!("({} {} {t})", p.name, args.join(" ")),
        };
        let here = applied(t);
        let below = before(t);
        let term = p.of(t, args);
        let fact = for_every(format!("(= (- {here} {}) {term})", applied(&below)));
        if !self.facts.contains(&fact) {
            if outer(t).iter().any(|position| !args.contains(position)) {
                self.downwards.push(fact.clone());
            }
            self.facts.push(fact);
            self.points.push((k, t.to_string()));
            self.points.push((k, below));
        }
        here
    }

    /// States each of the first `rounds` steps of every sum, those over the places
    /// of a list that rounds appended to too: for a proof that has a list equal to
    /// one of `rounds` items written out. Any of the lists added up may be that one,
    /// or made of it.
    pub(super) fn first_steps(&mut self, rounds: usize) {
        for over in &self.over.clone() {
            self.in_places(over, &over.sum);
        }
        for k in 0..self.prefixes.len() {
            if self.prefixes[k].args.is_empty() {
                for round in 0..rounds {
                    self.at(k, &[], &round.to_string());
                }
            }
        }
    }

    /// All that [`Sums::script`] may say, without the `assert` around it: what defines
    /// the sums, whatever their terms are.
    pub fn defining(&self) -> impl Iterator<Item = String> {
        let points = (self.points.iter().enumerate())
            .map(|(i, (_, t))| format!("(= {} {t})", point_name(i)));
        self.facts.iter().cloned().chain(points)
    }

    /// The declarations and facts of a script about `text`: the functions
    /// `P` that `text` reads (or a fact about one of those does), what
    /// holds of them, and a constant for every number one is applied to.
    /// The others are left out: they are functions nothing else reads, so
    /// leaving out what holds of them assumes less.
    /// `said` is what the script says already.
    pub fn script(&self, text: &str, said: &str, out: &mut String) {
        use std::fmt::Write as _;
        let named: HashMap<&str, usize> = (self.prefixes.iter().enumerate())
            .map(|(k, p)| (p.name.as_str(), k))
            .collect();
        let names = |t: &str| -> Vec<usize> {
            let mut names: Vec<usize> = (crate::names_in(t).into_iter())
                .filter_map(|name| named.get(name).copied())
                .collect();
            names.sort_unstable();
            names.dedup();
            names
        };
        let read: Vec<Vec<usize>> = self.facts.iter().map(|fact| names(fact)).collect();
        let mut used = vec![false; self.prefixes.len()];
        for k in names(said) {
            used[k] = true;
        }
        let before = used.clone();
        let mut todo = names(text);
        while let Some(k) = todo.pop() {
            if std::mem::replace(&mut used[k], true) {
                continue;
            }
            for read in read.iter().filter(|read| read.contains(&k)) {
                todo.extend(read.iter().filter(|&&j| !used[j]));
            }
        }
        for (k, one) in used.iter_mut().enumerate() {
            *one &= !before[k];
        }
        for (_, p) in self.prefixes.iter().enumerate().filter(|(k, _)| used[*k]) {
            let (sort, takes) = (p.sort.word(), p.takes());
            let _ = writeln!(out, "(declare-fun {} ({takes}) {sort})", p.name);
        }
        for (i, (k, t)) in self.points.iter().enumerate() {
            if used[*k] && outer(t).is_empty() {
                let name = point_name(i);
                let _ = writeln!(out, "(declare-const {name} Int)");
                let _ = writeln!(out, "(assert (= {name} {t}))");
            }
        }
        for (fact, read) in self.facts.iter().zip(&read) {
            if read.iter().any(|&k| used[k]) {
                let _ = writeln!(out, "(assert {fact})");
            }
        }
    }

    /// How much is known of the sums so far.
    pub fn stated(&self) -> Stated {
        Stated {
            facts: self.facts.len(),
            points: self.points.len(),
            counted: self.counted.len(),
            over: self.over.len(),
            wholes: self.wholes.len(),
        }
    }

    /// Forgets what was worked out of a round, since there was only what `since` says,
    /// that names what is not `known` after its loop.
    pub fn known_after(&mut self, since: &Stated, known: &dyn Fn(&str) -> bool) {
        fn keep<T>(all: &mut Vec<T>, from: usize, kept: impl Fn(&T) -> bool) {
            let since = all.split_off(from.min(all.len()));
            all.extend(since.into_iter().filter(kept));
        }
        keep(&mut self.facts, since.facts, |f| known(f));
        // A point is named by its place among them.
        for (_, t) in &mut self.points[since.points..] {
            if !known(t) {
                *t = "0".to_string();
            }
        }
        keep(&mut self.counted, since.counted, |(_, fact)| known(fact));
        keep(&mut self.over, since.over, |over| {
            let texts = [&over.last, &over.text, &over.sum];
            texts.into_iter().chain(&over.leans).all(|t| known(t))
        });
        keep(&mut self.wholes, since.wholes, |whole| {
            let texts = [&whole.lo, &whole.hi, &whole.term, &whole.sum];
            texts.into_iter().all(|t| known(t)) && whole.given.iter().all(|t| known(t))
        });
    }

    /// Whether `line` of a script is what defines a sum, not something known of it.
    fn says(&self, line: &str) -> bool {
        is_fact(line, &self.facts)
    }

    /// Whether `script` reads a sum.
    pub fn are_in(&self, script: &str) -> bool {
        (self.prefixes.iter()).any(|p| script.contains(p.name.as_str()))
    }

    /// `goal` (the formula a proof refutes: it is asserted not to hold)
    /// with, for every position a rule of it reads "for every position"
    /// (the position a counterexample names), the first round of each sum
    /// `read` names that reads one outer position, for that position
    /// (SPEC.md §7.46.8). It holds for every position (the least round
    /// that is 1 is such a round), so the goal means what it meant; stated
    /// there only, it names one round for each, not one for every round it
    /// names in turn.
    #[cfg(test)]
    pub fn firsts(&self, goal: &str, read: &str) -> String {
        self.firsts_of(goal, &self.templates(read))
    }

    /// [`Sums::firsts`], with `facts` ([`Sums::templates`]).
    fn firsts_of(&self, goal: &str, facts: &[String]) -> String {
        if facts.is_empty() {
            return goal.to_string();
        }
        // `holds`: whether `s` is asserted to hold (else not to hold).
        fn walk(s: &S, holds: bool, facts: &[String]) -> S {
            let S::List(items) = s else { return s.clone() };
            let head = match items.first() {
                Some(S::Atom(h)) => h.as_str(),
                _ => return s.clone(),
            };
            let at = |i: usize, holds: bool| walk(&items[i], holds, facts);
            let mut out = items.clone();
            match (head, items.len()) {
                ("not", 2) => out[1] = at(1, !holds),
                ("and" | "or", _) => (1..items.len()).for_each(|i| out[i] = at(i, holds)),
                ("=>", 3) => {
                    out[1] = at(1, !holds);
                    out[2] = at(2, holds);
                }
                ("ite", 4) => match (&items[2], &items[3]) {
                    (S::Atom(t), S::Atom(f)) if t == "true" && f == "false" => {
                        out[1] = at(1, holds)
                    }
                    (S::Atom(t), S::Atom(f)) if t == "false" && f == "true" => {
                        out[1] = at(1, !holds)
                    }
                    _ => {}
                },
                // A position a counterexample names: `exists` that holds,
                // `forall` that does not.
                (q @ ("exists" | "forall"), 3) if (q == "exists") == holds => {
                    let S::List(binders) = &items[1] else {
                        return s.clone();
                    };
                    let mut stated = Vec::new();
                    for b in binders {
                        if let S::List(b) = b
                            && let [S::Atom(v), S::Atom(sort)] = b.as_slice()
                            && v.starts_with(EACH)
                            && sort == "Int"
                        {
                            stated.extend(facts.iter().map(|f| f.replace("|sum all 1|", v)));
                        }
                    }
                    let body = at(2, holds);
                    out[2] = match stated.is_empty() {
                        true => body,
                        false => {
                            let facts =
                                parse(&format!("(and {})", stated.join(" "))).expect("facts parse");
                            let op = if q == "exists" { "and" } else { "=>" };
                            S::List(vec![S::Atom(op.to_string()), facts, body])
                        }
                    };
                }
                (q @ ("exists" | "forall"), 3) => {
                    let _ = q;
                    out[2] = at(2, holds);
                }
                _ => {}
            }
            S::List(out)
        }
        match parse(goal) {
            Some(g) => print(&walk(&g, false, facts)),
            None => goal.to_string(),
        }
    }

    /// `script` (as `Unit::script` writes it: the goal, asserted not to
    /// hold, last) with the first rounds of `firsts` in its goal, and
    /// their functions declared. `None` when it gets none.
    pub fn with_firsts(&self, script: &str) -> Option<String> {
        self.with_firsts_of(script, false)
    }

    /// [`Sums::with_firsts`], with only the facts nearest to the goal, those of the first
    /// rounds among them.
    pub fn with_near_firsts(&self, script: &str) -> Option<String> {
        self.with_firsts_of(script, true)
    }

    fn with_firsts_of(&self, script: &str, near: bool) -> Option<String> {
        let body = script.trim_end();
        let start = body.rfind("\n(assert (not ").map(|i| i + 1).unwrap_or(0);
        let last = &body[start..];
        let goal = last.strip_prefix("(assert (not ")?.strip_suffix("))")?;
        let read = &body[..start];
        let mut facts = self.templates(read);
        if near {
            // Those of a sum of what the goal leads to.
            let seen = near::led_to(script)?;
            facts.retain(|fact| {
                let mut of = names_of(fact).filter(|name| name.contains("[]"));
                of.all(|name| seen.contains(name))
            });
        }
        let more = self.firsts_of(goal, &facts);
        let ground = self.ground_firsts(goal, &facts);
        if more == goal && ground.is_empty() {
            return None;
        }
        let mut out = String::new();
        for first in &self.firsts {
            if more.contains(first.name.as_str()) || ground.iter().any(|g| g.contains(&first.name))
            {
                out.push_str(&format!("(declare-fun {} (Int) Int)\n", first.name));
            }
        }
        out.push_str(read);
        for g in &ground {
            out.push_str(&format!("(assert {g})\n"));
        }
        out.push_str(&format!("(assert (not {more}))\n"));
        match near {
            true => near::nearest(&out).or(Some(out)),
            false => Some(out),
        }
    }

    /// `script` with what is said of the sums and the lists it names that
    /// most proofs need not read, as much of it as `more` says. `None` when
    /// that is nothing.
    pub fn with_more(&self, script: &str, more: More) -> Option<String> {
        let body = script.trim_end();
        let start = body.rfind("\n(assert (not ")? + 1;
        let names = |text: &'_ str| -> HashSet<String> {
            let names = text.split('|').skip(1).step_by(2);
            names.map(str::to_string).collect()
        };
        let mut known = names(script);
        let mut counts = String::new();
        for (name, fact) in &self.counted {
            let fact = format!("(assert {fact})\n");
            if known.contains(name.trim_matches('|')) && !counts.contains(&fact) {
                counts.push_str(&fact);
            }
        }
        // The sums those read that the script does not.
        let mut steps = String::new();
        if !counts.is_empty() {
            let there: HashSet<&str> = script.lines().collect();
            let mut read = String::new();
            self.script(&counts, "", &mut read);
            for line in read.lines().filter(|line| !there.contains(line)) {
                steps.push_str(line);
                steps.push('\n');
            }
            known.extend(names(&steps));
        }
        // Only what is declared is read.
        let declared = |fact: &str| {
            let mut left = names(fact).into_iter().filter(|n| !known.contains(n));
            left.all(|n| fact.contains(&format!("(|{n}| Int)")))
        };
        // A sum for every position of an outer one is read by its `P`.
        let read = |whole: &Whole| {
            let mut names = whole.sum.split('|').skip(1).step_by(2);
            script.contains(&whole.sum)
                || counts.contains(&whole.sum)
                || (!whole.outer().is_empty()
                    && names.any(|n| n.starts_with("sum ") && known.contains(n)))
        };
        let kept: Vec<&Whole> = self.wholes.iter().filter(|whole| read(whole)).collect();
        let mut said: Vec<String> = match more {
            More::Compared => Vec::new(),
            _ => kept.iter().map(|whole| whole.alone()).collect(),
        };
        let mut pairs: Vec<(&Whole, &Whole)> = (kept.iter().enumerate())
            .flat_map(|(k, one)| kept[..k].iter().map(move |other| (one, other)))
            .filter(|(one, other)| {
                (one.lo == other.lo || one.term == other.term)
                    && one.sort == other.sort
                    && one.outer() == other.outer()
            })
            .map(|(one, other)| (*one, *other))
            .collect();
        // Those of what is to be proved first.
        let goal = parse(body[start..].trim())?;
        let mut asked: Vec<&str> = Vec::new();
        for whole in &kept {
            if is_in(&parse(&whole.sum)?, &goal, &outer(&whole.sum)) {
                asked.push(&whole.sum);
            }
        }
        let asked = |whole: &Whole| asked.contains(&whole.sum.as_str());
        // And those over the same rounds or of the same term.
        pairs.sort_by_key(|(one, other)| {
            let unasked = [one, other].iter().filter(|w| !asked(w)).count();
            (one.hi != other.hi && one.term != other.term, unasked)
        });
        pairs.truncate(MOST_COMPARED);
        said.extend((pairs.iter()).map(|(one, other)| {
            match (&one.lo, &one.hi) == (&other.lo, &other.hi) {
                true => one.against(&other.term, &other.sum, &other.given),
                false => one.over_more(other),
            }
        }));
        // What is to be proved, where it adds up several sums, or compares one
        // with a number for each round.
        let is = (self.counted.iter())
            .filter_map(|(_, fact)| Named::of(fact))
            .collect();
        let named = Names {
            is,
            counts: &self.counts,
        };
        let mut together = Vec::new();
        let groups = alike(&kept, &named)?;
        added_up(&goal, &groups, &named, Two::Left, &mut together);
        let sums: Vec<S> = kept.iter().filter_map(|w| parse(&w.sum)).collect();
        let of_sums = |s: &S| sums.iter().any(|sum| is_in(sum, s, &[]));
        let equal = equalities(&body[..start], &of_sums);
        added_up_with(&goal, &equal, &groups, &named, &mut together);
        // Not where it hangs on a round that only what it was read in can name.
        let outside = |bound: &[String], whole: &Whole| {
            let said = [&whole.given[..], &[whole.term.clone(), whole.sum.clone()]].concat();
            !(bound.iter().filter(|name| *name != ROUND))
                .any(|name| said.iter().any(|t| t.contains(name.as_str())))
        };
        let bound = bound_in(&goal);
        together.retain(|whole| outside(&bound, whole));
        // And what is known of them: as many that pass as there are.
        let mut known = Vec::new();
        for line in body[..start].lines() {
            if let Some(fact) = line.strip_prefix("(assert ")
                && !self.says(line)
                && let Some(fact) = parse(&fact[..fact.len() - 1])
            {
                let from = known.len();
                added_up(&fact, &groups, &named, Two::Said, &mut known);
                let bound = bound_in(&fact);
                let found = known.split_off(from);
                known.extend(found.into_iter().filter(|whole| outside(&bound, whole)));
            }
        }
        // All of them: which is needed does not show in how they are written, and the
        // order of the rules is not to matter (SPEC.md §7.19.9).
        for whole in known {
            if !together.contains(&whole) {
                together.push(whole);
            }
        }
        said.extend(together.iter().map(Whole::alone));
        said.extend(
            (kept.iter())
                .filter(|whole| asked(whole))
                .filter_map(|w| w.counts_one()),
        );
        said.retain(|fact| declared(fact));
        if said.is_empty() && (counts.is_empty() || more == More::Compared) {
            return None;
        }
        let mut facts = steps + &counts;
        for fact in &said {
            facts.push_str(&format!("(assert {fact})\n"));
        }
        let mut out = format!("{}{facts}{}\n", &body[..start], &body[start..]);
        if more == More::Opaque {
            out = named_apart(&kept, &out)?;
        }
        Some(out)
    }

    /// Keeps what rounds appended to a list, and that its items are as many
    /// as the rounds that did.
    pub fn made(&mut self, made: Made) {
        if made.cond.as_deref() != Some("true") {
            let one = match &made.cond {
                Some(cond) => format!("(ite {cond} 1 0)"),
                None => made.size.clone(),
            };
            if let Some(sum) = self.sum(&made.from, &made.to, &made.round, &one, Sort::Int) {
                let fact = for_every(format!("(= {} {sum})", made.added));
                self.counted.push((made.name.clone(), fact));
            }
        }
        self.made.push(made);
    }

    /// The sum, for `round` from 0 to `hi`, of what `term` says of the items of
    /// a list that rounds appended to: of the `k` items it had, then of
    /// theirs, each a sum from 0 (`sumRange_split`, `sumRange_move`). `None`
    /// where the range is not that of such a list.
    fn joined(&mut self, hi: &str, round: &str, term: &str, sort: Sort) -> Option<String> {
        if self.as_one {
            return None;
        }
        let Parted {
            k,
            added,
            had,
            theirs,
        } = self.parted(hi, round, term)?;
        let had = self.sum("0", &before(&k), round, &had, sort)?;
        let theirs = self.sum("0", &before(&added), round, &theirs, sort)?;
        let split = format!("(+ {had} {theirs})");
        if crate::is_count(&k, &self.counts) {
            return Some(split);
        }
        // A `k` of the program's own may be below 0: then no list had them, and
        // the rounds from 0 are not all of the appended ones.
        self.as_one = true;
        let plain = self.sum("0", hi, round, term, sort);
        self.as_one = false;
        Some(format!("(ite (<= 0 {k}) {split} {})", plain?))
    }

    /// The rounds from 0 to `hi` in two parts, where `term` tests whether a round
    /// is before a place `k` and there are as many as something counts after it, or
    /// whether it is the last one.
    pub(super) fn parted(&self, hi: &str, round: &str, term: &str) -> Option<Parted> {
        if !["<", "="]
            .map(|op| term.contains(&format!("({op} {round} ")))
            .contains(&true)
        {
            return None;
        }
        let read = parse(term)?;
        let mut tests = Vec::new();
        splits(&read, round, &mut tests);
        let count = simplest(&format!("(+ {hi} 1)"));
        let (test, k, added) = tests.into_iter().find_map(|(test, k)| {
            let added =
                (more_than(&count, &k)).filter(|added| test_op(&test) == "<" || added == "1")?;
            crate::is_count(&added, &self.counts).then_some((test, k, added))
        })?;
        const HERE: &str = "|sum here|";
        // A place after the `k`: no round before is there, and theirs are read
        // from the first of them.
        let later = |s: &S, theirs: bool| {
            places(s, round, &|op, place| {
                let past = more_than(&place, &k)?;
                match theirs {
                    // The only one of them is the first.
                    true if op == "=" && past == "0" && added == "1" => Some("true".to_string()),
                    true => Some(format!("({op} {HERE} {past})")),
                    false => crate::is_count(&past, &self.counts).then(|| (op == "<").to_string()),
                }
            })
        };
        let before = test_op(&test) == "<";
        let theirs = print(&later(&given(&read, &test, !before), true))
            .replace(&format!("(- {round} {k})"), HERE)
            .replace(round, &format!("(+ {round} {k})"))
            .replace(HERE, round);
        let had = print(&folded(&later(&given(&read, &test, before), false)));
        Some(Parted {
            k,
            added,
            had,
            theirs,
        })
    }

    /// The sum, for `round` over every place of the items that rounds
    /// appended to a list, of a product `text` that reads the round of the
    /// place and not the place: the sum over the rounds that appended one
    /// (`sumRange_made`).
    fn over_rounds(&mut self, hi: &str, round: &str, text: &str, sort: Sort) -> Option<String> {
        if self.by_place {
            return None;
        }
        let zero = rat_text(Rat::int(0), sort).expect("0");
        let given =
            (self.given_by(round, text, sort)).filter(|given| given.last == simplest(hi))?;
        // Of a list made of one that rounds made, whether both appended is one
        // condition: a row of them does not double what is read.
        let one = match parse(&given.text) {
            _ if given.cond == "true" => given.text.clone(),
            Some(S::List(items)) => match items.as_slice() {
                [S::Atom(ite), c, x, S::Atom(z)] if ite == "ite" && *z == zero => {
                    format!(
                        "(ite (and {} {}) {} {zero})",
                        given.cond,
                        print(c),
                        print(x)
                    )
                }
                _ => format!("(ite {} {} {zero})", given.cond, given.text),
            },
            _ => format!("(ite {} {} {zero})", given.cond, given.text),
        };
        let sum = self.sum(&given.from, &given.to, &given.round, &one, sort)?;
        // What it is compared with (`Sums::with_more`): the same of all the items
        // the list was made of, back to the first list.
        if !self.of_all {
            let mut all = given;
            while all.from == "0"
                && let Some(before) = self.given_by(&all.round, &all.text, sort)
                && before.last == simplest(&all.to)
            {
                all = before;
            }
            self.of_all = true;
            self.sum(&all.from, &all.to, &all.round, &all.text, sort);
            self.of_all = false;
            let over = Over {
                last: simplest(hi),
                round: round.to_string(),
                text: text.to_string(),
                sort,
                sum: sum.clone(),
                leans: self.leans(),
            };
            if !self.over.contains(&over) {
                self.over.push(over);
            }
        }
        Some(sum)
    }

    /// Keeps, of what a sum over a part of the places of such a list adds up
    /// (`text`), that over all of them it is the sum over the rounds: a part,
    /// as from the second place on, is over no rounds that are known.
    fn a_part(&mut self, round: &str, text: &str, sort: Sort) -> Option<()> {
        if self.by_place {
            return None;
        }
        let last = self.given_by(round, text, sort)?.last;
        let sum = self.over_rounds(&last, round, text, sort)?;
        let over = Over {
            last,
            round: round.to_string(),
            text: text.to_string(),
            sort,
            sum,
            leans: self.leans(),
        };
        self.in_places(&over, "")
    }

    /// States that a sum over every place of such a list is the one over the rounds,
    /// for a proof that reads it by its places, or reads `read`.
    fn in_places(&mut self, over: &Over, read: &str) -> Option<()> {
        let Over {
            last, round, text, ..
        } = over;
        let wholes = self.wholes.len();
        self.by_place = true;
        let places = self.sum("0", last, round, text, over.sort);
        self.by_place = false;
        self.wholes.truncate(wholes);
        let places = places?;
        let fact = for_every(where_all(&over.leans, format!("(= {places} {})", over.sum)));
        let reads = |p: &&Prefix| places.contains(&p.name) || read.contains(&p.name);
        for p in self.prefixes.iter().filter(reads) {
            let told = (p.name.clone(), fact.clone());
            if !self.counted.contains(&told) {
                self.counted.push(told);
            }
        }
        Some(())
    }

    /// What `text`, read for `round` over every place of the items that
    /// rounds appended to a list, is for the round that gave the item.
    fn given_by(&mut self, round: &str, text: &str, sort: Sort) -> Option<Given> {
        /// The rounds outside that `rank` is applied to at `round`.
        fn outside(s: &S, rank: &str, round: &str) -> Option<Vec<S>> {
            let S::List(items) = s else { return None };
            match items.as_slice() {
                [S::Atom(head), outer @ .., S::Atom(at)] if head == rank && at == round => {
                    Some(outer.to_vec())
                }
                // What a quantifier binds is no round outside it.
                [S::Atom(q), ..] if binds(q) => (items.iter())
                    .find_map(|i| outside(i, rank, round))
                    .filter(|outer| outer.is_empty()),
                _ => items.iter().find_map(|i| outside(i, rank, round)),
            }
        }
        let read = parse(text)?;
        let (made, around, last) = self.made.iter().find_map(|made| {
            let rank = made.rank.as_ref()?;
            let of = [Some(rank), made.spot.as_ref()];
            let of = of.into_iter().flatten().find(|of| text.contains(*of))?;
            let around = outside(&read, of, round)?;
            let around: Vec<String> = around.iter().map(print).collect();
            // The places of the list those outer rounds made, not of another.
            let added = in_rounds(&made.added, &made.outer, &around);
            Some((made.clone(), around, before(&added)))
        })?;
        self.renamed += 1;
        let new = format!("{EACH}made {}|", self.renamed);
        let head = [&[made.rank?], &around[..]].concat().join(" ");
        let mut text = text.replace(&format!("({head} {round})"), &new);
        let there = |t: &str| in_rounds(&t.replace(&made.round, &new), &made.outer, &around);
        let spot = format!("{EACH}spot {}|", self.renamed);
        if let Some(of) = &made.spot {
            let head = [std::slice::from_ref(of), &around[..]].concat().join(" ");
            text = text.replace(&format!("({head} {round})"), &spot);
        }
        if text.contains(round) {
            return None;
        }
        // Of a round that may append several, the sum over its spots
        // (`sumRange_parts`).
        if made.spot.is_some() {
            let last = before(&there(&made.size));
            let sum = self.sum("0", &last, &spot, &text, sort)?;
            self.whole(("0", &last), &spot, &text, sort, &sum);
            text = sum;
        }
        Some(Given {
            from: there(&made.from),
            to: there(&made.to),
            cond: there(made.cond.as_deref().unwrap_or("true")),
            round: new,
            last,
            text,
        })
    }

    /// What must hold for a sum just worked out to be that sum.
    fn leans(&self) -> Vec<String> {
        match self.leaned {
            true => self.known.clone(),
            false => Vec::new(),
        }
    }

    /// Keeps of `sum` that it is the sum of `term` for `round` from `lo` to `hi`.
    pub fn whole(
        &mut self,
        (lo, hi): (&str, &str),
        round: &str,
        term: &str,
        sort: Sort,
        sum: &str,
    ) {
        // What is known of a number or a name is known of it by itself.
        if !sum.starts_with('(') {
            return;
        }
        let given = self.leans();
        let term = term.replace(round, ROUND);
        // It holds for every outer position it reads: they are named by where
        // they first come, so that two such sums are read for the same ones.
        let names = outer(&format!("{lo} {hi} {sum} {term} {}", given.join(" ")));
        let named = |text: &str| {
            let names = names.iter().enumerate();
            names.fold(text.to_string(), |text, (i, name)| {
                text.replace(name, &format!("{EACH}outer {}|", i + 1))
            })
        };
        let whole = Whole {
            lo: named(lo),
            hi: named(hi),
            term: named(&term),
            sort,
            sum: named(sum),
            given: given.iter().map(|g| named(g)).collect(),
        };
        if !self.wholes.contains(&whole) {
            self.wholes.push(whole);
        }
    }

    /// The facts of `firsts` about the sums `read` names, with `|sum all 1|` for the
    /// outer position.
    fn templates(&self, read: &str) -> Vec<String> {
        let reads = |k: usize| read.contains(self.prefixes[k].name.as_str());
        let firsts = self.firsts.iter().filter(|f| reads(f.prefix));
        firsts.map(|f| f.fact.clone()).collect()
    }

    /// The facts of `templates` at the positions the goal names by a
    /// constant (`(|items[]| |a|)` where a fact reads
    /// `(|items[]| |sum all 1|)`): they hold for every position, so also
    /// for these. At most a few.
    fn ground_firsts(&self, goal: &str, facts: &[String]) -> Vec<String> {
        const MOST: usize = 8;
        let mut out: Vec<String> = Vec::new();
        for fact in facts {
            for x in named(fact, goal) {
                let fact = fact.replace("|sum all 1|", &x);
                if !out.contains(&fact) && out.len() < MOST {
                    out.push(fact);
                }
            }
        }
        out
    }

    /// `script` (which has these sums in it, as `script` writes them)
    /// with every number a function `P` is applied to kept small, so that
    /// a model's sums can be written out: each `P` is then defined, as the
    /// sum of its monomial from `-limit` up to its position (at most
    /// `limit`), in place of the facts about it, which hold of that sum
    /// at small numbers. So every model of it has the sums of the program
    /// (SPEC.md §7.46.4).
    pub fn small(&self, script: &str, limit: i128) -> String {
        let mut dropped: Vec<String> = Vec::new();
        let mut defined = String::new();
        let num = |n: i128| match n < 0 {
            true => format!("(- {})", n.unsigned_abs()),
            false => n.to_string(),
        };
        let mut present = vec![false; self.prefixes.len()];
        for (k, p) in self.prefixes.iter().enumerate() {
            let (sort, takes) = (p.sort.word(), p.takes());
            let declared = format!("(declare-fun {} ({takes}) {sort})", p.name);
            if !script.lines().any(|l| l == declared) {
                continue;
            }
            present[k] = true;
            dropped.push(declared);
            let zero = rat_text(Rat::int(0), p.sort).expect("0");
            let mut params: Vec<String> = (p.args.iter().enumerate())
                .map(|(i, sort)| format!("({} {})", arg(i + 1), sort.word()))
                .collect();
            params.push(format!("({PLACE} Int)"));
            // `|sum to k|` is the sum from -limit to k.
            let to = |k: i128| format!("|sum to {k}|");
            let mut body = to(limit);
            for k in (-limit..limit).rev() {
                body = format!("(ite (<= {PLACE} {}) {} {body})", num(k), to(k));
            }
            body = format!("(ite (< {PLACE} {}) {zero} {body})", num(-limit));
            for k in (-limit..=limit).rev() {
                let step = p.template.replace(PLACE, &num(k));
                let value = match k == -limit {
                    true => step,
                    false => format!("(+ {} {step})", to(k - 1)),
                };
                body = format!("(let (({} {value})) {body})", to(k));
            }
            defined.push_str(&format!(
                "(define-fun {} ({}) {sort} {body})\n",
                p.name,
                params.join(" ")
            ));
        }
        dropped.extend(self.facts.iter().map(|f| format!("(assert {f})")));
        let mut out = String::new();
        let mut placed = false;
        for line in script.lines() {
            if dropped.iter().any(|d| d == line) {
                if !placed {
                    out.push_str(&defined);
                    placed = true;
                }
                continue;
            }
            out.push_str(line);
            out.push('\n');
        }
        for (i, (k, t)) in self.points.iter().enumerate() {
            if !present[*k] {
                continue;
            }
            let point = match outer(t).is_empty() {
                true => point_name(i),
                false => t.clone(),
            };
            out.push_str(&format!(
                "(assert {})\n",
                for_every(format!(
                    "(and (<= (- {limit}) {point}) (<= {point} {limit}))"
                ))
            ));
        }
        out
    }

    /// The sum, for `round` from `lo` to `hi`, of `term`, a term of sort
    /// `sort` in `round`. `None` when it is not worked out.
    pub fn sum(
        &mut self,
        lo: &str,
        hi: &str,
        round: &str,
        term: &str,
        sort: Sort,
    ) -> Option<String> {
        let (lo, hi) = (&simplest(lo), &simplest(hi));
        // Each item removed doubles the term, so one that is long is not
        // worked out: nothing is known of its sum.
        let longest = match self.quick {
            true => LONGEST_QUICK,
            false => LONGEST_SUMMED,
        };
        if term.len() > longest {
            return None;
        }
        // Over a few numbers that are known, one after another (`sumRange_last`).
        if let (Some(first), Some(last)) = (crate::literal(lo), crate::literal(hi))
            && last.saturating_sub(first) < MOST_WRITTEN
            && term.len() < LONGEST_WRITTEN
        {
            let all: Vec<String> = (first..=last)
                .map(|i| {
                    term.replace(
                        round,
                        &rat_text(Rat::int(i.into()), Sort::Int).expect("a number"),
                    )
                })
                .collect();
            return Some(sum_text(all, sort));
        }
        if lo == "0"
            && let Some(sum) = self.joined(hi, round, term, sort)
        {
            return Some(sum);
        }
        if lo == "0"
            && let Some(sum) = self.over_rounds(hi, round, term, sort)
        {
            return Some(sum);
        }
        if let Some(sum) = self.once((lo, hi), round, term, sort) {
            return Some(sum);
        }
        // An item removed: the sum of the list before, less what it had.
        if term.contains(&format!("(< {round} ")) {
            let read = simple_places(term, round);
            let read = folded(&parse(&read)?);
            // Its conditions are found in the end too, so that is read alike.
            let hi = &moved(&parse(hi)?, 0);
            if let Some((of, more, gone)) = without_one(&read, lo, hi, round, sort) {
                let of = print(&of);
                let whole = self.sum(lo, &more, round, &of, sort)?;
                // The end does not say whether the item is gone: the sum of
                // the list before may end one round later, so what one round
                // adds is stated there too.
                if more == *hi {
                    self.sum(lo, &moved(&parse(hi)?, 1), round, &of, sort)?;
                }
                return Some(format!("(- {whole} {gone})"));
            }
            // One appended or changed after it.
            if let Some(sum) = self.changed_since(lo, hi, round, &read, sort) {
                return Some(sum);
            }
            // Several of them under one condition: the sum of each side.
            let mut asked = Vec::new();
            fixed_tests(&read, round, &mut asked);
            if let Some(c) = asked.first().filter(|_| asked.len() <= MOST_ASKED) {
                let mut side = |value: bool| {
                    let end = moved(&given(&parse(hi)?, c, value), 0);
                    self.sum(lo, &end, round, &print(&given(&read, c, value)), sort)
                };
                let (yes, no) = (side(true)?, side(false)?);
                return Some(format!("(ite {} {yes} {no})", print(c)));
            }
        }
        // A range that ends (or starts) one way or another, as a list that
        // an `if` may have appended to: the sum of each, so that each is
        // a range of its own (with its own steps).
        for (end, at_hi) in [(hi, true), (lo, false)] {
            if let Some(S::List(items)) = parse(end)
                && let [S::Atom(ite), c, a, b] = items.as_slice()
                && ite == "ite"
            {
                let (c, a, b) = (print(c), print(a), print(b));
                // In each, the term with what the condition is there.
                let known = |value: bool| {
                    let mut t = term.replace(&c, &value.to_string());
                    let turned = c
                        .strip_prefix("(ite ")
                        .and_then(|r| r.strip_suffix(" false true)"));
                    let not = c.strip_prefix("(not ").and_then(|r| r.strip_suffix(')'));
                    if let Some(inner) = not.or(turned) {
                        t = t.replace(inner, &(!value).to_string());
                    }
                    match parse(&t) {
                        Some(s) if t != term => print(&folded(&s)),
                        _ => t,
                    }
                };
                let (yes, no) = (known(true), known(false));
                let (one, other) = match at_hi {
                    true => (
                        self.sum(lo, &a, round, &yes, sort)?,
                        self.sum(lo, &b, round, &no, sort)?,
                    ),
                    false => (
                        self.sum(&a, hi, round, &yes, sort)?,
                        self.sum(&b, hi, round, &no, sort)?,
                    ),
                };
                return Some(format!("(ite {c} {one} {other})"));
            }
        }
        // A term that reads whether the round is the last (the item an
        // `append` put at the end): the rounds before it, where it is not,
        // and the last round on its own.
        let last = format!("(= {round} {hi})");
        let term = &simple_places(term, round);
        if term.contains(&last) {
            let zero = rat_text(Rat::int(0), sort).expect("0");
            let before_last =
                self.sum(lo, &before(hi), round, &term.replace(&last, "false"), sort)?;
            let at_last = term.replace(&last, "true").replace(round, hi);
            let at_last = print(&folded(&parse(&at_last)?));
            return Some(format!(
                "(+ {before_last} (ite (<= {lo} {hi}) {at_last} {zero}))"
            ));
        }
        // A term that reads only a place some way from the round.
        if let Some((place, away)) = one_place(&parse(term)?, round) {
            let (first, last) = away.range(lo, hi);
            let moved = term.replace(&print(&place), round);
            let sum = self.sum(&first, &last, round, &moved, sort)?;
            // As it was written too: another over the same rounds may read more.
            self.whole((lo, hi), round, term, sort, &sum);
            return Some(sum);
        }
        // What has too many parts is one: the sum of the same term is the same
        // however often it is read.
        let read = parse(term)?;
        let poly = norm(&read, round, &mut { MAX_LIFTS })
            .unwrap_or_else(|| Poly::atom(Atom::Term(print(&read))));
        let mut parts = Vec::new();
        for (mono, coef) in &poly.0 {
            let (free, bound): (Vec<Atom>, Vec<Atom>) = mono.iter().cloned().partition(|a| {
                let text = match a {
                    Atom::Term(t) | Atom::Ind(t) => t,
                };
                !text.contains(round)
            });
            let (within, summed) =
                self.monomial(lo.to_string(), hi.to_string(), round, bound, sort)?;
            if within == "false" {
                continue;
            }
            let zero = rat_text(Rat::int(0), sort).expect("0");
            let mut factors = Vec::new();
            if *coef != Rat::int(1) {
                factors.push(rat_text(*coef, sort)?);
            }
            // A condition is an `if` around the sum, not a product, where it
            // is on the position of an outer reading "for every position", or
            // would be multiplied by something that is not a number: so what
            // is linear in each case stays so.
            let one = rat_text(Rat::int(1), sort).expect("1");
            let apart = free.iter().any(|a| matches!(a, Atom::Term(_)))
                && (summed == one || free.iter().any(|a| matches!(a, Atom::Ind(_))));
            let (mut conds, free): (Vec<Atom>, Vec<Atom>) = free
                .into_iter()
                .partition(|a| matches!(a, Atom::Ind(c) if apart || !outer(c).is_empty()));
            factors.extend(free.iter().map(|a| atom_text(a, sort)));
            match apart {
                _ if within == "true" => factors.push(summed),
                true => {
                    conds.push(Atom::Ind(within));
                    if summed != one {
                        factors.push(summed);
                    }
                }
                false => factors.push(format!("(ite {within} {summed} {zero})")),
            }
            let product = match factors.len() {
                1 => factors.pop().expect("one"),
                _ => format!("(* {})", factors.join(" ")),
            };
            let conds: Vec<&str> = conds
                .iter()
                .map(|a| match a {
                    Atom::Ind(c) | Atom::Term(c) => c.as_str(),
                })
                .collect();
            parts.push(match conds.as_slice() {
                [] => product,
                [c] => format!("(ite {c} {product} {zero})"),
                _ => format!("(ite (and {}) {product} {zero})", conds.join(" ")),
            });
        }
        let sum = sum_text(parts, sort);
        self.whole((lo, hi), round, term, sort, &sum);
        self.exchange((lo, hi), round, term, sort, &sum);
        Some(sum)
    }

    /// The sum of a term with a removal in it that is not the last change:
    /// the place changed after it (`[round = k]`) has another term
    /// (`sumRange_change`), and the last round, of an item appended after it, is
    /// one of its own. `None` where there is no such place.
    fn changed_since(
        &mut self,
        lo: &str,
        hi: &str,
        round: &str,
        term: &S,
        sort: Sort,
    ) -> Option<String> {
        let mut tests = Vec::new();
        splits(term, round, &mut tests);
        let (test, k) = tests.iter().find(|(test, _)| test_op(test) == "=")?;
        let (there, other) = (given(term, test, true), given(term, test, false));
        let at = |t: &S| parse(&print(t).replace(round, k)).map(|t| print(&folded(&t)));
        let zero = rat_text(Rat::int(0), sort).expect("0");
        let there = at(&there)?;
        if parse(k).is_some_and(|k| moved(&k, 0) == hi) {
            let rest = self.sum(lo, &before(hi), round, &print(&other), sort)?;
            return Some(format!("(+ {rest} (ite (<= {lo} {hi}) {there} {zero}))"));
        }
        let more = format!(
            "(ite (and (<= {lo} {k}) (<= {k} {hi})) (- {there} {}) {zero})",
            at(&other)?
        );
        let rest = self.sum(lo, hi, round, &print(&other), sort)?;
        Some(sum_text(vec![rest, more], sort))
    }

    /// The sum, for `round` from `lo` to `hi`, of a product of atoms that
    /// read the round: when it is not 0, and what it is then.
    fn monomial(
        &mut self,
        mut lo: String,
        mut hi: String,
        round: &str,
        mut atoms: Vec<Atom>,
        sort: Sort,
    ) -> Option<(String, String)> {
        let zero = rat_text(Rat::int(0), sort).expect("0");
        // [round = k] keeps the round k.
        if let Some(i) = atoms.iter().position(|a| point(a, round).is_some()) {
            let k = point(&atoms[i], round).expect("a point");
            // A point past the range where the sum is read: no round.
            let known = below(&hi, &k, &self.known) || below(&k, &lo, &self.known);
            self.leaned |= known && !(below(&hi, &k, &[]) || below(&k, &lo, &[]));
            if known {
                return Some(("false".to_string(), zero));
            }
            atoms.remove(i);
            let rest: Vec<Atom> = atoms
                .iter()
                .map(|a| match a {
                    Atom::Term(t) => Atom::Term(replace_token(t, round, &k)),
                    Atom::Ind(c) => Atom::Ind(replace_token(c, round, &k)),
                })
                .collect();
            let within = format!("(and (<= {lo} {k}) (<= {k} {hi}))");
            return Some((within, product(&rest, sort)));
        }
        // [round < k] and the like narrow the range.
        let mut i = 0;
        while i < atoms.len() {
            match bound(&atoms[i], round) {
                Some(Bound::AtMost(k)) => {
                    hi = format!("(ite (<= {hi} {k}) {hi} {k})");
                    atoms.remove(i);
                }
                Some(Bound::AtLeast(k)) => {
                    lo = format!("(ite (>= {lo} {k}) {lo} {k})");
                    atoms.remove(i);
                }
                None => i += 1,
            }
        }
        for atom in &mut atoms {
            if let Atom::Ind(c) = atom {
                *c = exchanged::round_first(std::mem::take(c), round);
            }
        }
        let text = product(&atoms, sort);
        if simplest(&lo) == "0"
            && let Some(sum) = self.over_rounds(&simplest(&hi), round, &text, sort)
        {
            return Some(("true".to_string(), sum));
        }
        self.a_part(round, &text, sort);
        // A monomial that alone reads only a place some way from the round.
        if let Some((place, away)) = one_place(&parse(&text)?, round) {
            let place = print(&place);
            let moved: Vec<Atom> = atoms
                .iter()
                .map(|a| match a {
                    Atom::Term(t) => Atom::Term(t.replace(&place, round)),
                    Atom::Ind(c) => Atom::Ind(c.replace(&place, round)),
                })
                .collect();
            let (lo, hi) = away.range(&lo, &hi);
            return self.monomial(lo, hi, round, moved, sort);
        }
        let rounds = format!("(+ (- {hi} {lo}) 1)");
        if atoms.is_empty() {
            let count = match sort {
                Sort::Int => rounds,
                Sort::Real => format!("(to_real {rounds})"),
            };
            return Some((format!("(<= {lo} {hi})"), count));
        }
        let indicators = atoms.iter().all(|a| matches!(a, Atom::Ind(_)));
        // What the monomial reads apart from the round (a position of an
        // outer reading "for every position", a parameter) is an argument
        // of its `P` (SPEC.md §7.46.6): so the same monomial read for
        // another position or value is the same `P`.
        let mut told = Vec::new();
        let kind = |s: &S| self.kind(s);
        let of = parse(&text)?;
        let abstracted = abstracted(&of, round, &kind, &mut Vec::new(), &mut told);
        let template = print(&abstracted).replace(round, PLACE);
        let (args, sorts): (Vec<String>, Vec<Sort>) = told.into_iter().unzip();
        let k = self.prefix(template, sort, sorts);
        let top = self.at(k, &args, &hi);
        let bottom = self.at(k, &args, &before(&lo));
        let within = format!("(<= {lo} {hi})");
        let sum = format!("(ite {within} (- {top} {bottom}) {zero})");
        // Of 0s and 1s (proved for the integers): between 0 and the
        // number of rounds; and 0 unless some round's is 1. The second
        // only where it reads no outer position: its round would be a
        // function of that position, which matching instantiates again
        // with itself.
        if indicators && sort == Sort::Int {
            let fact = for_every(format!(
                "(and (<= {zero} {sum}) (<= {sum} (ite (<= {lo} {hi}) {rounds} {zero})))"
            ));
            if !self.facts.contains(&fact) {
                self.facts.push(fact);
            }
            // At least 1 when some round of the range is 1 (`steps_point`):
            // so an item is counted by a count of the items equal to it.
            // Instantiated only for a sum that is read and a round whose
            // term the formula names already: no new sums are made.
            let w = "|sum round|";
            let conds: Vec<String> = atoms
                .iter()
                .map(|a| match a {
                    Atom::Ind(c) => c.replace(round, w),
                    Atom::Term(_) => unreachable!("only indicators"),
                })
                .collect();
            if let Some(handle) = conds.iter().find_map(|c| handle(c, w)) {
                let body = format!(
                    "(=> (and (<= {lo} {w}) (<= {w} {hi}) {}) (<= 1 (- {top} {bottom})))",
                    conds.join(" ")
                );
                // A solver matches on no `if`: an end that is one of two is
                // matched by the constant for it ([`Sums::script`]).
                let end = (self.points.iter()).position(|(j, t)| *j == k && *t == hi);
                let read = match end {
                    Some(i) if hi.contains("(ite ") && outer(&hi).is_empty() => {
                        top.replace(&hi, &point_name(i))
                    }
                    _ => top.clone(),
                };
                if let Some(fact) = for_every_with(body, w, &[read, handle.clone()])
                    && !self.facts.contains(&fact)
                {
                    self.facts.push(fact);
                }
            }
            let said = self.two((k, &args), (&lo, &hi), &conds);
            // Else the first round that is 1, for one outer position: stated
            // only where a rule reads that position (`Sums::firsts`), so it
            // is not stated again for the round it names.
            let free = outer(&format!("{} {lo} {hi}", args.join(" ")));
            if !said && let [v] = free.as_slice() {
                let p = &self.prefixes[k].name;
                let name = format!("|first {}|", self.firsts.len() + 1);
                let f = format!("({name} {v})");
                let at_f = match args.is_empty() {
                    true => format!("({p} {})", before(&f)),
                    false => format!("({p} {} {})", args.join(" "), before(&f)),
                };
                let fact = format!(
                    "(=> (<= 1 (- {top} {bottom})) (and (<= {lo} {f}) (<= {f} {hi}) {} (= {at_f} \
                     {bottom})))",
                    conds
                        .iter()
                        .map(|c| c.replace(w, &f))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
                .replace(v.as_str(), "|sum all 1|");
                if !self
                    .firsts
                    .iter()
                    .any(|x| x.fact.replace(&x.name, "") == fact.replace(&name, ""))
                {
                    self.firsts.push(First {
                        name,
                        prefix: k,
                        fact,
                    });
                }
            }
            if free.is_empty() {
                let conds: Vec<String> = atoms
                    .iter()
                    .map(|a| match a {
                        Atom::Ind(c) => c.replace(round, w),
                        Atom::Term(_) => unreachable!("only indicators"),
                    })
                    .collect();
                // For every end `u` from `lo - 1` to `hi`: `P(u) = P(lo -
                // 1)`, or some round from `lo` to `u` is 1.
                let u = "|sum end|";
                let p = match args.is_empty() {
                    true => self.prefixes[k].name.clone(),
                    false => format!("{} {}", self.prefixes[k].name, args.join(" ")),
                };
                let below = before(&lo);
                let fact = format!(
                    "(forall (({u} Int)) (! (=> (and (<= {below} {u}) (<= {u} {hi})) (or (= ({p} \
                     {u}) ({p} {below})) (exists (({w} Int)) (and (<= {lo} {w}) (<= {w} \
                     {u}) {})))) :pattern (({p} {u}))))",
                    conds.join(" ")
                );
                if !self.facts.contains(&fact) {
                    self.facts.push(fact);
                }
            }
        }
        Some((within, format!("(- {top} {bottom})")))
    }
}

/// Whether `line` of a script states one of `facts`.
fn is_fact(line: &str, facts: &[String]) -> bool {
    let fact = line
        .strip_prefix("(assert ")
        .and_then(|l| l.strip_suffix(')'));
    fact.is_some_and(|fact| facts.iter().any(|f| f == fact))
}

impl Sums {
    /// Notes of the sum from `lo` to `hi` of the function `k` told `args`, whose rounds are 1
    /// where `conds` hold of `|sum round|`, which rounds those are. Whether it did.
    fn two(
        &mut self,
        (k, args): (usize, &[String]),
        (lo, hi): (&str, &str),
        conds: &[String],
    ) -> bool {
        let w = "|sum round|";
        let free = outer(&format!("{} {lo} {hi}", args.join(" ")));
        // The rounds are told of what the sum is told of, and of the positions its range reads.
        let told: Vec<(&str, &str)> = (args.iter().zip(&self.prefixes[k].args))
            .map(|(a, sort)| (a.as_str(), sort.word()))
            .collect();
        for position in outer(&format!("{lo} {hi}")) {
            if !args.contains(&position) {
                // A round would say another range, and so name others.
                return false;
            }
        }
        let names =
            ["one of two", "other of two"].map(|name| format!("|{name} {}|", self.twos.len() + 1));
        let applied = |name: &str| match told.is_empty() {
            true => name.to_string(),
            false => {
                let args: Vec<&str> = told.iter().map(|t| t.0).collect();
                format!("({name} {})", args.join(" "))
            }
        };
        let [one, other] = [applied(&names[0]), applied(&names[1])];
        let p = &self.prefixes[k].name;
        let at = |t: &str| match args.is_empty() {
            true => format!("({p} {t})"),
            false => format!("({p} {} {t})", args.join(" ")),
        };
        let (top, bottom) = (at(hi), at(&before(lo)));
        let holds = |round: &str| -> String {
            let all: Vec<String> = conds.iter().map(|c| c.replace(w, round)).collect();
            all.join(" ")
        };
        let pattern = |more: &[String]| -> Option<String> {
            let mut pattern = more.to_vec();
            let named =
                |v: &String, pattern: &[String]| pattern.iter().any(|p| p.contains(v.as_str()));
            if !free.iter().all(|v| named(v, &pattern)) {
                if top.contains("(ite ") {
                    for v in &free {
                        pattern.push(args.iter().find_map(|a| handle(a, v))?);
                    }
                } else {
                    pattern.push(top.clone());
                }
            }
            pattern
                .iter()
                .all(|p| !p.contains("(ite "))
                .then(|| pattern.join(" "))
        };
        let binders = |more: &[&str]| -> String {
            let all = free.iter().map(String::as_str).chain(more.iter().copied());
            all.map(|v| format!("({v} Int)"))
                .collect::<Vec<_>>()
                .join(" ")
        };
        let two = format!(
            "(and (=> (<= 1 (- {top} {bottom})) (and (<= {lo} {one}) (<= {one} {hi}) {} (= {} {bottom}))) \
             (=> (<= 2 (- {top} {bottom})) (and (< {one} {other}) (<= {other} {hi}) {} (= {} (+ {bottom} 1)))))",
            holds(&one),
            at(&before(&one)),
            holds(&other),
            at(&before(&other))
        );
        let two = match free.is_empty() {
            true => two,
            false => {
                let Some(pattern) = pattern(&[]) else {
                    return false;
                };
                format!("(forall ({}) (! {two} :pattern ({pattern})))", binders(&[]))
            }
        };
        let v = "|sum other round|";
        let Some(handle) = conds.iter().find_map(|c| handle(c, w)) else {
            return false;
        };
        let Some(read) = pattern(&[handle.clone(), handle.replace(w, v)]) else {
            return false;
        };
        let at_least = format!(
            "(forall ({}) (! (=> (and (<= {lo} {w}) (< {w} {v}) (<= {v} {hi}) {} {}) (<= 2 (- {top} {bottom}))) :pattern ({read})))",
            binders(&[w, v]),
            holds(w),
            holds(v)
        );
        let mut facts = vec![two, at_least];
        // What came before a round is part of the whole, and so is the round where it counts.
        if let Some(read) = pattern(std::slice::from_ref(&handle)) {
            let here = at(&before(w));
            facts.push(format!(
                "(forall ({}) (! (=> (and (<= {lo} {w}) (<= {w} {hi}) {}) (and (<= {bottom} {here}) (<= (+ {here} 1) {top}))) :pattern ({read})))",
                binders(&[w]), holds(w)
            ));
        }
        if let Some(read) = pattern(&[at(w)]) {
            facts.push(format!(
                "(forall ({}) (! (=> (and (<= {} {w}) (<= {w} {hi})) (and (<= {bottom} {here}) (<= {here} {top}))) :pattern ({read})))",
                binders(&[w]), before(lo), here = at(w)
            ));
        }
        // Named the same way wherever it is stated, so that it is stated once.
        for (i, v) in free.iter().enumerate() {
            for fact in &mut facts {
                *fact = fact.replace(v.as_str(), &format!("|sum all {}|", i + 1));
            }
        }
        if self.twos.iter().any(|two| two.facts[1] == facts[1]) {
            return true;
        }
        let takes: Vec<&str> = told.iter().map(|t| t.1).collect();
        self.twos.push(TwoRounds {
            prefix: k,
            names,
            takes: takes.join(" "),
            facts,
        });
        true
    }

    /// `script` with what its sums say of their rounds that count: of two rounds, or only of
    /// the first. `None` when that is nothing.
    pub fn with_counted(&self, script: &str) -> Option<String> {
        let two = self.with_two(script);
        let firsts = self.with_firsts(two.as_deref().unwrap_or(script));
        firsts.or(two)
    }

    /// [`Sums::with_two`], with only the facts nearest to the goal.
    pub fn with_near_two(&self, script: &str) -> Option<String> {
        let two = self.with_two(script)?;
        near::nearest(&two).or(Some(two))
    }

    /// `script` with what its sums of 0s and 1s say of two rounds. `None` when that is nothing.
    pub fn with_two(&self, script: &str) -> Option<String> {
        let there: HashSet<&str> = names_of(script).collect();
        // What only defines a sum does not read it.
        let read: HashSet<&str> = (script.lines())
            .filter(|line| !line.starts_with("(declare-") && !self.says(line))
            .flat_map(names_of)
            .collect();
        let mut said = String::new();
        let mut names = String::new();
        for two in &self.twos {
            if !read.contains(self.prefixes[two.prefix].name.as_str()) {
                continue;
            }
            let known = |fact: &String| {
                names_of(fact).all(|n| {
                    there.contains(n) || n.starts_with("|sum ") || two.names.iter().any(|t| t == n)
                })
            };
            if !two.facts.iter().all(known) {
                continue;
            }
            for name in &two.names {
                names.push_str(&format!("(declare-fun {name} ({}) Int)\n", two.takes));
            }
            for fact in &two.facts {
                said.push_str(&format!("(assert {fact})\n"));
            }
        }
        if said.is_empty() {
            return None;
        }
        let script: String = (script.lines())
            .filter(|line| !is_fact(line, &self.downwards))
            .flat_map(|line| [line, "\n"])
            .collect();
        let start = script.trim_end().rfind("\n(assert (not ")? + 1;
        Some(format!(
            "{names}{}{said}{}",
            &script[..start],
            &script[start..]
        ))
    }
}

/// Where the one place is that a term reads, seen from the round.
enum Away {
    /// This much after it.
    After(String),
    /// This much before it.
    Before(String),
    /// As much before this as the round is after 0.
    Back(String),
}

impl Away {
    /// The places the rounds from `lo` to `hi` read (`sumRange_move`,
    /// `sumRange_back`).
    fn range(&self, lo: &str, hi: &str) -> (String, String) {
        let less = |a: &str, b: &str| {
            let linear = |t: &str| parse(&simplest(t)).as_ref().and_then(linear);
            match (linear(a), linear(b)) {
                (Some((x, i)), Some((y, j))) if x == y => rendered("", i - j),
                (Some((x, i)), Some((y, j))) if y.is_empty() => rendered(&x, i - j),
                _ => format!("(- {a} {b})"),
            }
        };
        let more = |a: &str, k: &str| simplest(&format!("(+ {a} {k})"));
        match self {
            Away::After(k) => (more(lo, k), more(hi, k)),
            Away::Before(k) => (less(lo, k), less(hi, k)),
            Away::Back(k) => (less(k, hi), less(k, lo)),
        }
    }
}

/// The one place `s` reads, when that is some way from the round
/// (`(+ round 1)`, `(- count round)`), and how far.
fn one_place(s: &S, round: &str) -> Option<(S, Away)> {
    // Inside what binds a name, how far may read that name: only a number does not.
    fn places<'s>(s: &'s S, round: &str, inside: bool, out: &mut Vec<&'s S>) {
        let here = |s: &S| matches!(s, S::Atom(a) if a == round);
        let S::List(items) = s else {
            if here(s) {
                out.push(s);
            }
            return;
        };
        let far = |s: &S| match inside {
            true => matches!(s, S::Atom(a) if numeral(a).is_some()),
            false => !print(s).contains(round),
        };
        match items.as_slice() {
            [S::Atom(op), x, y]
                if (op == "+" || op == "-") && (here(x) && far(y) || here(y) && far(x)) =>
            {
                out.push(s);
            }
            [S::Atom(head), ..] => {
                let inside = inside || binds(head);
                items.iter().for_each(|i| places(i, round, inside, out));
            }
            _ => items.iter().for_each(|i| places(i, round, inside, out)),
        }
    }
    let mut out = Vec::new();
    places(s, round, false, &mut out);
    let one = *out.first()?;
    if out.iter().any(|place| *place != one) {
        return None;
    }
    let S::List(items) = one else { return None };
    let [S::Atom(op), x, y] = items.as_slice() else {
        return None;
    };
    let after = matches!(x, S::Atom(a) if a == round);
    let away = match (op.as_str(), after) {
        ("+", true) => Away::After(print(y)),
        ("+", false) => Away::After(print(x)),
        (_, true) => Away::Before(print(y)),
        (_, false) => Away::Back(print(x)),
    };
    Some((one.clone(), away))
}

/// `k` when the atom is `[round = k]` with `k` not reading the round.
fn point(a: &Atom, round: &str) -> Option<String> {
    let Atom::Ind(c) = a else { return None };
    let S::List(items) = parse(c)? else {
        return None;
    };
    match items.as_slice() {
        [S::Atom(eq), x, y] if eq == "=" => {
            let (x, y) = (print(x), print(y));
            match (x == round, y == round) {
                (true, false) if !y.contains(round) => Some(y),
                (false, true) if !x.contains(round) => Some(x),
                _ => None,
            }
        }
        _ => None,
    }
}

enum Bound {
    /// The round is at most this.
    AtMost(String),
    /// The round is at least this.
    AtLeast(String),
}

/// The atom `[round < k]`, `[k <= round]` and the like, with `k` not
/// reading the round, as a bound on the round.
fn bound(a: &Atom, round: &str) -> Option<Bound> {
    let Atom::Ind(c) = a else { return None };
    let S::List(items) = parse(c)? else {
        return None;
    };
    let [S::Atom(op), x, y] = items.as_slice() else {
        return None;
    };
    let (x, y) = (print(x), print(y));
    let (op, k) = match (x == round, y == round) {
        (true, false) if !y.contains(round) => (op.clone(), y),
        // k op round is round (op flipped) k.
        (false, true) if !x.contains(round) => {
            let flipped = match op.as_str() {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                _ => return None,
            };
            (flipped.to_string(), x)
        }
        _ => return None,
    };
    match op.as_str() {
        "<" => Some(Bound::AtMost(format!("(- {k} 1)"))),
        "<=" => Some(Bound::AtMost(k)),
        ">" => Some(Bound::AtLeast(format!("(+ {k} 1)"))),
        ">=" => Some(Bound::AtLeast(k)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_rounds_go_only_where_a_counterexample_names_a_position() {
        let mut sums = Sums::default();
        sums.prefixes.push(Prefix {
            name: "|sum 1|".to_string(),
            sort: Sort::Int,
            template: String::new(),
            args: vec![Sort::Int],
        });
        sums.firsts.push(First {
            name: "|first 1|".to_string(),
            prefix: 0,
            fact: "(F |sum all 1| (|first 1| |sum all 1|))".to_string(),
        });
        let read = "(assert (= (|sum 1| 0 0) 0))";
        // The goal is asserted not to hold: a rule "for every position"
        // in it (a `forall`, or an `exists` under one `not`) names one.
        assert_eq!(
            sums.firsts("(forall ((|each 3| Int)) (G |each 3|))", read),
            "(forall ((|each 3| Int)) (=> (and (F |each 3| (|first 1| |each 3|))) (G |each 3|)))"
        );
        assert_eq!(
            sums.firsts("(not (exists ((|each 3| Int)) (G |each 3|)))", read),
            "(not (exists ((|each 3| Int)) (and (and (F |each 3| (|first 1| |each 3|))) (G \
             |each 3|))))"
        );
        assert_eq!(
            sums.firsts(
                "(ite (exists ((|each 3| Int)) (G |each 3|)) false true)",
                read
            ),
            "(ite (exists ((|each 3| Int)) (and (and (F |each 3| (|first 1| |each 3|))) (G \
             |each 3|))) false true)"
        );
        // Where it holds for some position only, or the sum is not read,
        // or the binder is not a position: nothing.
        for goal in [
            "(exists ((|each 3| Int)) (G |each 3|))",
            "(not (forall ((|each 3| Int)) (G |each 3|)))",
            "(forall ((x Int)) (G x))",
            "(ite (forall ((|each 3| Int)) (G |each 3|)) 1 2)",
        ] {
            assert_eq!(sums.firsts(goal, read), goal);
        }
        let goal = "(forall ((|each 3| Int)) (G |each 3|))";
        assert_eq!(sums.firsts(goal, "(assert true)"), goal);
        assert!(
            sums.with_firsts(
                "(assert true)\n(assert (not (forall ((|each 3| Int)) (G |each 3|))))\n"
            )
            .is_none()
        );
        let script = format!("{read}\n(assert (not {goal}))\n");
        let more = sums.with_firsts(&script).expect("firsts");
        assert!(more.starts_with("(declare-fun |first 1| (Int) Int)\n"));
        assert!(more.ends_with("(assert (not (forall ((|each 3| Int)) (=> (and (F |each 3| (|first 1| |each 3|))) (G |each 3|)))))\n"));
    }

    #[test]
    fn a_range_end_is_below_only_where_the_guards_say_so() {
        // The same name: the numbers decide, off by one included.
        assert!(below("(- |x| 1)", "|x|", &[]));
        assert!(below("|x|", "(+ |x| 1)", &[]));
        assert!(!below("|x|", "|x|", &[]));
        assert!(!below("(+ |x| 1)", "|x|", &[]));
        assert!(below("3", "4", &[]));
        assert!(!below("4", "4", &[]));
        // Other names: only through a guard `x <= n + c`.
        let guard = ["(<= |x| (+ |n| 1))".to_string()];
        assert!(below("(- |x| 1)", "(+ |n| 1)", &guard));
        assert!(!below("|x|", "(+ |n| 1)", &guard));
        assert!(below("|x|", "(+ |n| 2)", &guard));
        let tight = ["(<= |x| |n|)".to_string()];
        assert!(below("|x|", "(+ |n| 1)", &tight));
        assert!(!below("|x|", "|n|", &tight));
        // Inside `and`; a guard on other names, a negated or an `or`
        // guard tells nothing.
        let both = ["(and (<= 1 |x|) (<= |x| |n|))".to_string()];
        assert!(below("|x|", "(+ |n| 1)", &both));
        assert!(!below("|x|", "(+ |m| 1)", &both));
        assert!(!below(
            "|x|",
            "(+ |n| 1)",
            &["(not (<= |x| |n|))".to_string()]
        ));
        assert!(!below(
            "|x|",
            "(+ |n| 1)",
            &["(or (<= |x| |n|) false)".to_string()]
        ));
        assert!(!below("|x|", "|y|", &[]));
    }

    #[test]
    fn rounds_of_position_loops_are_the_count() {
        let script =
            "(declare-const c Int)\n(assert (<= x (ite (<= 0 (- c 1)) (+ (- (- c 1) 0) 1) 0)))\n";
        assert_eq!(
            simple_rounds(script).as_deref(),
            Some("(declare-const c Int)\n(assert (<= x (ite (<= 0 c) c 0)))\n")
        );
        let from_one = "(assert (= r (ite (<= 1 n) (+ (- n 1) 1) 0)))";
        assert_eq!(
            simple_rounds(from_one).as_deref(),
            Some("(assert (= r (ite (<= 0 n) n 0)))\n")
        );
        // Not from a number: left as it is.
        assert_eq!(
            simple_rounds("(assert (= r (ite (<= a b) (+ (- b a) 1) 0)))"),
            None
        );
    }

    #[test]
    fn rounds_that_add_are_read() {
        assert_eq!(delta("(+ |acc| (f p))", "|acc|").as_deref(), Some("(f p)"));
        assert_eq!(
            delta("(ite (g p) (+ |acc| 1) |acc|)", "|acc|").as_deref(),
            Some("(ite (g p) 1 0)")
        );
        assert_eq!(
            delta("(- |acc| (f p))", "|acc|").as_deref(),
            Some("(- (f p))")
        );
        assert_eq!(delta("(* |acc| 2)", "|acc|"), None);
        assert_eq!(delta("(+ |acc| |acc|)", "|acc|"), None);
    }

    #[test]
    fn a_common_factor_comes_out() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let a = sums
            .sum(
                "1",
                "n",
                r,
                "(* (* (|p| |each 1|) f) (|q| |each 1|))",
                Sort::Int,
            )
            .unwrap();
        let b = sums
            .sum("1", "n", r, "(* (|p| |each 1|) (|q| |each 1|))", Sort::Int)
            .unwrap();
        assert_eq!(a, format!("(* f {b})"));
    }

    #[test]
    fn one_changed_position_is_kept_apart() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let s = sums
            .sum(
                "1",
                "n",
                r,
                "(ite (= |each 1| k) x (|p| |each 1|))",
                Sort::Int,
            )
            .unwrap();
        assert!(s.contains("(ite (and (<= 1 k) (<= k n)) (|p| k) 0)"), "{s}");
        assert!(s.contains("(ite (and (<= 1 k) (<= k n)) x 0)"), "{s}");
    }

    /// Proves `left = right` with the sums' facts.
    fn proved(sums: &Sums, decls: &str, left: &str, right: &str) -> bool {
        let mut script = decls.to_string();
        let goal = format!("(assert (not (= {left} {right})))\n");
        sums.script(&goal, "", &mut script);
        script.push_str(&goal);
        matches!(crate::solve_sums(&script, sums), crate::Answer::Proved(..))
    }

    const DECLS: &str = "(declare-fun |f| (Int) Int)\n(declare-const n Int)\n\
        (declare-const q Int)\n(declare-const x Int)\n(assert (>= n 0))\n";

    #[test]
    fn an_item_added_at_the_end_adds_its_term() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let before = sums.sum("1", "n", r, "(|f| |each 1|)", Sort::Int).unwrap();
        let after = sums
            .sum(
                "1",
                "(+ n 1)",
                r,
                "(ite (= |each 1| (+ n 1)) x (|f| |each 1|))",
                Sort::Int,
            )
            .unwrap();
        assert!(proved(&sums, DECLS, &after, &format!("(+ {before} x)")));
    }

    /// Regression: the places of a second and a third item appended were not
    /// read as the last ones of the range.
    #[test]
    fn items_added_one_after_another_add_their_terms() {
        let mut sums = Sums::default();
        let round = "|each 1|";
        let was = sums.sum("0", "(- n 1)", round, "(|f| |each 1|)", Sort::Int);
        let term = "(ite (= |each 1| (+ (+ n 1) 1)) x (ite (= |each 1| (+ n 1)) y \
                    (ite (= |each 1| n) z (|f| |each 1|))))";
        let hi = "(- (+ (+ (+ n 1) 1) 1) 1)";
        let now = sums.sum("0", hi, round, term, Sort::Int).expect("a sum");
        let added = format!("(+ {} (+ z (+ y x)))", was.expect("a sum"));
        let decls = format!("{DECLS}(declare-const y Int)\n(declare-const z Int)\n");
        assert!(proved(&sums, &decls, &now, &added));
    }

    #[test]
    fn an_item_removed_takes_its_term_away() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let before = sums.sum("1", "n", r, "(|f| |each 1|)", Sort::Int).unwrap();
        // What `ListRemoveAt` leaves at a position (SPEC.md §7.45.9).
        let item = "(ite (or (< |each 1| q) (not (and (<= 1 q) (<= q n)))) (|f| |each 1|) (|f| (+ |each 1| 1)))";
        let after = sums.sum("1", "(- n 1)", r, item, Sort::Int).unwrap();
        let decls = format!("{DECLS}(assert (and (<= 1 q) (<= q n)))\n");
        assert!(proved(
            &sums,
            &decls,
            &after,
            &format!("(- {before} (|f| q))")
        ));
        // Not the sum without the last item, in general.
        assert!(!proved(
            &sums,
            &decls,
            &after,
            &format!("(- {before} (|f| n))")
        ));
    }

    /// Regression: after two removals in a row nothing was known of the sum.
    #[test]
    fn items_removed_one_after_another_take_their_terms_away() {
        let round = "|each 1|";
        // What `ListRemoveAt` leaves of `n` items at a position.
        fn removed(item: &dyn Fn(&str) -> String, at: &str, n: &str, p: &str) -> String {
            let after = item(&format!("(+ {p} 1)"));
            let inside = format!("(and (<= 0 {at}) (< {at} {n}))");
            format!("(ite (or (< {p} {at}) (not {inside})) {} {after})", item(p))
        }
        // The terms: of two lists, multiplied, so that each item is read twice.
        let of = |f: &str, p: &str| format!("({f} {p})");
        let decls = format!(
            "{DECLS}(declare-fun |g| (Int) Int)\n(declare-const k Int)\n(declare-const y Int)\n\
             (assert (and (<= 0 q) (< q n) (<= 0 k) (< k (- n 1))))\n"
        );
        let two =
            |f: &str, p: &str| removed(&|p| removed(&|p| of(f, p), "q", "n", p), "k", "(- n 1)", p);
        let term = |f: &str, g: &str| format!("(* {f} {g})");
        let mut sums = Sums::default();
        let was = term(&of("|f|", round), &of("|g|", round));
        let was = sums.sum("0", "(- n 1)", round, &was, Sort::Int);
        let was = was.expect("a sum");
        let left = term(&two("|f|", round), &two("|g|", round));
        // The second one's place among the items there were.
        let second = "(ite (< k q) k (+ k 1))";
        let gone = |p: &str| term(&of("|f|", p), &of("|g|", p));
        let less = format!("(- {was} {} {})", gone("q"), gone(second));
        let now = sums.sum("0", "(- (- n 2) 1)", round, &left, Sort::Int);
        assert!(proved(&sums, &decls, &now.expect("a sum"), &less));
        // One changed after them has its new term.
        let changed = format!("(ite (= {round} 0) y {left})");
        let now = sums.sum("0", "(- (- n 2) 1)", round, &changed, Sort::Int);
        let now = now.expect("a sum");
        let first = term(&two("|f|", "0"), &two("|g|", "0"));
        let less = format!("(+ {less} (ite (< 2 n) (- y {first}) 0))");
        assert!(proved(&sums, &decls, &now, &less));
        assert!(!proved(&sums, &decls, &now, &format!("(+ {less} 1)")));
    }

    #[test]
    fn a_count_of_one_value_is_one_function_whatever_it_is_read_for() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let of_x = sums
            .sum("1", "n", r, "(ite (= (|f| |each 1|) x) 1 0)", Sort::Int)
            .unwrap();
        let of_q = sums
            .sum(
                "1",
                "n",
                r,
                "(ite (= (|f| |each 1|) (|f| q)) 1 0)",
                Sort::Int,
            )
            .unwrap();
        assert_eq!(sums.prefixes.len(), 1, "{:?}", sums.prefixes);
        let decls = format!("{DECLS}(assert (= x (|f| q)))\n");
        assert!(proved(&sums, &decls, &of_x, &of_q));
        assert!(!proved(&sums, DECLS, &of_x, &of_q));
    }

    #[test]
    fn a_count_read_for_every_position_is_stated_for_every_position() {
        let mut sums = Sums::default();
        // `|each 2|` is bound outside: the position of an outer `all`.
        let count = sums
            .sum(
                "1",
                "n",
                "|each 1|",
                "(ite (= (|f| |each 1|) (|f| |each 2|)) 1 0)",
                Sort::Int,
            )
            .unwrap();
        assert!(count.contains("|each 2|"), "{count}");
        assert!(
            sums.facts.iter().all(|f| !f.contains("|each 2|")),
            "{:?}",
            sums.facts
        );
        assert!(
            sums.facts
                .iter()
                .any(|f| f.starts_with("(forall ((|sum all 1| Int))"))
        );
        // Read again for another position: the same function.
        sums.sum(
            "1",
            "n",
            "|each 3|",
            "(ite (= (|f| |each 3|) (|f| |each 4|)) 1 0)",
            Sort::Int,
        )
        .unwrap();
        assert_eq!(sums.prefixes.len(), 1);
    }

    #[test]
    fn a_count_is_0_when_nothing_counts() {
        let mut sums = Sums::default();
        let count = sums
            .sum(
                "1",
                "n",
                "|each 1|",
                "(ite (= (|f| |each 1|) x) 1 0)",
                Sort::Int,
            )
            .unwrap();
        let none = "(assert (forall ((i Int)) (=> (and (<= 1 i) (<= i n)) (not (= (|f| i) x)))))\n";
        assert!(proved(&sums, &format!("{DECLS}{none}"), &count, "0"));
        assert!(!proved(&sums, DECLS, &count, "0"));
    }

    #[test]
    fn the_last_round_of_an_append_is_read_on_its_own() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let after = sums
            .sum(
                "1",
                "(+ n 1)",
                r,
                "(ite (= |each 1| (+ n 1)) x (|f| |each 1|))",
                Sort::Int,
            )
            .unwrap();
        // The rounds before the last are the sum up to `n` itself.
        assert!(after.contains("(|sum 1| n)"), "{after}");
    }

    #[test]
    fn an_item_is_counted_at_least_once_for_every_position() {
        let mut sums = Sums::default();
        // `|each 2|` is the position of an outer `all`.
        let count = sums
            .sum(
                "1",
                "n",
                "|each 1|",
                "(ite (= (|f| |each 1|) (|f| |each 2|)) 1 0)",
                Sort::Int,
            )
            .unwrap();
        let goal = format!(
            "(forall ((|each 2| Int)) (=> (and (<= 1 |each 2|) (<= |each 2| n)) (>= {count} 1)))"
        );
        assert!(proved(&sums, DECLS, &goal, "true"));
        // Not for a position past the end.
        let past = count.replace("|each 2|", "(+ n 1)");
        assert!(!proved(&sums, DECLS, &format!("(>= {past} 1)"), "true"));
    }

    #[test]
    fn a_count_is_at_most_the_number_of_rounds() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let count = sums
            .sum("1", "n", r, "(ite (> (|f| |each 1|) 10) 1 0)", Sort::Int)
            .unwrap();
        assert!(proved(
            &sums,
            DECLS,
            &format!("(and (<= 0 {count}) (<= {count} n))"),
            "true"
        ));
    }

    /// A list with an item for each of `count` rounds where `cond` holds.
    fn made(cond: &str) -> Made {
        Made {
            rank: Some("|rank 1|".to_string()),
            outer: Vec::new(),
            from: "0".to_string(),
            to: "(- |count(a)| 1)".to_string(),
            round: "|each 1|".to_string(),
            spot: None,
            size: format!("(ite {cond} 1 0)"),
            cond: Some(cond.to_string()),
            added: "|appended 1|".to_string(),
            name: "|appended 1|".to_string(),
            any_order: false,
        }
    }

    #[test]
    fn a_sum_over_what_rounds_appended_is_one_over_the_rounds() {
        let mut sums = Sums::default();
        sums.made(made("(< 5 (|a[]| |each 1|))"));
        // How many there are is how many rounds appended.
        assert!(matches!(sums.counted.as_slice(), [(name, _)] if name == "|appended 1|"));
        let theirs = sums.sum(
            "0",
            "(- |appended 1| 1)",
            "|each 9|",
            "(|a[]| (|rank 1| |each 9|))",
            Sort::Int,
        );
        let rounds = sums.sum(
            "0",
            "(- |count(a)| 1)",
            "|each 8|",
            "(ite (< 5 (|a[]| |each 8|)) (|a[]| |each 8|) 0)",
            Sort::Int,
        );
        assert_eq!(theirs, rounds);
        assert!(!rounds.expect("a sum").contains("rank"));
    }

    #[test]
    fn a_sum_over_what_rounds_appended_several_of_is_one_over_their_spots() {
        let mut sums = Sums::default();
        // A list of lists made one: a round appends each item of a row.
        sums.made(Made {
            spot: Some("|spot 1|".to_string()),
            size: "(|count(a[])| |each 1|)".to_string(),
            cond: None,
            ..made("true")
        });
        let item = "(|a[][]| (|rank 1| |each 9|) (|spot 1| |each 9|))";
        let theirs = sums.sum("0", "(- |appended 1| 1)", "|each 9|", item, Sort::Int);
        let row = sums.sum(
            "0",
            "(- (|count(a[])| |each 8|) 1)",
            "|each 7|",
            "(|a[][]| |each 8| |each 7|)",
            Sort::Int,
        );
        let rows = sums.sum(
            "0",
            "(- |count(a)| 1)",
            "|each 8|",
            &row.expect("a sum"),
            Sort::Int,
        );
        assert_eq!(theirs, rows);
        assert!(theirs.is_some_and(|sum| !sum.contains("rank") && !sum.contains("spot")));
    }

    #[test]
    fn what_a_count_is_more_than_another() {
        let more = |count: &str, k: &str| more_than(count, k);
        assert_eq!(more("n", "0").as_deref(), Some("n"));
        assert_eq!(more("n", "n").as_deref(), Some("0"));
        assert_eq!(more("(+ n 3)", "(+ n 1)").as_deref(), Some("2"));
        assert_eq!(more("(+ n m)", "n").as_deref(), Some("m"));
        assert_eq!(more("(+ n m)", "(+ m n)").as_deref(), Some("0"));
        for (count, k) in [("n", "m"), ("n", "(+ n m)"), ("(+ n 1)", "(+ n 3)")] {
            assert_eq!(more(count, k), None, "{count} {k}");
        }
    }

    #[test]
    fn a_sum_in_a_sum_is_named_for_each_position_around_it() {
        let whole = |sum: &str| Whole {
            lo: "0".to_string(),
            hi: "n".to_string(),
            term: "0".to_string(),
            sort: Sort::Int,
            sum: sum.to_string(),
            given: Vec::new(),
        };
        let (inner, all) = (whole("(- (|P| |each outer 1| n) 0)"), whole("(|Q| n)"));
        let script = "(assert (= (- (|P| a n) 0) (- (|P| (+ b 1) n) 0)))\n(assert (|Q| n))\n";
        let named = named_apart(&[&inner, &all], script).expect("sums");
        assert_eq!(
            named,
            "(declare-fun |the sum 0| (Int) Int)\n(declare-fun |the sum 1| () Int)\n(assert (= \
             (|the sum 0| a) (|the sum 0| (+ b 1))))\n(assert |the sum 1|)\n"
        );
        assert_eq!(named_apart(&[&all], "(assert true)\n"), None);
    }

    #[test]
    fn a_sum_that_reads_the_places_from_the_end_is_the_same_sum() {
        let mut sums = Sums::default();
        let last = "(- |count(a)| 1)";
        let back = "(|a[]| (- (- |count(a)| 1) |each 1|))";
        let there = sums.sum("0", last, "|each 1|", "(|a[]| |each 1|)", Sort::Int);
        assert_eq!(sums.sum("0", last, "|each 1|", back, Sort::Int), there);
    }

    #[test]
    fn sums_over_the_same_rounds_are_compared_before_anything_else_is_said_of_them() {
        let mut sums = Sums::default();
        let last = "(- |count(a)| 1)";
        let one = sums.sum("0", last, "|each 1|", "(|a[]| |each 1|)", Sort::Int);
        let two = sums.sum("0", last, "|each 1|", "(|b[]| |each 1|)", Sort::Int);
        let (one, two) = (one.expect("a sum"), two.expect("a sum"));
        let mut script = String::new();
        sums.script(&format!("{one} {two}"), "", &mut script);
        for name in ["|a[]|", "|b[]|"] {
            script = format!("(declare-fun {name} (Int) Int)\n{script}");
        }
        let script =
            format!("(declare-const |count(a)| Int)\n{script}(assert (not (<= {one} {two})))\n");
        let said = |more| {
            let with = sums.with_more(&script, more).expect("more");
            with.lines().filter(|line| line.contains(ROUND)).count()
        };
        let base = script.lines().filter(|line| line.contains(ROUND)).count();
        assert_eq!(said(More::Compared) - base, 1);
        // And each against 0.
        assert_eq!(said(More::All) - base, 3);
    }

    #[test]
    fn only_a_count_is_as_many_as_the_rounds_up_to_it() {
        let to = |end| crate::counted_to(end, &HashSet::from(["|both|".to_string()]));
        assert_eq!(to("(- |both| 1)").as_deref(), Some("|both|"));
        assert_eq!(to("(- |count(a)| 1)").as_deref(), Some("|count(a)|"));
        assert_eq!(to("(- |n| 1)"), None);
        assert_eq!(to("(- (- |count(a)| 2) 1)"), None);
    }

    #[test]
    fn a_sum_worked_out_by_what_is_known_is_compared_only_where_that_holds() {
        let mut sums = Sums::default();
        let term = "(+ (|a[]| |each 1|) (ite (= |each 1| |k|) 5 0))";
        sums.sum("0", "|n|", "|each 1|", term, Sort::Int);
        assert!(sums.wholes.iter().all(|whole| whole.given.is_empty()));
        sums.wholes.clear();
        sums.known = vec!["(<= (+ |n| 1) |k|)".to_string()];
        sums.sum("0", "|n|", "|each 1|", term, Sort::Int);
        let whole = (sums.wholes.iter()).find(|whole| whole.term.contains("|k|"));
        let zero = whole.expect("the sum").alone();
        assert!(zero.starts_with("(=> (and (<= (+ |n| 1) |k|)) "), "{zero}");
    }
}
