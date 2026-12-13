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
//! - what does not depend on `p` comes out of the sum (`sum_mul_left`,
//!   `sum_add`);
//! - `[p = k]` keeps the one round `k` (`sum_point`);
//! - `[p < k]`, `[p >= k]` and the like narrow the range (`sum_below`,
//!   `sum_from`);
//! - a monomial that reads only `p + 1` is the sum of the monomial over
//!   the range moved by one (`sum_shift`);
//! - any other monomial `m` is `P(hi) - P(lo - 1)` for a function `P`
//!   with `P(t) - P(t - 1) = m(t)` (`sum_prefix`, `prefix_step`): such a
//!   `P` exists for every `m`, so declaring it and stating that difference
//!   at the ends used adds no assumption. A sum of 0s and 1s is between 0
//!   and the number of rounds (`sum_indicator_bounds`).
//!
//! TRUSTED, as the rest of the translation (SPEC.md §7.19.4): that this
//! normal form is equal to the term, and the text it writes.

use std::collections::BTreeMap;

/// An s-expression of SMT-LIB text.
#[derive(Debug, Clone, PartialEq)]
enum S {
    Atom(String),
    List(Vec<S>),
}

fn parse(text: &str) -> Option<S> {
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

fn print(s: &S) -> String {
    match s {
        S::Atom(a) => a.clone(),
        S::List(items) => {
            let inner: Vec<String> = items.iter().map(print).collect();
            format!("({})", inner.join(" "))
        }
    }
}

/// The sort of the numbers summed.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Sort {
    Int,
    Real,
}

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

/// How many monomials a normal form may have before the sum is not
/// worked out (a product of many `if`s grows fast).
const MAX_TERMS: usize = 64;

fn norm(s: &S, round: &str) -> Option<Poly> {
    let p = norm_inner(s, round)?;
    (p.0.len() <= MAX_TERMS).then_some(p)
}

fn norm_inner(s: &S, round: &str) -> Option<Poly> {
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
    let arith = matches!(head, "+" | "-" | "*" | "/" | "ite");
    if !arith && let Some(lifted) = lift(s, round) {
        return norm(&lifted, round);
    }
    match (head, args.len()) {
        ("+", _) => {
            let mut out = Poly::default();
            for a in args {
                out = out.add(&norm(a, round)?)?;
            }
            Some(out)
        }
        ("-", 1) => norm(&args[0], round)?.scale(Rat::int(-1)),
        ("-", n) if n > 1 => {
            let mut out = norm(&args[0], round)?;
            for a in &args[1..] {
                out = out.add(&norm(a, round)?.scale(Rat::int(-1))?)?;
            }
            Some(out)
        }
        ("*", _) => {
            let mut out = Poly::constant(Rat::int(1));
            for a in args {
                out = out.mul(&norm(a, round)?)?;
            }
            Some(out)
        }
        // A division of reals by a number.
        ("/", 2) => match &args[1] {
            S::Atom(d) => match numeral(d) {
                Some(r) if !r.is_zero() => norm(&args[0], round)?.scale(Rat::new(r.1, r.0)?),
                _ => Some(Poly::atom(Atom::Term(print(s)))),
            },
            _ => Some(Poly::atom(Atom::Term(print(s)))),
        },
        // b + [c] * (a - b)
        ("ite", 3) => {
            let (a, b) = (norm(&args[1], round)?, norm(&args[2], round)?);
            let diff = a.add(&b.scale(Rat::int(-1))?)?;
            b.add(&indicator(&args[0], round)?.mul(&diff)?)
        }
        _ => Some(Poly::atom(Atom::Term(print(s)))),
    }
}

/// `t`, which reads the round, with its first `if` taken out of it:
/// `f(ite(c, a, b))` is `ite(c, f(a), f(b))`. `None` when there is none.
fn lift(t: &S, round: &str) -> Option<S> {
    fn find(t: &S) -> Option<S> {
        let S::List(items) = t else { return None };
        // Not out of a binder: its condition may read what it binds.
        if let Some(S::Atom(h)) = items.first()
            && matches!(h.as_str(), "forall" | "exists" | "let" | "lambda")
        {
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
    if !print(t).contains(round) {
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

/// `[c]` as a polynomial in the indicators of the conditions `c` is made
/// of.
fn indicator(c: &S, round: &str) -> Option<Poly> {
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
        return indicator(&lifted, round);
    }
    match head {
        // [ite(c, a, b)] = [b] + [c] * ([a] - [b])
        "ite" if args.len() == 3 => {
            let (a, b) = (indicator(&args[1], round)?, indicator(&args[2], round)?);
            let diff = a.add(&b.scale(Rat::int(-1))?)?;
            b.add(&indicator(&args[0], round)?.mul(&diff)?)
        }
        "not" if args.len() == 1 => not(indicator(&args[0], round)?),
        "and" => {
            let mut out = one();
            for a in args {
                out = out.mul(&indicator(a, round)?)?;
            }
            Some(out)
        }
        "or" => {
            let mut none = one();
            for a in args {
                none = none.mul(&not(indicator(a, round)?)?)?;
            }
            not(none)
        }
        "=>" if args.len() == 2 => {
            let (a, b) = (indicator(&args[0], round)?, indicator(&args[1], round)?);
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
                    ("+", 3) if items[1] == S::Atom(marker.to_string()) => {
                        let added = print(&items[2]);
                        (!added.contains(marker)).then(|| items[2].clone())
                    }
                    ("-", 3) if items[1] == S::Atom(marker.to_string()) => {
                        let taken = print(&items[2]);
                        (!taken.contains(marker))
                            .then(|| S::List(vec![S::Atom("-".to_string()), items[2].clone()]))
                    }
                    ("+", 3) if items[2] == S::Atom(marker.to_string()) => {
                        let added = print(&items[1]);
                        (!added.contains(marker)).then(|| items[1].clone())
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
    /// The monomial with `PLACE` where the position goes.
    template: String,
}

const PLACE: &str = "|sum position|";

/// How far from 0 the numbers of a model are kept when its sums are to be
/// written out (`Sums::small`).
const SMALL: i128 = 16;

/// The sums of a unit: the functions declared and the facts about them.
#[derive(Debug, Default, Clone)]
pub struct Sums {
    pub prefixes: Vec<Prefix>,
    /// Facts that hold of the functions `P` by how they are chosen (they
    /// assume nothing about the program).
    pub facts: Vec<String>,
    /// Every number a function `P` is applied to: the function and the
    /// term. A constant `|sum at k|` is that term in a model.
    pub points: Vec<(usize, String)>,
}

impl Sums {
    fn prefix(&mut self, template: String, sort: Sort) -> usize {
        if let Some(k) = self
            .prefixes
            .iter()
            .position(|p| p.template == template && p.sort == sort)
        {
            return k;
        }
        let name = format!("|sum {}|", self.prefixes.len() + 1);
        self.prefixes.push(Prefix {
            name,
            sort,
            template,
        });
        self.prefixes.len() - 1
    }

    /// `P(t)`, with the fact `P(t) - P(t - 1) = m(t)`.
    fn at(&mut self, k: usize, t: &str) -> String {
        let p = &self.prefixes[k];
        let here = format!("({} {t})", p.name);
        let below = format!("(- {t} 1)");
        let fact = format!(
            "(= (- {here} ({} {below})) {})",
            p.name,
            p.template.replace(PLACE, t)
        );
        if !self.facts.contains(&fact) {
            self.facts.push(fact);
            self.points.push((k, t.to_string()));
            self.points.push((k, below));
        }
        here
    }

    /// The declarations and facts of a script: the functions `P`, what
    /// holds of them, and a constant for every number one is applied to.
    pub fn script(&self, out: &mut String) {
        use std::fmt::Write as _;
        for p in &self.prefixes {
            let sort = match p.sort {
                Sort::Int => "Int",
                Sort::Real => "Real",
            };
            let _ = writeln!(out, "(declare-fun {} (Int) {sort})", p.name);
        }
        for fact in &self.facts {
            let _ = writeln!(out, "(assert {fact})");
        }
        for (i, (_, t)) in self.points.iter().enumerate() {
            let _ = writeln!(out, "(declare-const |sum at {i}| Int)");
            let _ = writeln!(out, "(assert (= |sum at {i}| {t}))");
        }
    }

    /// Assertions that keep every number a function `P` is applied to
    /// small, so that a model's sums can be written out.
    pub fn small(&self) -> String {
        let mut out = String::new();
        for i in 0..self.points.len() {
            out.push_str(&format!(
                "(assert (and (<= (- {SMALL}) |sum at {i}|) (<= |sum at {i}| {SMALL})))\n"
            ));
        }
        out
    }

    /// Whether a model is one of the program, as far as the sums go: for
    /// each function `P`, at the numbers it is applied to in the model, in
    /// order, the differences are the sums of its monomial between them.
    /// Then a `P` with every step its monomial agrees with the model (SPEC
    /// §7.46.4). `values` gives the model's value of a constant. The
    /// answer: `Ok(())` when they are, or the facts that say what the
    /// differences are (true of every `P` this module declares) to add
    /// before asking again; `Err(None)` when the numbers are too far apart
    /// to write the sums out.
    pub fn consistent(
        &self,
        values: &dyn Fn(&str) -> Option<i128>,
        known: &[String],
    ) -> Result<(), Option<Vec<String>>> {
        /// The most terms of a sum written out.
        const SPAN: i128 = 64;
        let mut facts = Vec::new();
        for (k, p) in self.prefixes.iter().enumerate() {
            let mut at: Vec<i128> = Vec::new();
            for (i, (of, _)) in self.points.iter().enumerate() {
                if *of == k {
                    at.push(values(&format!("|sum at {i}|")).ok_or(None)?);
                }
            }
            at.sort();
            at.dedup();
            for pair in at.windows(2) {
                let (a, b) = (pair[0], pair[1]);
                if b - a > SPAN {
                    return Err(None);
                }
                let num = |n: i128| match n < 0 {
                    true => format!("(- {})", n.unsigned_abs()),
                    false => n.to_string(),
                };
                let terms: Vec<String> = (a + 1..=b)
                    .map(|t| p.template.replace(PLACE, &num(t)))
                    .collect();
                let fact = format!(
                    "(= (- ({} {}) ({} {})) {})",
                    p.name,
                    num(b),
                    p.name,
                    num(a),
                    sum_text(terms, p.sort)
                );
                if !known.contains(&fact) {
                    facts.push(fact);
                }
            }
        }
        match facts.is_empty() {
            true => Ok(()),
            false => Err(Some(facts)),
        }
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
        let poly = norm(&parse(term)?, round)?;
        let mut parts = Vec::new();
        for (mono, coef) in &poly.0 {
            let (free, bound): (Vec<Atom>, Vec<Atom>) = mono.iter().cloned().partition(|a| {
                let text = match a {
                    Atom::Term(t) | Atom::Ind(t) => t,
                };
                !text.contains(round)
            });
            let summed = self.monomial(lo.to_string(), hi.to_string(), round, bound, sort)?;
            let mut factors = Vec::new();
            if *coef != Rat::int(1) {
                factors.push(rat_text(*coef, sort)?);
            }
            factors.extend(free.iter().map(|a| atom_text(a, sort)));
            factors.push(summed);
            parts.push(match factors.len() {
                1 => factors.pop().expect("one"),
                _ => format!("(* {})", factors.join(" ")),
            });
        }
        Some(sum_text(parts, sort))
    }

    /// The sum, for `round` from `lo` to `hi`, of a product of atoms that
    /// read the round.
    fn monomial(
        &mut self,
        mut lo: String,
        mut hi: String,
        round: &str,
        mut atoms: Vec<Atom>,
        sort: Sort,
    ) -> Option<String> {
        let zero = rat_text(Rat::int(0), sort).expect("0");
        // [round = k] keeps the round k.
        if let Some(i) = atoms.iter().position(|a| point(a, round).is_some()) {
            let k = point(&atoms[i], round).expect("a point");
            atoms.remove(i);
            let rest: Vec<Atom> = atoms
                .iter()
                .map(|a| match a {
                    Atom::Term(t) => Atom::Term(replace_token(t, round, &k)),
                    Atom::Ind(c) => Atom::Ind(replace_token(c, round, &k)),
                })
                .collect();
            return Some(format!(
                "(ite (and (<= {lo} {k}) (<= {k} {hi})) {} {zero})",
                product(&rest, sort)
            ));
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
        let text = product(&atoms, sort);
        // A monomial that reads only `round + 1`.
        let next = format!("(+ {round} 1)");
        if !atoms.is_empty() && text.contains(&next) && !text.replace(&next, "").contains(round) {
            let moved: Vec<Atom> = atoms
                .iter()
                .map(|a| match a {
                    Atom::Term(t) => Atom::Term(t.replace(&next, round)),
                    Atom::Ind(c) => Atom::Ind(c.replace(&next, round)),
                })
                .collect();
            return self.monomial(
                format!("(+ {lo} 1)"),
                format!("(+ {hi} 1)"),
                round,
                moved,
                sort,
            );
        }
        let rounds = format!("(+ (- {hi} {lo}) 1)");
        if atoms.is_empty() {
            let count = match sort {
                Sort::Int => rounds,
                Sort::Real => format!("(to_real {rounds})"),
            };
            return Some(format!("(ite (<= {lo} {hi}) {count} {zero})"));
        }
        let indicators = atoms.iter().all(|a| matches!(a, Atom::Ind(_)));
        let template = text.replace(round, PLACE);
        let k = self.prefix(template, sort);
        let top = self.at(k, &hi);
        let bottom = self.at(k, &format!("(- {lo} 1)"));
        let sum = format!("(ite (<= {lo} {hi}) (- {top} {bottom}) {zero})");
        // Of 0s and 1s (proved for the integers).
        if indicators && sort == Sort::Int {
            let rounds = match sort {
                Sort::Int => rounds,
                Sort::Real => format!("(to_real {rounds})"),
            };
            let fact =
                format!("(and (<= {zero} {sum}) (<= {sum} (ite (<= {lo} {hi}) {rounds} {zero})))");
            if !self.facts.contains(&fact) {
                self.facts.push(fact);
            }
        }
        Some(sum)
    }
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
        assert!(s.contains("(* x (ite (and (<= 1 k) (<= k n)) 1 0))"), "{s}");
    }

    /// Proves `left = right` with the sums' facts.
    fn proved(sums: &Sums, decls: &str, left: &str, right: &str) -> bool {
        let mut script = decls.to_string();
        sums.script(&mut script);
        script.push_str(&format!("(assert (not (= {left} {right})))\n"));
        matches!(crate::solve_sums(&script, sums), crate::Answer::Proved(_))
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

    #[test]
    fn an_item_removed_takes_its_term_away() {
        let mut sums = Sums::default();
        let r = "|each 1|";
        let before = sums.sum("1", "n", r, "(|f| |each 1|)", Sort::Int).unwrap();
        // What `ListRemoveAt` leaves at a position (SPEC.md §7.45.9).
        let item = "(ite (or (< |each 1| q) (< q 1) (> q n)) (|f| |each 1|) (|f| (+ |each 1| 1)))";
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
}
