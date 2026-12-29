//! What a script says of every position, or of some position, written for each one
//! where they are few: a model of that is found in few steps, or there is none
//! (SPEC.md §7.46.18).

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use super::sums::{S, joined, parse, print};
use super::{FACTS, names_of};

/// Of how many positions together something is said of each, at most.
const MOST_POSITIONS: usize = 64;

/// How much is written for each position in one script, at most: what is left then is
/// asked as it is.
const MOST_WRITTEN: usize = 100_000;

/// How the names begin of what counts a list, or what was appended to one.
const COUNTS: [&str; 2] = ["|count(", "|appended "];

/// `script` where every list has at most `most` items, and at most as many were appended
/// to one: a model of that is one of `script`. `None` where it counts none.
pub(super) fn short_lists(script: &str, most: i64) -> Option<String> {
    let declared = |line: &'_ str| line.starts_with("(declare-") || line.starts_with("(define-");
    let positions = Positions {
        short: Some((
            most,
            (script.lines())
                .filter(|line| declared(line))
                .filter_map(|line| names_of(line).next())
                .collect(),
        )),
        ..Positions::default()
    };
    // Also those that nothing says a position of.
    for line in script.lines() {
        if let Some(name) = line.strip_prefix("(declare-const ")
            && let Some(count) = name.strip_suffix(" Int)")
        {
            positions.counted(&S::Atom(count.to_string()));
        }
    }
    let mut out = String::new();
    for line in script.lines() {
        let of_language = FACTS.iter().any(|fact| fact.smt == line);
        let quantified = line.contains("(forall ") || line.contains("(exists ");
        let written = (line
            .strip_prefix("(assert ")
            .and_then(|fact| fact.strip_suffix(')')))
        .filter(|_| quantified && !of_language)
        .and_then(parse)
        .map(|fact| print(&positions.each(&fact)));
        let _ = match written {
            Some(fact) => writeln!(out, "(assert {fact})"),
            None => writeln!(out, "{line}"),
        };
    }
    let counts = positions.counts.borrow();
    for count in counts.iter() {
        let _ = writeln!(out, "(assert (and (<= 0 {count}) (<= {count} {most})))");
    }
    (!counts.is_empty()).then_some(out)
}

/// Writes what is said of a few positions of each of them.
#[derive(Default)]
pub(super) struct Positions<'s> {
    /// What a name that is worked out stands for.
    stands_for: HashMap<&'s str, S>,
    /// Between which numbers those are that were asked for.
    ranges: RefCell<HashMap<String, Option<(i64, i64)>>>,
    /// The most items a list has, and the names that are declared, where only short
    /// lists are looked at.
    short: Option<(i64, HashSet<&'s str>)>,
    /// How much was written for each position.
    written: Cell<usize>,
    /// What counts the lists that were taken to be short.
    counts: RefCell<BTreeSet<String>>,
}

impl<'s> Positions<'s> {
    /// Those of what reads names that are worked out, and stand for others.
    pub(super) fn of(stands_for: HashMap<&'s str, S>) -> Self {
        Positions {
            stands_for,
            ..Positions::default()
        }
    }

    /// `s` with what it says of a few positions said of each of them.
    pub(super) fn each(&self, s: &S) -> S {
        match self.written(s).unwrap_or_else(|| s.clone()) {
            S::List(parts) => S::List(parts.iter().map(|part| self.each(part)).collect()),
            atom => atom,
        }
    }

    /// `s`, where it says something of a few positions, or of one of them.
    fn written(&self, s: &S) -> Option<S> {
        let S::List(parts) = s else { return None };
        let [S::Atom(quantifier), S::List(bound), said] = parts.as_slice() else {
            return None;
        };
        let every = quantifier == "forall";
        if !every && quantifier != "exists" {
            return None;
        }
        // How to find the positions says nothing where they are written.
        let mut each = vec![match said {
            S::List(parts) if parts.first() == Some(&S::Atom("!".to_string())) => parts[1].clone(),
            said => said.clone(),
        }];
        for name in bound {
            let S::List(name) = name else { return None };
            let [S::Atom(name), _] = name.as_slice() else {
                return None;
            };
            let (mut from, mut to) = (None, None);
            self.read(name, said, every, &mut from, &mut to);
            let (from, to) = (from?, to?);
            // Those outside are said nothing of: what is said says so itself.
            let more = usize::try_from(to.checked_sub(from)?.checked_add(1)?.max(0)).ok()?;
            let count = more.saturating_mul(each.len());
            let long = each
                .first()
                .map_or(0, |said| print(said).len())
                .saturating_mul(count);
            if count > MOST_POSITIONS || self.written.get().saturating_add(long) > MOST_WRITTEN {
                return None;
            }
            self.written.set(self.written.get() + long);
            each = (each.iter())
                .flat_map(|said| (from..=to).map(|k| at_position(said, name, k)))
                .collect();
        }
        Some(joined(each, every))
    }

    /// Between which numbers `name` is where `s` says something of it: in what an
    /// implication asks, or else as all of `s` says.
    fn read(&self, name: &str, s: &S, asked: bool, from: &mut Option<i64>, to: &mut Option<i64>) {
        let S::List(parts) = s else { return };
        match parts.as_slice() {
            [S::Atom(op), said, ..] if op == "!" => self.read(name, said, asked, from, to),
            [S::Atom(op), first @ .., _] if op == "=>" && asked => {
                (first.iter()).for_each(|s| self.read(name, s, false, from, to));
            }
            [S::Atom(op), all @ ..] if op == "and" && !asked => {
                (all.iter()).for_each(|s| self.read(name, s, false, from, to));
            }
            [S::Atom(op), low, high] if op == "<=" && !asked => {
                let is_name = |s: &S| matches!(s, S::Atom(atom) if atom == name);
                if is_name(high) {
                    *from = self.range(low).map(|(least, _)| least).max(*from);
                } else if is_name(low) {
                    let most = self.range(high).map(|(_, most)| most);
                    *to = most.into_iter().chain(*to).min();
                }
            }
            _ => {}
        }
    }

    /// The most items of the list that `s` counts, where that is taken to be short.
    fn counted(&self, s: &S) -> Option<i64> {
        let (most, declared) = self.short.as_ref()?;
        let counts =
            |s: &S| matches!(s, S::Atom(atom) if COUNTS.iter().any(|c| atom.starts_with(c)));
        let is_count = match s {
            S::Atom(_) => counts(s),
            S::List(parts) => parts.first().is_some_and(counts),
        };
        let text = print(s);
        if !is_count || !names_of(&text).all(|name| declared.contains(name)) {
            return None;
        }
        self.counts.borrow_mut().insert(text);
        Some(*most)
    }

    /// Between which numbers `s` is, whatever its tests are, where that is written.
    fn range(&self, s: &S) -> Option<(i64, i64)> {
        if let Some(most) = self.counted(s) {
            return Some((0, most));
        }
        let parts = match s {
            S::Atom(atom) => {
                if let Ok(number) = atom.parse() {
                    return Some((number, number));
                }
                if let Some(range) = self.ranges.borrow().get(atom) {
                    return *range;
                }
                let range = self.range(self.stands_for.get(atom.as_str())?);
                self.ranges.borrow_mut().insert(atom.clone(), range);
                return range;
            }
            S::List(parts) => parts,
        };
        let less =
            |(a, b): (i64, i64), (c, d): (i64, i64)| Some((a.checked_sub(d)?, b.checked_sub(c)?));
        let (S::Atom(op), parts) = parts.split_first()? else {
            return None;
        };
        match (op.as_str(), parts) {
            ("ite", [_, then, otherwise]) => {
                let ((a, b), (c, d)) = (self.range(then)?, self.range(otherwise)?);
                Some((a.min(c), b.max(d)))
            }
            ("-", [one]) => less((0, 0), self.range(one)?),
            ("-", [first, rest @ ..]) => {
                (rest.iter()).try_fold(self.range(first)?, |sum, more| less(sum, self.range(more)?))
            }
            ("+", all) => all.iter().try_fold((0i64, 0i64), |(a, b), more| {
                let (c, d) = self.range(more)?;
                Some((a.checked_add(c)?, b.checked_add(d)?))
            }),
            _ => None,
        }
    }
}

/// `s` where the position `name` is `k`. One of the same name that `s` binds itself
/// is another.
fn at_position(s: &S, name: &str, k: i64) -> S {
    match s {
        S::Atom(atom) if atom == name => S::Atom(k.to_string()),
        S::Atom(_) => s.clone(),
        S::List(parts) => {
            if let [S::Atom(op), S::List(bound), ..] = parts.as_slice()
                && (op == "forall" || op == "exists")
                && (bound.iter())
                    .any(|one| matches!(one, S::List(one) if one.first() == Some(&S::Atom(name.to_string()))))
            {
                return s.clone();
            }
            S::List(
                parts
                    .iter()
                    .map(|part| at_position(part, name, k))
                    .collect(),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "(declare-const |count(a)| Int)\n(declare-fun |a[]| (Int) Int)\n";

    /// What `fact` says where every list has at most `most` items.
    fn of_short(fact: &str, most: i64) -> String {
        let script = format!("{LIST}(assert {fact})\n");
        let short = short_lists(&script, most).expect("it counts a list");
        let facts = short.lines().filter(|line| line.starts_with("(assert "));
        facts.map(|line| format!("{line}\n")).collect()
    }

    /// Whether what `fact` says of lists of at most `most` items is the same written out.
    fn alike(fact: &str, most: i64) {
        let short = of_short(fact, most);
        assert!(
            !short.contains("(forall") && !short.contains("(exists"),
            "{short}"
        );
        let written: Vec<&str> = (short.lines())
            .map(|line| line["(assert ".len()..].strip_suffix(')').expect("a line"))
            .collect();
        let limit = format!("(<= 0 |count(a)| {most})");
        let solver = z3::Solver::new();
        assert!(crate::load(
            &solver,
            format!(
                "{LIST}(assert (not (= (and {limit} {fact}) (and {}))))\n",
                written.join(" ")
            )
        ));
        assert_eq!(solver.check(), z3::SatResult::Unsat, "{fact}\n{short}");
    }

    #[test]
    fn what_is_said_of_every_position_is_the_same_said_of_each() {
        let within = "(and (<= 0 |p|) (<= |p| (- |count(a)| 1)))";
        let every = |said: &str| format!("(forall ((|p| Int)) (=> {within} {said}))");
        let some = |said: &str| format!("(exists ((|p| Int)) (and {within} {said}))");
        for most in 0..4 {
            alike(&every("(< 0 (|a[]| |p|))"), most);
            alike(&some("(< 0 (|a[]| |p|))"), most);
            alike(&format!("(not {})", some("(= (|a[]| |p|) 3)")), most);
            alike(
                &format!("(ite {} (< |count(a)| 2) true)", every("(= (|a[]| |p|) 3)")),
                most,
            );
        }
        // Found by a pattern, and of two positions, of which one is after the other.
        alike(
            &format!(
                "(forall ((|p| Int)) (! (=> {within} (< 0 (|a[]| |p|))) :pattern ((|a[]| |p|))))"
            ),
            3,
        );
        let two = "(and (<= 0 |p|) (<= |p| (- |count(a)| 1)) (<= 0 |q|) (<= |q| (- |count(a)| 1)))";
        let later = "(=> (< |p| |q|) (<= (|a[]| |p|) (|a[]| |q|)))";
        alike(
            &format!("(forall ((|p| Int) (|q| Int)) (=> {two} {later}))"),
            3,
        );
        // One in the other.
        let inner = "(forall ((|q| Int)) (=> (and (<= (+ |p| 1) |q|) (<= |q| (- |count(a)| 1))) (< (|a[]| |p|) (|a[]| |q|))))";
        let nested = every("(exists ((|q| Int)) (and (<= 0 |q|) (<= |q| 1) (= (|a[]| |p|) |q|)))");
        alike(&nested, 3);
        alike(&every(inner), 3);
        // One of the same name in the other.
        alike(
            &every(&format!(
                "(or {} (< 0 (|a[]| |p|)))",
                some("(= (|a[]| |p|) 7)")
            )),
            3,
        );
    }

    #[test]
    fn what_is_said_of_any_position_stays_as_it_is() {
        let any = "(forall ((|p| Int)) (< 0 (|a[]| |p|)))";
        assert!(of_short(any, 2).contains(any));
        let from = "(forall ((|p| Int)) (=> (<= 0 |p|) (< 0 (|a[]| |p|))))";
        assert!(of_short(from, 2).contains(from));
        let many = "(forall ((|p| Int)) (=> (and (<= 0 |p|) (<= |p| 5000)) (< 0 (|a[]| |p|))))";
        assert!(of_short(many, 2).contains(many));
    }

    #[test]
    fn a_script_without_lists_has_no_short_ones() {
        assert_eq!(
            short_lists("(declare-const |n| Int)\n(assert (< 0 |n|))\n", 2),
            None
        );
    }

    #[test]
    fn a_name_that_is_worked_out_has_the_range_of_what_it_stands_for() {
        let of = |term| HashMap::from([("|n|", parse(term).expect("a term"))]);
        let said = parse("(exists ((|p| Int)) (and (<= 0 |p|) (<= |p| |n|) (= |p| |x|)))");
        let each = |term| print(&Positions::of(of(term)).each(said.as_ref().expect("a term")));
        assert_eq!(each("(ite |t| 1 (- 3 2))").matches("|x|").count(), 2);
        assert_eq!(each("(ite |t| 1 (+ 1 1))").matches("|x|").count(), 3);
        assert!(each("(ite |t| 1 |y|)").contains("exists"));
    }
}
