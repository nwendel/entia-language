//! Places read another way round (SPEC.md §7.46.19): what is so of the item at
//! `n - 1 - i` for every `i` of a range is so of the item at `p` for every `p` of the
//! range that `n - 1 - i` goes through. Said of the place itself, it is found where
//! that item is read.

use std::collections::BTreeMap;

use super::sums::{S, parse, print};

/// A sum of terms, each some whole number of times, and a number.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct Linear {
    of: BTreeMap<String, i128>,
    number: i128,
}

impl Linear {
    fn read(s: &S) -> Option<Self> {
        let alone = |s: &S| Linear {
            of: [(print(s), 1)].into(),
            number: 0,
        };
        let items = match s {
            S::Atom(a) => match a.parse::<i128>() {
                Ok(number) => {
                    return Some(Linear {
                        of: BTreeMap::new(),
                        number,
                    });
                }
                Err(_) if a.starts_with(|c: char| c.is_ascii_digit()) => return None,
                Err(_) => return Some(alone(s)),
            },
            S::List(items) => items,
        };
        let [S::Atom(op), parts @ ..] = items.as_slice() else {
            return Some(alone(s));
        };
        match (op.as_str(), parts) {
            ("-", [of]) => Linear::default().plus(&Self::read(of)?, -1),
            ("+" | "-", [first, rest @ ..]) => {
                let times = if op == "+" { 1 } else { -1 };
                (rest.iter()).try_fold(Self::read(first)?, |all, part| {
                    all.plus(&Self::read(part)?, times)
                })
            }
            _ => Some(alone(s)),
        }
    }

    fn plus(mut self, other: &Self, times: i128) -> Option<Self> {
        for (term, many) in &other.of {
            let now = self.of.entry(term.clone()).or_default();
            *now = now.checked_add(many.checked_mul(times)?)?;
        }
        self.of.retain(|_, many| *many != 0);
        self.number = self.number.checked_add(other.number.checked_mul(times)?)?;
        Some(self)
    }

    fn written(&self) -> String {
        let mut out: Option<String> = None;
        let (more, less): (Vec<_>, Vec<_>) = self.of.iter().partition(|(_, many)| **many > 0);
        for (term, many) in more.into_iter().chain(less) {
            let part = match many.unsigned_abs() {
                1 => term.clone(),
                many => format!("(* {many} {term})"),
            };
            out = Some(match (out, *many > 0) {
                (None, true) => part,
                (None, false) => format!("(- {part})"),
                (Some(all), true) => format!("(+ {all} {part})"),
                (Some(all), false) => format!("(- {all} {part})"),
            });
        }
        let number = self.number.unsigned_abs();
        match (out, self.number.signum()) {
            (Some(all), 0) => all,
            (Some(all), 1) => format!("(+ {all} {number})"),
            (Some(all), _) => format!("(- {all} {number})"),
            (None, -1) => format!("(- {number})"),
            (None, _) => number.to_string(),
        }
    }
}

/// What is said of the places that are read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Turned {
    pub(super) from: String,
    pub(super) to: String,
    pub(super) term: String,
    /// What reads the place `each`.
    pub(super) by: String,
}

/// `term`, which says something of every `each` from `lo` to `hi`, said of the one
/// place that it reads by `each`, with `each` for that place. `None` where it reads
/// `each` in more than one way, or as it is.
pub(super) fn turned(each: &str, lo: &str, hi: &str, term: &str) -> Option<Turned> {
    fn go(s: &S, each: &str, place: &mut Option<Linear>) -> Option<S> {
        if !print(s).contains(each) {
            return Some(s.clone());
        }
        if let Some(is) = Linear::read(s)
            && is.of.get(each).is_some_and(|many| many.abs() == 1)
            && is
                .of
                .keys()
                .all(|term| term == each || !term.contains(each))
        {
            return match place {
                Some(known) if *known != is => None,
                _ => {
                    *place = Some(is);
                    Some(S::Atom(each.to_string()))
                }
            };
        }
        let S::List(items) = s else { return None };
        // A number of times `each`, as in `2 * i`, is no such place.
        let items: Option<_> = items.iter().map(|item| go(item, each, place)).collect();
        Some(S::List(items?))
    }
    // Most are read as they are.
    if !["(- ", "(+ "].iter().any(|op| term.contains(op)) {
        return None;
    }
    let mut place = None;
    let said = go(&parse(term)?, each, &mut place)?;
    let place = place?;
    let turns = place.of[each] < 0;
    let mut apart = place;
    apart.of.remove(each);
    if !turns && apart == Linear::default() {
        return None;
    }
    // What the term itself names, `(forall ((x Int)) ..)`, is not there outside of it.
    let inside = |name: &str| term.contains(&format!("({name} Int)"));
    let names = apart.of.keys().flat_map(|t| super::names_in(t));
    if names.into_iter().any(inside) {
        return None;
    }
    let (lo, hi) = (Linear::read(&parse(lo)?)?, Linear::read(&parse(hi)?)?);
    let (from, to) = match turns {
        true => (apart.clone().plus(&hi, -1)?, apart.clone().plus(&lo, -1)?),
        false => (lo.plus(&apart, 1)?, hi.plus(&apart, 1)?),
    };
    let own = Linear::read(&S::Atom(each.to_string()))?;
    let by = match turns {
        true => apart.plus(&own, -1)?,
        false => own.plus(&apart, -1)?,
    };
    Some(Turned {
        from: from.written(),
        to: to.written(),
        term: print(&said),
        by: by.written(),
    })
}

/// `term`, which says something of every `each` from `lo` to `hi`, with that range: of the
/// places that it reads, where those are not `each` themselves.
pub(super) fn over(each: &str, lo: &str, hi: &str, term: &str) -> (String, String) {
    let range = |from: &str, to: &str| format!("(and (<= {from} {each}) (<= {each} {to}))");
    match turned(each, lo, hi, term) {
        Some(Turned { from, to, term, .. }) => (range(&from, &to), term),
        None => (range(lo, hi), term.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::{Turned, turned};

    #[test]
    fn a_place_that_is_read_another_way_round() {
        let is = |term: &str| turned("|each 1|", "0", "(- n 1)", term);
        let said = |from: &str, to: &str, by: &str| {
            Some(Turned {
                from: from.into(),
                to: to.into(),
                term: "(<= (xs |each 1|) b)".into(),
                by: by.into(),
            })
        };
        assert_eq!(
            is("(<= (xs (- (- n 1) |each 1|)) b)"),
            said("0", "(- n 1)", "(- (- n |each 1|) 1)")
        );
        assert_eq!(
            is("(<= (xs (+ |each 1| by)) b)"),
            said("by", "(- (+ by n) 1)", "(- |each 1| by)")
        );
        // As it is, in two ways, and not once for each place.
        assert_eq!(is("(<= (xs |each 1|) (+ b 1))"), None);
        assert_eq!(is("(<= (xs |each 1|) (xs (+ |each 1| 1)))"), None);
        assert_eq!(is("(<= (xs (* 2 |each 1|)) (+ b 1))"), None);
        // By a place that is only there inside.
        let inner = "(forall ((|each 2| Int)) (= (xs (+ |each 1| |each 2|)) 0))";
        assert_eq!(is(inner), None);
    }
}
