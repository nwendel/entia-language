//! A sum in a sum, added up in the other order (SPEC.md §7.46.20): what each
//! round adds up over the places of a list is, for each place, what the rounds
//! add up there. `countBy` counts the items with a key for each first item with
//! it: for each item that is once, for the first item with its key.
//!
//! [Lean: `Entia.Sums.sumRange_swap`, `Entia.Sums.sumRange_first`.]

use super::*;

/// `s` with what is decided in it worked out.
fn decided(s: &S) -> S {
    plain(&folded(&plain(s)))
}

/// The number that a sum in a sum is while it is looked at which way it is read.
const PART: &str = "|sum part|";

/// Of how many of the conditions that are the same for every round it is looked at
/// whether they are asked of the rounds before.
const MOST_ALIKE: usize = 3;

/// What a round adds: `each` where all of `given` hold, and 0 elsewhere.
struct Where {
    given: Vec<S>,
    each: S,
}

fn is_zero(s: &S) -> bool {
    matches!(s, S::Atom(a) if numeral(a).is_some_and(Rat::is_zero))
}

fn is_one(s: &S) -> bool {
    matches!(s, S::Atom(a) if numeral(a) == Some(Rat::int(1)))
}

fn reads(s: &S, name: &str) -> bool {
    match s {
        S::Atom(a) => a == name,
        S::List(items) => items.iter().any(|i| reads(i, name)),
    }
}

fn put(s: &S, from: &S, to: &S) -> S {
    if s == from {
        return to.clone();
    }
    match s {
        S::Atom(_) => s.clone(),
        S::List(items) => S::List(items.iter().map(|i| put(i, from, to)).collect()),
    }
}

/// The other one of `true` and `false`.
fn is_not(s: &S) -> S {
    match s {
        S::Atom(a) if a == "true" || a == "false" => sure(a == "false"),
        _ => S::List(vec![word("not"), s.clone()]),
    }
}

/// `s` without what adds nothing.
fn plain(s: &S) -> S {
    let S::List(items) = s else { return s.clone() };
    let items: Vec<S> = items.iter().map(plain).collect();
    let less = |s: &S| match s {
        S::List(items) => match items.as_slice() {
            [S::Atom(op), one, of] if op == "*" && print(one) == "(- 1)" => Some(of.clone()),
            _ => None,
        },
        S::Atom(_) => None,
    };
    match items.as_slice() {
        [S::Atom(op), all @ ..] if op == "+" => {
            let mut left: Vec<S> = all.iter().filter(|s| !is_zero(s)).cloned().collect();
            // Added and taken away.
            while let Some((k, j)) = (left.iter().enumerate()).find_map(|(k, s)| {
                let of = less(s)?;
                Some((k, left.iter().position(|s| *s == of)?))
            }) {
                left.remove(k.max(j));
                left.remove(k.min(j));
            }
            match left.as_slice() {
                [] => S::Atom("0".to_string()),
                [one] => one.clone(),
                _ => S::List([&items[..1], &left[..]].concat()),
            }
        }
        [S::Atom(op), a, b] if op == "*" && is_one(a) => b.clone(),
        [S::Atom(op), a, b] if op == "*" && is_one(b) => a.clone(),
        [S::Atom(op), a, b] if op == "=" && a == b => sure(true),
        [S::Atom(op), a, b] if op == "=" && *a == is_not(b) => sure(false),
        _ => S::List(items),
    }
}

/// `s` with `PART` for `sum`, where `s` is so many times that, however many: in how
/// many and in what it is under, `sum` stays. `None` where `s` adds anything else.
fn times(s: &S, sum: &S) -> Option<S> {
    if s == sum {
        return Some(S::Atom(PART.to_string()));
    }
    let S::List(items) = s else { return None };
    let (op, parts) = items.split_first()?;
    let S::Atom(head) = op else { return None };
    let mut out = items.clone();
    let or_zero = |s: &S| match is_zero(s) {
        true => Some(s.clone()),
        false => times(s, sum),
    };
    match (head.as_str(), parts) {
        ("ite", [_, a, b]) if !(is_zero(a) && is_zero(b)) => {
            (out[2], out[3]) = (or_zero(a)?, or_zero(b)?);
        }
        ("*", _) => {
            let (k, part) =
                (parts.iter().enumerate()).find_map(|(k, part)| Some((k, times(part, sum)?)))?;
            out[k + 1] = part;
        }
        ("+" | "-", _) => {
            for (k, part) in parts.iter().enumerate() {
                out[k + 1] = times(part, sum)?;
            }
        }
        _ => return None,
    }
    Some(S::List(out))
}

/// What `c` says something that reads `round` is, which does not.
fn equal_to(c: &S, round: &str) -> Option<(S, S)> {
    let S::List(items) = c else { return None };
    let [S::Atom(op), a, b] = items.as_slice() else {
        return None;
    };
    match (op == "=", reads(a, round), reads(b, round)) {
        (true, true, false) => Some((a.clone(), b.clone())),
        (true, false, true) => Some((b.clone(), a.clone())),
        _ => None,
    }
}

/// `c`, an equality with what reads `round` first: the same is counted either way.
pub(super) fn round_first(c: String, round: &str) -> String {
    match parse(&c) {
        Some(S::List(items))
            if matches!(&items[..], [S::Atom(op), a, b]
                if op == "=" && !reads(a, round) && reads(b, round)) =>
        {
            print(&S::List(vec![
                items[0].clone(),
                items[2].clone(),
                items[1].clone(),
            ]))
        }
        _ => c,
    }
}

/// Whether it is a sum as it is written where it has rounds: what comes before that is
/// part of the sum and no test of a round.
fn is_sum(s: &S) -> bool {
    let of = |s: &S| match s {
        S::List(items) => match items.first() {
            Some(S::Atom(name)) if name.starts_with("|sum ") => Some(name.clone()),
            _ => None,
        },
        S::Atom(_) => None,
    };
    let S::List(items) = s else { return false };
    matches!(items.as_slice(), [S::Atom(op), a, b]
        if op == "-" && of(a).is_some() && of(a) == of(b))
}

/// The sums in `s`, each once, as they are written: 0 where there are no rounds.
fn sums_in(s: &S, out: &mut Vec<S>) {
    let S::List(items) = s else { return };
    if matches!(items.as_slice(), [S::Atom(op), _, a, b] if op == "ite" && is_zero(b) && is_sum(a))
        && !out.contains(s)
    {
        out.push(s.clone());
    }
    items.iter().for_each(|i| sums_in(i, out));
}

impl Where {
    fn of(s: &S) -> Where {
        let mut out = Where {
            given: Vec::new(),
            each: s.clone(),
        };
        while let S::List(items) = &out.each {
            match items.as_slice() {
                [S::Atom(op), c, a, b] if op == "ite" && is_zero(b) && !is_sum(a) => {
                    let c = c.clone();
                    out.each = a.clone();
                    out.holds(&c);
                }
                [S::Atom(op), all @ ..] if op == "*" => {
                    let parts: Vec<Where> = all.iter().map(Where::of).collect();
                    if parts.iter().all(|part| part.given.is_empty()) {
                        break;
                    }
                    let mut each = vec![S::Atom("*".to_string())];
                    for part in &parts {
                        part.given.iter().for_each(|c| out.holds(c));
                        each.push(part.each.clone());
                    }
                    out.each = S::List(each);
                }
                _ => break,
            }
        }
        out.each = plain(&out.each);
        out
    }

    fn holds(&mut self, c: &S) {
        match c {
            S::List(items) if matches!(&items[..], [S::Atom(op), ..] if op == "and") => {
                items[1..].iter().for_each(|c| self.holds(c));
            }
            _ if *c == S::Atom("true".to_string()) || self.given.contains(c) => {}
            _ => self.given.push(c.clone()),
        }
    }

    /// What is added up in it, each by itself.
    fn parts(&self) -> Vec<Where> {
        let of = match &self.each {
            S::List(items) if matches!(items.first(), Some(S::Atom(op)) if op == "+") => {
                &items[1..]
            }
            each => std::slice::from_ref(each),
        };
        let with = |part: &S| {
            let mut of = Where::of(part);
            self.given.iter().for_each(|c| of.holds(c));
            of
        };
        of.iter().map(with).collect()
    }

    /// [`Self::term`], as any other sum says that something is not so.
    fn as_told(given: &[S], each: &S, sort: Sort) -> String {
        let given: Vec<S> = (given.iter())
            .map(|c| match c {
                S::List(items) if items[0] == word("=") && items.last() == Some(&sure(false)) => {
                    S::List(vec![word("not"), items[1].clone()])
                }
                _ => c.clone(),
            })
            .collect();
        Where::term(&given, &print(each), sort)
    }

    fn term(given: &[S], each: &str, sort: Sort) -> String {
        let zero = rat_text(Rat::int(0), sort).expect("0");
        let all: Vec<String> = given.iter().map(print).collect();
        match all.as_slice() {
            [] => each.to_string(),
            [one] => format!("(ite {one} {each} {zero})"),
            _ => format!("(ite (and {}) {each} {zero})", all.join(" ")),
        }
    }
}

impl Sums {
    /// The sum, for `round` from `lo` to `hi`, of `term`, where of the rounds that would
    /// add something only the first does; of a sum over the same places in every round,
    /// where that is so for each place, added up over those places first.
    pub(super) fn once(
        &mut self,
        (lo, hi): (&str, &str),
        round: &str,
        term: &str,
        sort: Sort,
    ) -> Option<String> {
        if !term.contains("(|sum ") {
            return None;
        }
        // One round: what it adds.
        if lo == hi {
            let at = put(&parse(term)?, &S::Atom(round.to_string()), &parse(lo)?);
            return Some(print(&folded(&plain(&at))));
        }
        let there = Where::of(&plain(&folded(&parse(term)?)));
        there.given.iter().find(|c| none_before(c).is_some())?;
        self.once_each((lo, hi), round, &there, sort)
    }

    fn once_each(
        &mut self,
        (lo, hi): (&str, &str),
        round: &str,
        there: &Where,
        sort: Sort,
    ) -> Option<String> {
        let parts = there.parts();
        if parts.len() > 1 {
            let all: Option<Vec<String>> = (parts.iter())
                .map(|part| self.once_each((lo, hi), round, part, sort))
                .collect();
            return Some(sum_text(all?, sort));
        }
        if let Some(First {
            mut given,
            each,
            asked,
        }) = self.first_only((lo, hi), round, there)
        {
            given.push(self.is_one((lo, hi), round, &asked)?);
            return Some(Where::as_told(&given, &each, sort));
        }
        let term = Where::term(&there.given, &print(&there.each), sort);
        (self.inner(round, &term, sort).iter())
            .find_map(|inner| self.for_each_place(inner, (lo, hi), round, sort))
    }

    /// That one of the rounds from `lo` to `hi` keeps `asked`.
    fn is_one(&mut self, (lo, hi): (&str, &str), round: &str, asked: &[S]) -> Option<S> {
        let any = self.sum(
            lo,
            hi,
            round,
            &Where::term(asked, "1", Sort::Int),
            Sort::Int,
        )?;
        parse(&format!("(<= 1 {any})"))
    }

    /// States what `sum`, that of `term`, is in the other order, for a proof that is not
    /// found without.
    pub(super) fn exchange(
        &mut self,
        (lo, hi): (&str, &str),
        round: &str,
        term: &str,
        sort: Sort,
        sum: &str,
    ) {
        // Not of one that is itself read for each position around it: a sum of those is
        // looked at whole.
        if self.exchanging || !self.leans().is_empty() || !outer(sum).is_empty() {
            return;
        }
        if !term.contains("(|sum ") {
            return;
        }
        let Some(read) = parse(term) else { return };
        let there = Where::of(&plain(&folded(&read)));
        let mut swapped = false;
        self.exchanging = true;
        // It is so everywhere: not where the other order rests on what is known here.
        let leaned = std::mem::take(&mut self.leaned);
        let other: Option<Vec<String>> = (there.parts().iter())
            .map(|part| {
                let part = Where::term(&part.given, &print(&part.each), sort);
                let other = (self.inner(round, &part, sort).iter())
                    .find_map(|inner| self.in_other_order(inner, (lo, hi), round, sort));
                swapped |= other.is_some();
                other.or_else(|| self.sum(lo, hi, round, &part, sort))
            })
            .collect();
        self.exchanging = false;
        let rests = !self.leans().is_empty();
        self.leaned = leaned;
        let (Some(other), true, false) = (other, swapped, rests) else {
            return;
        };
        let fact = for_every(format!("(= {sum} {})", sum_text(other, sort)));
        for name in sum.split('|').skip(1).step_by(2) {
            let told = (format!("|{name}|"), fact.clone());
            if name.starts_with("sum ") && !self.counted.contains(&told) {
                self.counted.push(told);
            }
        }
    }

    /// What the rounds add of the sum `inner`, added up over its places first.
    fn in_other_order(
        &mut self,
        inner: &Inner,
        (lo, hi): (&str, &str),
        round: &str,
        sort: Sort,
    ) -> Option<String> {
        self.renamed += 1;
        let place = format!("{EACH}place {}|", self.renamed);
        let each = self.at_place(inner, &place)?;
        let rounds = self.sum(lo, hi, round, &print(&each), sort)?;
        self.sum(&inner.lo, &inner.hi, &place, &rounds, sort)
    }

    /// The sums over the same places in every round that `term` has.
    fn inner(&self, round: &str, term: &str, sort: Sort) -> Vec<Inner> {
        if !term.contains("(|sum ") {
            return Vec::new();
        }
        let Some(read) = parse(term) else {
            return Vec::new();
        };
        let read = plain(&read);
        let mut sums = Vec::new();
        sums_in(&read, &mut sums);
        (sums.iter())
            .filter_map(|of| self.inner_of(of, &read, (round, sort)))
            .collect()
    }

    /// The sum `of`, in `read`, where it is over the same places in every round.
    fn inner_of(&self, of: &S, read: &S, (round, sort): (&str, Sort)) -> Option<Inner> {
        let (lo, hi, term) = self.read_sum(of, sort)?;
        if lo.contains(round) || hi.contains(round) {
            return None;
        }
        Some(Inner {
            lo,
            hi,
            term,
            around: times(read, of)?,
        })
    }

    /// From where, to where and of what the sum `of` is, by the function that it is
    /// worked out with ([`Sums::at`]): what is added for [`ROUND`].
    fn read_sum(&self, of: &S, sort: Sort) -> Option<(String, String, String)> {
        let S::List(items) = of else { return None };
        let [_, S::List(range), sum, _] = items.as_slice() else {
            return None;
        };
        let ([S::Atom(le), lo, hi], S::List(two)) = (range.as_slice(), sum) else {
            return None;
        };
        let ([_, S::List(to), S::List(from)], "<=") = (two.as_slice(), le.as_str()) else {
            return None;
        };
        let ([S::Atom(name), args @ .., last], [_, others @ .., first]) =
            (to.as_slice(), from.as_slice())
        else {
            return None;
        };
        let (lo, hi) = (print(lo), print(hi));
        if !(args == others && print(last) == hi && print(first) == before(&lo)) {
            return None;
        }
        let prefix = (self.prefixes.iter()).find(|p| p.name == *name && p.sort == sort)?;
        let args: Vec<String> = args.iter().map(print).collect();
        Some((lo, hi, prefix.of(ROUND, &args)))
    }

    /// The number `s` of rounds with what the sums in it add worked out again: it is told
    /// more of what they read.
    fn read_again(&mut self, s: &S) -> Option<S> {
        let mut sums = Vec::new();
        sums_in(s, &mut sums);
        let mut out = s.clone();
        for of in sums {
            let (lo, hi, term) = self.read_sum(&of, Sort::Int)?;
            self.renamed += 1;
            let place = format!("{EACH}earlier {}|", self.renamed);
            let again = self.sum(&lo, &hi, &place, &term.replace(ROUND, &place), Sort::Int)?;
            out = put(&out, &of, &parse(&again)?);
        }
        Some(decided(&out))
    }

    /// What a round adds for `place`.
    fn at_place(&self, inner: &Inner, place: &str) -> Option<S> {
        let each = parse(&inner.term.replace(ROUND, place))?;
        Some(put(&inner.around, &S::Atom(PART.to_string()), &each))
    }

    fn for_each_place(
        &mut self,
        inner: &Inner,
        (lo, hi): (&str, &str),
        round: &str,
        sort: Sort,
    ) -> Option<String> {
        self.renamed += 1;
        let place = format!("{EACH}place {}|", self.renamed);
        let there = Where::of(&self.at_place(inner, &place)?);
        let First {
            mut given,
            each,
            asked,
        } = self.first_only((lo, hi), round, &there)?;
        // One keeps them where the place is one of those rounds itself.
        let at_place = S::Atom(place.clone());
        let itself = (lo, hi) == (inner.lo.as_str(), inner.hi.as_str())
            && asked.iter().all(|c| {
                let c = plain(&put(c, &S::Atom(round.to_string()), &at_place));
                c == S::Atom("true".to_string()) || given.contains(&c)
            });
        if !itself {
            given.push(self.is_one((lo, hi), round, &asked)?);
        }
        let term = Where::as_told(&given, &each, sort);
        self.sum(&inner.lo, &inner.hi, &place, &term, sort)
    }

    /// What `there` adds up to over the rounds from `lo` to `hi`, where of those that
    /// would add something only the first does.
    fn first_only(&mut self, (lo, hi): (&str, &str), round: &str, there: &Where) -> Option<First> {
        let (own, of_round): (Vec<S>, Vec<S>) =
            (there.given.iter().cloned()).partition(|c| !reads(c, round));
        // That none of the rounds before is one of them.
        let (k, first) =
            (of_round.iter().enumerate()).find_map(|(k, c)| Some((k, none_before(c)?.clone())))?;
        let mut others = of_round;
        others.remove(k);
        // What the round reads is what it is said to be equal to.
        let same: Vec<(S, S)> = others.iter().filter_map(|c| equal_to(c, round)).collect();
        let known = |s: &S| {
            same.iter()
                .fold(s.clone(), |s, (from, to)| put(&s, from, to))
        };
        // And what it says by itself is so.
        let told = |s: &S| {
            (others.iter().filter(|c| equal_to(c, round).is_none()))
                .fold(known(s), |s, c| put(&s, c, &sure(true)))
        };
        let (told_first, each) = (decided(&told(&first)), decided(&told(&there.each)));
        if reads(&each, round) {
            return None;
        }
        // What is so of all of them, as of the first, may be asked of those before it,
        // or not.
        let (alike, mut asked): (Vec<S>, Vec<S>) = (others.into_iter())
            .partition(|c| equal_to(c, round).is_none() && !reads(&known(c), round));
        let many = alike.len().min(MOST_ALIKE);
        self.renamed += 1;
        let earlier = format!("{EACH}earlier {}|", self.renamed);
        // In every round, of which that is so: by nothing else that is known here, which
        // would have to be said with it.
        let leaned = self.leaned;
        let within = vec![format!("(<= {round} {hi})")];
        let known_here = std::mem::replace(&mut self.known, within);
        let of_first = match self.read_again(&told_first) {
            Some(again) => [told_first, again],
            None => [told_first.clone(), told_first],
        };
        let left_out = (0..1_usize << many).find(|left_out| {
            let kept = |k: usize| k >= many || left_out & (1 << k) == 0;
            let with = (alike.iter().enumerate()).filter(|(k, _)| kept(*k));
            let with: Vec<S> = asked.iter().chain(with.map(|(_, c)| c)).cloned().collect();
            let counts = Where::term(&with, "1", Sort::Int).replace(round, &earlier);
            let so_far = self.sum(lo, &before(round), &earlier, &counts, Sort::Int);
            let so_far = so_far.and_then(|sum| parse(&sum)).map(|sum| plain(&sum));
            so_far.is_some_and(|sum| of_first.contains(&sum))
        });
        self.known = known_here;
        self.leaned = leaned;
        let left_out = left_out?;
        let mut given = own;
        for (k, c) in alike.into_iter().enumerate() {
            match k >= many || left_out & (1 << k) == 0 {
                true => asked.push(c),
                false => given.push(known(&c)),
            }
        }
        Some(First { given, each, asked })
    }
}

/// `each`, where `given` holds and one of the rounds keeps all that is `asked`: nothing
/// of the first two reads the round.
struct First {
    given: Vec<S>,
    each: S,
    asked: Vec<S>,
}

/// The number of something in the rounds before, where `c` says that it is 0.
fn none_before(c: &S) -> Option<&S> {
    let S::List(items) = c else { return None };
    match items.as_slice() {
        [S::Atom(op), sum, zero] if op == "=" && is_zero(zero) && print(sum).contains("(|sum ") => {
            Some(sum)
        }
        _ => None,
    }
}

/// A sum over the same places in every round, in what a round adds.
struct Inner {
    lo: String,
    hi: String,
    /// What is added for the place [`ROUND`].
    term: String,
    /// What the round adds, with [`PART`] for that sum.
    around: S,
}
