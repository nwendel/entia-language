//! Two lists compared by the rounds that made them (SPEC.md §7.46.9,
//! §7.46.14). A list that loops appended to holds an item for each of some of
//! the places of its rounds, in their order: where those places are the same for
//! two lists, so is the place of each item. That they are is a small proof of its
//! own, and what follows of the lists a fact of every other.

use std::collections::HashSet;

use super::*;

/// The places that the items of a list come from, in order: a round, then a spot
/// of it, and so on, as many deep as there are lists that it was made through.
#[derive(Debug, Clone)]
struct Places {
    /// How many there are of each part of a place, from 0; the ones after the
    /// first may read those before ([`part`]).
    counts: Vec<String>,
    /// Which of them hold an item: a condition on all the parts.
    cond: String,
    /// The parts of the place of the item [`HERE`].
    of: Vec<String>,
    /// How many items there are, and those before the round [`HERE`].
    added: String,
    before: String,
}

/// What a text of [`Places`] is read for.
const HERE: &str = "|here|";

/// What stands for the part `k` of a place.
fn part(k: usize) -> String {
    format!("|part {k}|")
}

fn at(text: &str, here: &str) -> String {
    text.replace(HERE, here)
}

/// `a` and `b` more, or less.
fn more(a: &str, b: &str) -> String {
    match (a, b) {
        ("0", _) => b.to_string(),
        (_, "0") => a.to_string(),
        _ => format!("(+ {a} {b})"),
    }
}

fn less(a: &str, b: &str) -> String {
    match b {
        "0" => a.to_string(),
        _ => format!("(- {a} {b})"),
    }
}

/// `text` with a place counted from the end twice as it is from the start:
/// `last - (last - x)` is `x`.
fn turned(text: &str) -> String {
    use sums::S;
    fn walk(s: &S) -> S {
        let S::List(items) = s else { return s.clone() };
        let items: Vec<S> = items.iter().map(walk).collect();
        if let [S::Atom(minus), a, S::List(inner)] = items.as_slice()
            && let [S::Atom(again), b, x] = inner.as_slice()
            && minus == "-"
            && again == "-"
            && a == b
        {
            return x.clone();
        }
        S::List(items)
    }
    sums::parse(text).map_or(text.to_string(), |s| sums::print(&walk(&s)))
}

/// What is added to the place [`HERE`] in `s`, somewhere.
fn after(s: &sums::S) -> Option<String> {
    use sums::S;
    let S::List(items) = s else { return None };
    if let [S::Atom(plus), first, S::Atom(here)] = items.as_slice()
        && plus == "+"
        && here == HERE
    {
        return Some(sums::print(first));
    }
    items.iter().find_map(after)
}

/// The number before `count`.
fn last(count: &str) -> String {
    sums::simplest(&format!("(- {count} 1)"))
}

/// That each part of a place is one of as many as `counts` says, but for the
/// first `but`.
fn within(counts: &[String], but: usize) -> String {
    let parts: Vec<String> = (counts.iter().enumerate().skip(but))
        .map(|(k, count)| format!("(<= 0 {k}) (< {k} {count})", k = part(k)))
        .collect();
    parts.join(" ")
}

impl Places {
    /// The rounds of the loop that made `list`, as numbers from 0, and the spots
    /// of each. For a list made in other rounds, as `args` says they are, which may
    /// read the parts before `first`: its own start there.
    /// `None` where every round appends: a place is no function then.
    fn of(
        list: &sums::Made,
        (args, first): (&[String], usize),
        before: Option<(&str, &str)>,
    ) -> Option<Places> {
        let here = |text: &str| sums::in_rounds(text, &list.outer, args);
        let head = |name: &str| match args.is_empty() {
            true => format!("({name} {HERE})"),
            false => format!("({name} {} {HERE})", args.join(" ")),
        };
        let from = here(&list.from);
        let round =
            |text: &str| turned(&here(text).replace(&list.round, &more(&part(first), &from)));
        let mut counts = vec![sums::simplest(&more(&less(&here(&list.to), &from), "1"))];
        let mut of = vec![less(&head(list.rank.as_ref()?), &from)];
        if let Some(spot) = &list.spot {
            counts.push(round(&list.size));
            of.push(head(spot));
        }
        Some(Places {
            counts,
            cond: match (&list.cond, &list.spot) {
                (Some(cond), None) => round(cond),
                _ => "true".to_string(),
            },
            of,
            added: here(&list.added),
            before: before.map_or(String::new(), |(before, count)| {
                less(&format!("({before} {})", more(HERE, &from)), count)
            }),
        })
    }

    /// As many rounds, each appending one item.
    fn every(&self) -> Places {
        let count = &self.counts[0];
        Places {
            counts: self.counts.clone(),
            cond: "true".to_string(),
            of: vec![HERE.to_string()],
            added: format!("(ite (<= 0 {count}) {count} 0)"),
            before: HERE.to_string(),
        }
    }

    /// The same places, the last first.
    fn backward(&self) -> Places {
        let mirrored = |k: usize| format!("(- {} {})", last(&self.counts[k]), part(k));
        // The later parts first: they read those before.
        let turn = |text: &str| {
            let mirror = (0..self.counts.len())
                .rev()
                .fold(text.to_string(), |text, k| {
                    text.replace(
                        &part(k),
                        &mirrored(k).replace(&part(k), &format!("|turned {k}|")),
                    )
                });
            turned(&(0..self.counts.len()).fold(mirror, |text, k| {
                text.replace(&format!("|turned {k}|"), &part(k))
            }))
        };
        let here = format!("(- {} {HERE})", last(&self.added));
        let of: Vec<String> = self.of.iter().map(|of| at(of, &here)).collect();
        Places {
            counts: self.counts.iter().map(|count| turn(count)).collect(),
            cond: turn(&self.cond),
            of: (of.iter().enumerate())
                .map(|(k, own)| {
                    let count = (0..k).fold(self.counts[k].clone(), |count, before| {
                        count.replace(&part(before), &of[before])
                    });
                    format!("(- {} {own})", last(&count))
                })
                .collect(),
            added: self.added.clone(),
            before: format!(
                "(- {} {})",
                self.added,
                at(&self.before, &format!("(- {} {HERE})", self.counts[0]))
            ),
        }
    }

    /// Whether what is read of a round is told by its place from the end.
    fn read_from_end(&self) -> bool {
        let end = format!("(- {} {})", last(&self.counts[0]), part(0));
        self.counts[1..]
            .iter()
            .chain([&self.cond])
            .any(|text| text.contains(&end))
    }

    /// Those of the rounds before a place, and of those from it on, where a test
    /// tells them apart: as over one list and then another.
    fn parted(&self, sums: &sums::Sums) -> Option<[Places; 2]> {
        if self.before.is_empty() {
            return None;
        }
        let read = format!("(all {} {})", self.counts[1..].join(" "), self.cond);
        let parts = sums.parted(&last(&self.counts[0]), &part(0), &read)?;
        let k = &parts.k;
        if !is_count(k, &sums.counts) {
            return None;
        }
        let made = |count: &str, read: &str| {
            let sums::S::List(all) = sums::parse(read)? else {
                return None;
            };
            let mut all: Vec<String> = all[1..].iter().map(sums::print).collect();
            let cond = all.pop()?;
            all.insert(0, count.to_string());
            Some((all, cond))
        };
        let first = at(&self.before, k);
        let moved = more(&first, HERE);
        let (counts, cond) = made(k, &parts.had)?;
        let before = Places {
            counts,
            cond,
            added: first.clone(),
            ..self.clone()
        };
        let (counts, cond) = made(&parts.added, &parts.theirs)?;
        let mut of: Vec<String> = self.of.iter().map(|of| at(of, &moved)).collect();
        of[0] = less(&of[0], k);
        let after = Places {
            counts,
            cond,
            of,
            added: less(&self.added, &first),
            before: less(&at(&self.before, &more(HERE, k)), &first),
        };
        Some([before, after])
    }

    /// The places these are of, where one part of them goes through the items of
    /// a list of `lists` and nothing else is read of it than where that item came
    /// from: a `where` of a `where`, or of a list of lists made one. With how many
    /// items that list has, which tells it.
    fn through(&self, lists: &[sums::Made], known: &[PickedList]) -> Option<(String, Places)> {
        (0..self.counts.len()).find_map(|k| {
            let count = sums::parse(&self.counts[k])?;
            lists.iter().find_map(|list| {
                let mut args = vec![None; list.outer.len()];
                let added = sums::parse(&list.added)?;
                if !sums::matched(&added, &count, &list.outer, &mut args) {
                    return None;
                }
                let args: Option<Vec<String>> =
                    args.iter().map(|a| a.as_ref().map(sums::print)).collect();
                let known = known.iter().find(|l| l.added == list.added);
                let before = known.map(|l| (l.before.as_str(), l.count.as_str()));
                let of = Places::of(list, (&args?, k), before)?;
                Some((list.added.clone(), self.through_one(k, &of)?))
            })
        })
    }

    fn through_one(&self, k: usize, of: &Places) -> Option<Places> {
        let more = of.counts.len();
        let parts = self.counts.len() + more - 1;
        // The parts of `of` start at `k`, and the ones after `k` are as many further
        // on as it has more.
        let told = |text: &str| {
            let mut text = text.to_string();
            for i in (k + 1)..self.counts.len() {
                text = text.replace(&part(i), &format!("|moved {}|", i + more - 1));
            }
            for (i, one) in of.of.iter().enumerate() {
                text = text.replace(&at(one, &part(k)), &format!("|moved {}|", k + i));
            }
            (!text.contains(&part(k))).then_some(text)
        };
        let named = |text: String| {
            (0..parts).fold(text, |text, i| {
                text.replace(&format!("|moved {i}|"), &part(i))
            })
        };
        let mut counts = self.counts[..k].to_vec();
        counts.extend_from_slice(&of.counts);
        for count in &self.counts[k + 1..] {
            counts.push(turned(&named(told(count)?)));
        }
        let cond = turned(&told(&self.cond)?);
        let cond = match (of.cond.as_str(), cond.as_str()) {
            ("true", _) => named(cond),
            (_, "true") => of.cond.clone(),
            _ => format!("(and {} {})", of.cond, named(cond)),
        };
        let mut own = self.of[..k].to_vec();
        for one in &of.of {
            // In a list made in the round, the place is of that round.
            let one = at(one, &self.of[k]);
            own.push((0..k).fold(one, |one, i| one.replace(&part(i), &self.of[i])));
        }
        own.extend_from_slice(&self.of[k + 1..]);
        Some(Places {
            counts,
            cond,
            of: own,
            added: self.added.clone(),
            before: match (k, self.before.is_empty() || of.before.is_empty()) {
                (0, true) => String::new(),
                (0, false) => at(&self.before, &of.before),
                _ => self.before.clone(),
            },
        })
    }
}

impl Unit<'_> {
    /// Two loops over the same rounds that append to lists that start with
    /// as many items: where the same rounds append, they have as many
    /// items before every round, and the same round appends each item;
    /// where also the same items, they are the same list before every
    /// round. Stated for the list `picked_lists[k]` and every one before it,
    /// as facts that hold where what they ask holds: the solver finds
    /// whether it does. [Lean: `Entia.Sums.picked_same_rounds`.]
    pub(super) fn merge(&mut self, k: usize) {
        let me = self.picked_lists[k].clone();
        for other in 0..k {
            let them = self.picked_lists[other].clone();
            if them.from != me.from || them.to != me.to || them.count != me.count {
                continue;
            }
            // Lists the same loop made (the same function read twice)
            // are the same by the same call (§7.43.5).
            if them.body == me.body {
                continue;
            }
            // Only lists that may well be the same: of one type, or each
            // appended where a list before the round says so.
            let reads_before = |size: &str| {
                machinery(size)
                    .iter()
                    .any(|n| n.starts_with("|before ") || n.starts_with("|kept prefix "))
            };
            if me.element != them.element && !(reads_before(&me.size) && reads_before(&them.size)) {
                continue;
            }
            let (Some(mine), Some(theirs)) = (self.places(k), self.places(other)) else {
                continue;
            };
            if mine.counts.len() != theirs.counts.len() {
                continue;
            }
            self.ordered(k, false);
            self.ordered(other, false);
            let (premise, same) = self.alike(&mine, &theirs);
            let q = self.each_name();
            let (from, to) = (&me.from, &me.to);
            let same = format!(
                "(and {same} (forall (({q} Int)) (! (=> (and (<= {from} {q}) (<= {q} (+ {to} 1))) \
                 (= ({b1} {q}) ({b2} {q}))) :pattern (({b1} {q})) :pattern (({b2} {q})))))",
                b1 = me.before,
                b2 = them.before
            );
            // What the lemma may read: what is said of these lists, and of
            // the lists their conditions and items read.
            let want = self.read_with(format!(
                "{} {} {:?} {:?} {} {} {} {}",
                me.size,
                them.size,
                me.item,
                them.item,
                me.added,
                them.added,
                me.before,
                them.before
            ));
            self.merges.push(Merge {
                from: self.obligations.len(),
                premise: premise.clone(),
                conclusion: same.clone(),
                want: want.clone(),
                compared: false,
            });
            // The same items too, for lists that start empty: what the
            // rounds append is compared, not the items the lists start
            // with.
            if me.element != them.element
                || !(me.with_prefix && them.with_prefix)
                || me.count != "0"
            {
                continue;
            }
            let (p, spot) = (self.each_name(), self.each_name());
            let mark = self.mark();
            let [x, y] = [&me, &them].map(|l| {
                let item = self.renamed(l.item.clone(), &l.round, &p, l.since);
                match &l.spot {
                    Some(name) => self.renamed(item, name, &spot, l.since),
                    None => item,
                }
            });
            let items = self.same(&me.element, &x, &y);
            if !self.kept(&mark) {
                continue;
            }
            let appended = me.size.replace(&me.round, &p);
            let r = self.each_name();
            self.merges.push(Merge {
                from: self.obligations.len(),
                premise: format!(
                    "(and {premise} (forall (({p} Int) ({spot} Int)) (=> (and (<= {from} {p}) (<= \
                     {p} {to}) (<= 0 {spot}) (< {spot} {appended})) {items})))"
                ),
                conclusion: format!(
                    "(forall (({r} Int)) (! (= ({a} {r}) ({b} {r})) :pattern (({a} {r})) :pattern \
                     (({b} {r}))))",
                    a = me.prefix,
                    b = them.prefix
                ),
                want,
                compared: false,
            });
        }
    }

    /// Compares the lists that rounds appended to which `text` reads, and those
    /// they are made from, once the order of their items is stated: two lists are equal where the same rounds appended equal items.
    pub(super) fn in_order(&mut self, text: &str) {
        let lists = self.order(text);
        self.compared(&lists);
    }

    /// States the order of the items of the lists that rounds appended to which
    /// `text` reads, and of those they are made from: which lists those are.
    pub(super) fn order(&mut self, text: &str) -> Vec<usize> {
        let mut read = vec![text.to_string()];
        let mut lists: Vec<usize> = Vec::new();
        while let Some(text) = read.pop() {
            for k in 0..self.picked_lists.len() {
                let l = &self.picked_lists[k];
                // One to which every round appended has no `rank`.
                if l.rank.starts_with('|') && !lists.contains(&k) && text.contains(&l.rank) {
                    lists.push(k);
                    read.push(format!("{} {} {:?}", l.size, l.added, l.item));
                    self.ordered(k, false);
                }
            }
        }
        lists.sort();
        lists
    }

    /// The places of the list `picked_lists[k]`: its rounds, and their spots.
    fn places(&self, k: usize) -> Option<Places> {
        let list = &self.picked_lists[k];
        let made = (self.sums.made.iter()).find(|made| made.rank.as_ref() == Some(&list.rank))?;
        Places::of(made, (&[], 0), Some((&list.before, &list.count)))
    }

    /// The ways the list `picked_lists[k]` is seen: by the rounds that made it, or
    /// those that made what they went through, which goes into `gone_through`.
    fn seen(&mut self, k: usize, gone_through: &mut Vec<String>) -> Vec<Places> {
        let mut out: Vec<Places> = self.places(k).into_iter().collect();
        let mut next = 0;
        while next < out.len() {
            let one = out[next].clone();
            next += 1;
            if let Some(parts) = one.parted(&self.sums) {
                // The items of the first rounds are the first items: which of both an
                // item is of. [Lean: `Entia.Sums.places_split`.]
                let (j, before) = (self.each_name(), &parts[0]);
                let round = at(&one.of[0], &j);
                if let Some(handle) = sums::handle(&round, &j) {
                    self.state(format!(
                        "(forall (({j} Int)) (! (=> (and (<= 0 {j}) (< {j} {})) (= (< {round} {}) \
                         (< {j} {}))) :pattern ({handle})))",
                        one.added, before.counts[0], before.added
                    ));
                }
                out.extend(parts);
            } else if let Some((name, of)) = one
                .through(&self.sums.made, &self.picked_lists)
                .or_else(|| {
                    // Through the items of a list from its last: this one turned round
                    // goes through them from the first.
                    let turned = one.read_from_end().then(|| one.backward())?;
                    turned.through(&self.sums.made, &self.picked_lists)
                })
            {
                gone_through.push(name);
                out[next - 1] = of;
                next -= 1;
            }
        }
        out
    }

    /// Compares `lists`, each as it is seen, with each other and with one to
    /// which every round appended an item.
    ///
    /// One that another goes through is only compared with one that none does.
    fn compared(&mut self, lists: &[usize]) {
        let mut all: Vec<(usize, Places)> = Vec::new();
        let mut gone_through = Vec::new();
        for &k in lists {
            let seen = self.seen(k, &mut gone_through);
            all.extend(seen.into_iter().map(|places| (k, places)));
        }
        let own = |k: usize| !gone_through.contains(&self.picked_lists[k].added);
        let all: Vec<(usize, bool, Places)> = all
            .into_iter()
            .map(|(k, places)| (k, own(k), places))
            .collect();
        let mut done = HashSet::new();
        for i in 0..all.len() {
            let (k, own, one) = &all[i];
            let mut others = Vec::new();
            if *own && one.counts.len() == 1 {
                others.push(one.every());
            }
            for (other, other_own, them) in &all[..i] {
                if other != k
                    && (*own || *other_own)
                    && them.counts.len() == one.counts.len()
                    && them.counts[0] == one.counts[0]
                {
                    others.push(match one.read_from_end() == them.read_from_end() {
                        true => them.clone(),
                        false => them.backward(),
                    });
                }
            }
            for them in others {
                if !done.insert(format!("{} {:?} {:?}", one.counts[0], one.of, them.of)) {
                    continue;
                }
                let (premise, same) = self.alike(one, &them);
                let seen = format!(
                    "{premise} {} {:?} {} {:?}",
                    one.added, one.of, them.added, them.of
                );
                let merge = Merge {
                    from: self.obligations.len(),
                    premise,
                    conclusion: same,
                    want: self.read_with(seen),
                    compared: true,
                };
                if !self.merges.iter().any(|m| m.conclusion == merge.conclusion) {
                    self.merges.push(merge);
                }
            }
        }
    }

    /// That the same places hold an item in both, and what follows: they hold as
    /// many, and each item is of the same place. [Lean:
    /// `Entia.Sums.same_places`.]
    fn alike(&mut self, one: &Places, them: &Places) -> (String, String) {
        let parts = one.counts.len();
        // The first parts of a place that are the same in both.
        let same = (one.counts.iter().zip(&them.counts))
            .take_while(|(a, b)| a == b)
            .count();
        let (bound, equal) = if same == parts {
            let equal = match (one.cond.as_str(), them.cond.as_str()) {
                (_, "true") => one.cond.clone(),
                ("true", _) => them.cond.clone(),
                _ => format!("(= {} {})", one.cond, them.cond),
            };
            (parts, equal)
        } else if same + 1 == parts && one.cond == "true" && them.cond == "true" {
            // As many of the last part.
            let equal = format!("(= {} {})", one.counts[same], them.counts[same]);
            (same, equal)
        } else {
            let holds = |of: &Places| format!("(and {} {})", within(&of.counts, same), of.cond);
            (parts, format!("(= {} {})", holds(one), holds(them)))
        };
        let binders: Vec<String> = (0..bound).map(|k| format!("({} Int)", part(k))).collect();
        let mut premise = format!(
            "(forall ({}) (=> (and {}) {equal}))",
            binders.join(" "),
            within(&one.counts[..same], 0)
        );
        for k in 0..bound {
            premise = premise.replace(&part(k), &self.each_name());
        }
        let j = self.each_name();
        let mut same = Vec::new();
        let mut patterns = String::new();
        // Counted from the first item of the whole list where these are the later
        // ones of it: so its functions are applied to a place as it is.
        let first = one.of.iter().find_map(|of| after(&sums::parse(of)?));
        let here = first.as_ref().map(|first| format!("(- {j} {first})"));
        let place = |text: &str| match (&first, &here) {
            (Some(first), Some(here)) => at(text, here)
                .replace(&format!("(+ {first} {here})"), &j)
                .replace(&format!("(+ {here} {first})"), &j),
            _ => at(text, &j),
        };
        for (a, b) in one.of.iter().zip(&them.of) {
            let (a, b) = (place(a), place(b));
            if a == b {
                continue;
            }
            // Only a function is a term to match on.
            for text in [&a, &b] {
                if let Some(handle) = sums::handle(text, &j) {
                    let pattern = format!(" :pattern ({handle})");
                    if !patterns.contains(&pattern) {
                        patterns.push_str(&pattern);
                    }
                }
            }
            same.push(format!("(= {a} {b})"));
        }
        let places = match same.is_empty() {
            true => "true".to_string(),
            false => {
                let from = first.as_deref().unwrap_or("0");
                let body = format!(
                    "(=> (and (<= {from} {j}) (<= {j} (- {} 1))) (and {}))",
                    more(from, &one.added),
                    same.join(" ")
                );
                match patterns.is_empty() {
                    true => format!("(forall (({j} Int)) {body})"),
                    false => format!("(forall (({j} Int)) (! {body}{patterns}))"),
                }
            }
        };
        let same = format!("(and (= {} {}) {places})", one.added, them.added);
        (premise, same)
    }

    /// The lists that loops read exactly made of which `seen` reads a name, and
    /// those they were made from: what a proof about them may read.
    fn read_with(&self, mut seen: String) -> Vec<String> {
        let mut want: Vec<String> = Vec::new();
        loop {
            let before = want.len();
            for family in &self.families {
                if family.iter().any(|f| seen.contains(f.as_str())) {
                    for f in family {
                        if !want.contains(f) {
                            want.push(f.clone());
                            seen.push(' ');
                            seen.push_str(f);
                        }
                    }
                }
            }
            if want.len() == before {
                return want;
            }
        }
    }
}
