//! Values that contain themselves (SPEC.md §5.3, §7.65).
//!
//! What the proofs know of a value is written out part by part, which for a
//! value that contains itself would have no end. So a part that leads back to
//! the value it is in is read as a list of exactly one item: what is known of
//! the item is only written out where something reads it, as the items of any
//! other list. The parts stay what they are for the rest of the compiler: this
//! is only how the proofs hold them.

use super::*;
use std::cell::OnceCell;
use std::cmp::Ordering;

/// What is known of the items of a list that is not written out: that of one
/// that holds values of a type around it, which would have no end. It is said of
/// each item where that is read ([`Unit::tell`]). Its texts may name the
/// positions the list is at, which then stand for any.
#[derive(Debug, Clone)]
pub(super) struct Told {
    places: Vec<String>,
    list: usize,
    /// The type of the items.
    ty: Ty,
    /// How many there are.
    count: String,
    /// When it is so.
    when: Vec<String>,
    of: Of,
    /// What was stated of the items at some positions, and its place among all
    /// that is stated.
    said: HashMap<Vec<String>, (usize, String)>,
}

/// What is known of each item.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum Of {
    /// It is valid.
    Valid,
    /// It is equal to the one of the list `with`; by digits, as in `equal`.
    Equal { with: usize, digits: bool },
}

/// The name of a list and, where it is equal to another, that of the other and whether
/// by digits.
pub(super) type SameTold = (String, Option<(String, bool)>);

/// An item that a reading "for every position", or a rule, read: the list, the
/// positions around it, its own, how many obligations there were, and how far it is from what the body reads.
pub(super) type Wanted = (String, Vec<String>, String, usize, usize);

/// How far what is known of an item is stated: of one that the body reads, and of one
/// that a rule of such a one reads. A rule reads on without an end.
const RULES_READ: usize = 1;

/// How much is noted before lists that would be equal are no longer: where all lists
/// of loops in loops are compared, each pair of rounds is one.
const MOST_TOLD: usize = 1000;

/// Through how many fields a value is looked for that ends.
const END_FIELDS: usize = 3;

/// The values and choices named in `ty` that a value of it has in it right
/// away: not the items of a list, nor what a function holds.
fn right_in<'t>(ty: &'t Ty, out: &mut Vec<&'t str>) {
    match ty {
        Ty::ValueRef(name) => out.push(name),
        Ty::Choice(name) if !name.starts_with("function(") => out.push(name),
        Ty::Option(of) | Ty::Refined { base: of, .. } | Ty::Identity { base: of, .. } => {
            right_in(of, out);
        }
        _ => {}
    }
}

/// `program` as the proofs read it: with those parts as lists of one item.
pub(super) fn boxed(program: &Program) -> Cow<'_, Program> {
    let values = program.value_fields.len();
    let index: HashMap<&str, usize> = (program.values.iter().map(|v| v.name.as_str()))
        .chain(program.choices.iter().map(|c| c.name.as_str()))
        .enumerate()
        .map(|(k, name)| (name, k))
        .collect();
    let parts: Vec<Vec<Vec<usize>>> = (program.value_fields.iter())
        .chain(program.choices.iter().map(|c| &c.typed))
        .map(|types| {
            let named = |ty| {
                let mut names = Vec::new();
                right_in(ty, &mut names);
                names.iter().filter_map(|n| index.get(n).copied()).collect()
            };
            types.iter().map(named).collect()
        })
        .collect();
    // Whether what is in the part leads to `whole`; for a case, through other
    // cases only: a field on the way is one that leads back itself.
    let leads = |part: &[usize], whole: usize| {
        let (mut seen, mut next) = (HashSet::new(), part.to_vec());
        while let Some(k) = next.pop() {
            if k == whole {
                return true;
            }
            if (whole < values || k >= values) && seen.insert(k) {
                next.extend(parts[k].iter().flatten());
            }
        }
        false
    };
    let mut found = Boxed::default();
    for (whole, types) in parts.iter().enumerate() {
        for (k, part) in types.iter().enumerate() {
            if leads(part, whole) {
                match whole.checked_sub(values) {
                    None => found.fields.insert((whole, k)),
                    Some(choice) => found.cases.insert((choice, k)),
                };
            }
        }
    }
    if found == Boxed::default() {
        return Cow::Borrowed(program);
    }
    let mut program = program.clone();
    let list = |ty: &mut Ty| *ty = Ty::List(Box::new(ty.clone()));
    for &(value, k) in &found.fields {
        list(&mut program.values[value].fields[k].ty);
        list(&mut program.value_fields[value][k]);
    }
    for &(choice, k) in &found.cases {
        list(&mut program.choices[choice].cases[k]);
        list(&mut program.choices[choice].typed[k]);
    }
    program.boxed = found;
    Cow::Owned(program)
}

/// That `position` is not after the last of `count`.
fn last_of(position: &str, count: &str) -> String {
    format!("(<= {position} (- {count} 1))")
}

/// `part` as the list of one item that a value holds it as.
pub(super) fn as_one(part: Sym) -> Sym {
    Sym::List(Rc::new(vec![part].into()))
}

/// The part `held`, of the type `ty` it is held as, for what is written of it:
/// `one`, a list of one item, is that item, and none where it is not written out.
pub(super) fn written<'s>(one: bool, ty: &'s Ty, held: &'s Sym) -> Option<(&'s Ty, &'s Sym)> {
    match held {
        _ if !one => Some((ty, held)),
        Sym::List(items) => items.first().map(|item| (Boxed::item_type(ty), item)),
        _ => None,
    }
}

impl Unit<'_> {
    /// The field `field` of a value of type `value`, as an expression reads it.
    pub(super) fn read_field(&mut self, value: usize, field: usize, held: &Sym) -> Sym {
        if !self.program.boxed.field(value, field) {
            return held.clone();
        }
        let ty = self.program.value_fields[value][field].clone();
        self.held_part(&ty, held)
    }

    /// `part`, a value for the field `field` of `value`, as that holds it.
    pub(super) fn field_of(&self, value: usize, field: usize, part: Sym) -> Sym {
        match self.program.boxed.field(value, field) {
            true => as_one(part),
            false => part,
        }
    }

    /// The fields of a value of type `value`, as its rules read them.
    pub(super) fn read_fields(&mut self, value: usize, fields: &[Sym]) -> Vec<Sym> {
        (fields.iter().enumerate())
            .map(|(k, held)| self.read_field(value, k, held))
            .collect()
    }

    /// The one item of `held`, of the type `ty` it is held as.
    pub(super) fn held_part(&mut self, ty: &Ty, held: &Sym) -> Sym {
        let ty = Boxed::item_type(ty);
        match held {
            Sym::List(items) => match items.first() {
                Some(item) => item.clone(),
                // Nothing reads it (`unread`).
                None => self.unread(ty),
            },
            Sym::Items(_, Some(list)) => self.item_at(*list, ty, "0"),
            Sym::Items(_, None) => self.opaque(ty, "part"),
            other => unreachable!("a list of one item, not {other:?}"),
        }
    }

    /// A value of a part that is held as a list of the type `ty`: written out
    /// once in what an example shows, elsewhere where it is read.
    pub(super) fn any_one(&mut self, ty: &Ty, name: &str, show: bool) -> Sym {
        if show && !self.in_one {
            self.in_one = true;
            let part = self.any(Boxed::item_type(ty), name, show);
            self.in_one = false;
            return as_one(part);
        }
        let list = self.list_in(name.to_string(), self.position.clone());
        Sym::Items("1".to_string(), Some(list))
    }

    /// The list `name` in the items at `places`.
    pub(super) fn list_in(&mut self, name: String, places: Vec<String>) -> usize {
        let key = (name, places);
        if let Some(&list) = self.inner_lists.get(&key) {
            return list;
        }
        self.lists
            .push(ListDef::Named(key.0.clone(), key.1.clone()));
        self.inner_lists.insert(key, self.lists.len() - 1);
        self.lists.len() - 1
    }

    /// `valid` of a part held as a list of the type `ty`. What is so of one
    /// that is not written out is only said where it is read ([`Self::tell`]).
    pub(super) fn valid_one(&mut self, ty: &Ty, held: &Sym, out: &mut Vec<String>) {
        let ty = Boxed::item_type(ty);
        let list = match held {
            Sym::List(items) => {
                let around = std::mem::take(&mut self.validating);
                (items.iter()).for_each(|item| self.valid(ty, item, out));
                self.validating = around;
                return;
            }
            Sym::Items(_, Some(list)) => *list,
            _ => {
                self.unsaid = true;
                return;
            }
        };
        if self.tell_later(list, ty, "1", Of::Valid) {
            return;
        }
        if self.in_one {
            self.unsaid = true;
            return;
        }
        self.in_one = true;
        let item = self.item_at(list, ty, "0");
        let around = std::mem::take(&mut self.validating);
        self.valid(ty, &item, out);
        self.validating = around;
        self.in_one = false;
    }

    /// Notes `of` for the items of `list`, `count` of the type `ty`, to be stated
    /// where they are read, when what is being said holds. `false` where that cannot be.
    pub(super) fn tell_later(&mut self, list: usize, ty: &Ty, count: &str, of: Of) -> bool {
        // What ends has none ([`Self::say_ends`]).
        if self.far > RULES_READ {
            return true;
        }
        let (Some(when), ListDef::Named(name, places)) = (&self.valid_when, &self.lists[list])
        else {
            return false;
        };
        // For any positions, so all it reads are to be found in the list's.
        let read = sums::outer(&format!("{} {count}", when.join(" ")));
        if !read.iter().all(|name| places.contains(name)) {
            return false;
        }
        // Or it is known of items at more places, or in more cases.
        // Two lists are compared at as many places as there are pairs of rounds.
        let (with, theirs) = match &of {
            Of::Valid => (None, &[][..]),
            Of::Equal { with, digits } => match &self.lists[*with] {
                ListDef::Named(with, places) => (Some((with.clone(), *digits)), &places[..]),
                _ => return false,
            },
        };
        let same = (name.clone(), with);
        let known = |told: &Told| {
            let Some((from, to)) = told.fits(places) else {
                return false;
            };
            let here = |text: &str| sums::in_rounds(text, &from, &to);
            let at: &[String] = match &told.of {
                Of::Equal { with, .. } => match &self.lists[*with] {
                    ListDef::Named(_, places) => places,
                    _ => &[],
                },
                Of::Valid => &[],
            };
            at.len() == theirs.len()
                && at.iter().zip(theirs).all(|(a, b)| here(a) == *b)
                && here(&told.count) == count
                && told.when.iter().all(|w| self.among(&here(w), when))
        };
        if same.1.is_some() && self.to_tell.len() >= MOST_TOLD {
            return false;
        }
        let noted = self.same_told.get(&same).into_iter().flatten();
        let mut noted = noted.filter(|k| **k < self.to_tell.len());
        if noted.any(|k| known(&self.to_tell[*k])) {
            return true;
        }
        let told = Told {
            places: places.clone(),
            list,
            ty: ty.clone(),
            count: count.to_string(),
            when: when.clone(),
            of,
            said: HashMap::new(),
        };
        let at = self.to_tell.len();
        self.told_by.entry(name.clone()).or_default().push(at);
        self.same_told.entry(same).or_default().push(at);
        self.to_tell.push(told);
        true
    }

    /// Whether `cond` is one of `when`, also of those that got one name.
    fn among(&self, cond: &str, when: &[String]) -> bool {
        when.iter()
            .any(|w| w == cond || (self.there.get(w)).is_some_and(|when| self.among(cond, when)))
    }

    /// Where in `to_tell` something is noted of the list `name`.
    fn told_of(&self, name: &str) -> impl Iterator<Item = usize> {
        (self.told_by.get(name).into_iter().flatten().copied()).filter(|k| *k < self.to_tell.len())
    }

    /// Forgets what was noted since there were `noted`.
    pub(super) fn untell(&mut self, noted: usize) {
        if self.to_tell.len() > noted {
            self.to_tell.truncate(noted);
            (self.told_by.values_mut())
                .chain(self.same_told.values_mut())
                .for_each(|at| at.retain(|k| *k < noted));
        }
    }

    /// States what is known of the item at `position` of the list `name` in the
    /// items at `places`, which is being read: now, or once the reading "for every
    /// position" or the rule it is in is read.
    pub(super) fn tell(&mut self, name: &str, places: &[String], position: &str) {
        if self.unnoted || (self.to_tell.is_empty() && self.valid_when.is_none()) {
            return;
        }
        // No proof names such a position: what is read for it is read again for others.
        if (places.iter().map(String::as_str).chain([position])).any(|p| p.contains(changes::MARK))
        {
            return;
        }
        let far = self.far + usize::from(self.valid_when.is_some());
        let from = self.obligations.len();
        let place = places.to_vec();
        let wanted = (name.to_string(), place, position.to_string(), from, far);
        match far.cmp(&(RULES_READ + 1)) {
            Ordering::Less => self.wanted.push(wanted),
            Ordering::Equal => self.further.push(wanted),
            Ordering::Greater => {}
        }
        self.tell_wanted();
    }

    /// States what is known of the items read since ([`Self::tell`]).
    pub(super) fn tell_wanted(&mut self) {
        if self.stating || self.bound > 0 || self.valid_when.is_some() {
            return;
        }
        // What stating it reads is stated after it.
        self.stating = true;
        while !self.wanted.is_empty() {
            for wanted in std::mem::take(&mut self.wanted) {
                self.tell_now(&wanted);
            }
        }
        self.stating = false;
    }

    fn tell_now(&mut self, (name, places, position, from, far): &Wanted) {
        let mut at = places.clone();
        at.push(position.clone());
        // The positions it was read for, each of which stands for any.
        let free = sums::outer(&at.join(" "));
        let alike: Vec<String> = (0..free.len()).map(|k| format!("|any {k}|")).collect();
        let key: Vec<String> = at
            .iter()
            .map(|p| sums::in_rounds(p, &free, &alike))
            .collect();
        for k in self.told_of(name).collect::<Vec<_>>() {
            let told = &self.to_tell[k];
            let stated = |(at, said): &(usize, String)| {
                (self.extra.get(*at)).is_some_and(|fact| fact.said == *said)
            };
            if told.said.get(&key).is_some_and(stated) {
                continue;
            }
            let told = told.clone();
            if *far > RULES_READ {
                self.short_ends(&told, name, (places, position), &free);
            } else {
                let pattern = (at.iter())
                    .map(|p| sums::outer(p).is_empty().then(|| p.clone()))
                    .collect();
                self.said_at
                    .entry(name.clone())
                    .or_default()
                    .insert(pattern);
            }
            // Positions of its own: those it was read for may be bound in what it says.
            let own: Vec<String> = free.iter().map(|_| self.each_name()).collect();
            let places: Vec<String> = (places.iter())
                .map(|p| sums::in_rounds(p, &free, &own))
                .collect();
            let position = sums::in_rounds(position, &free, &own);
            let Some((from_any, to)) = told.fits(&places) else {
                continue;
            };
            // It is so wherever it is read: in any round and behind any test.
            let around = (
                std::mem::take(&mut self.rounds),
                std::mem::take(&mut self.position),
                std::mem::take(&mut self.guards),
            );
            self.far = *far;
            let item: Vec<String> = places.iter().chain([&position]).cloned().collect();
            let known = self.known_at(name, &item);
            let said = self.said_of(&told, &position, &own, (&from_any, &to), known.clone());
            self.far = 0;
            (self.rounds, self.position, self.guards) = around;
            // All positions it reads are to be those it was read for.
            let Some(said) = said.filter(|said| sums::outer(said).is_empty()) else {
                self.no_end = true;
                continue;
            };
            if *far > RULES_READ {
                self.flat_ends(&told, &item, &own, &said);
                continue;
            }
            let before = self.stated_at.get(&said).copied();
            let still = |at: &usize| (self.extra.get(*at)).is_some_and(|fact| fact.said == said);
            let at = before.filter(still).unwrap_or(self.extra.len());
            if at == self.extra.len() {
                self.learn(said.clone());
                self.extra[at].from = *from;
                self.stated_at.insert(said.clone(), at);
            }
            if let Some(told) = self.to_tell.get_mut(k) {
                told.said.insert(key.clone(), (at, said));
            }
        }
    }

    /// What makes the item at `position` of the list of `told` at `places` end, where
    /// each list that is read "for every position" of `free` has one item at most: that
    /// says no more of any position, and an example of it is easily found.
    fn short_ends(
        &mut self,
        told: &Told,
        name: &str,
        (places, position): (&[String], &str),
        free: &[String],
    ) {
        let Some((from, to)) = told.fits(places) else {
            return;
        };
        let mut when: Vec<String> = (told.when.iter())
            .map(|w| sums::in_rounds(w, &from, &to))
            .collect();
        when.push(last_of(position, &sums::in_rounds(&told.count, &from, &to)));
        let first = |text: &str| sums::in_rounds(text, free, &vec!["0".to_string(); free.len()]);
        for (k, name) in free.iter().enumerate() {
            let start = format!("(<= {name} (- ");
            let mut second = vec!["0".to_string(); free.len()];
            second[k] = "1".to_string();
            match when.iter().find(|w| w.starts_with(&start)) {
                Some(last) => {
                    let one = format!("(not {})", sums::in_rounds(last, free, &second));
                    self.short_ends.insert(one);
                }
                None => self.no_short_end = true,
            }
        }
        let places: Vec<String> = places.iter().map(|p| first(p)).collect();
        let Some((from, to)) = told.fits(&places) else {
            self.no_short_end = true;
            return;
        };
        let position = first(position);
        let item: Vec<String> = places.iter().chain([&position]).cloned().collect();
        let known = self.known_at(name, &item);
        let around = std::mem::take(&mut self.no_end);
        self.far = RULES_READ + 1;
        let said = self.said_of(told, &position, &[], (&from, &to), known);
        self.far = 0;
        self.no_short_end |= std::mem::replace(&mut self.no_end, around);
        match said.filter(|said| sums::outer(said).is_empty()) {
            Some(said) => drop(self.short_ends.insert(said)),
            None => self.no_short_end = true,
        }
    }

    /// Where the item at `item` of the list `name` is one of which it is stated already, and
    /// so what is so of its parts too: those need not end. `None` where it never is.
    fn known_at(&self, name: &str, item: &[String]) -> Option<String> {
        let same: Vec<String> = (self.said_at.get(name)?.iter())
            .map(|known| {
                let at = known.iter().zip(item);
                let at = at.filter_map(|(known, at)| Some((known.as_ref()?, at)));
                let at: Vec<String> = at.map(|(known, at)| format!("(= {at} {known})")).collect();
                failing::all_of(&at)
            })
            .collect();
        Some(format!("(or false {})", same.join(" ")))
    }

    /// The same where lists are read "for every position" in one another only `deep` deep:
    /// further in they are empty. `said` is what makes it end in any other way.
    fn flat_ends(&mut self, told: &Told, item: &[String], free: &[String], said: &str) {
        let (position, places) = item.split_last().expect("its own position");
        let last = |name: &str| {
            let (from, to) = told.fits(places)?;
            let start = format!("(<= {name} (- ");
            (told.when.iter())
                .map(|w| sums::in_rounds(w, &from, &to))
                .chain([last_of(position, &sums::in_rounds(&told.count, &from, &to))])
                .find(|w| w.starts_with(&start))
        };
        for deep in 1..=self.flat_ends.len() {
            let flat = free.get(deep).and_then(|inner| {
                let around = &free[..deep];
                let when: Option<Vec<String>> = (around.iter())
                    .map(|name| Some(format!("(<= 0 {name}) {}", last(name)?)))
                    .collect();
                let inner = std::slice::from_ref(inner);
                let first = sums::in_rounds(&last(&inner[0])?, inner, &["0".to_string()]);
                let binders: Vec<String> = around.iter().map(|n| format!("({n} Int)")).collect();
                let (binders, when) = (binders.join(" "), when?.join(" "));
                let flat = format!("(forall ({binders}) (=> (and {when}) (not {first})))");
                sums::outer(&flat).is_empty().then_some(flat)
            });
            self.flat_ends[deep - 1].insert(flat.unwrap_or_else(|| said.to_string()));
        }
    }

    /// What `told` says of the item at `position` of the list at `places`, for every
    /// value of `free`. `None` where that takes a value that nothing is known of.
    fn said_of(
        &mut self,
        told: &Told,
        position: &str,
        free: &[String],
        (from, to): (&[String], &[String]),
        known: Option<String>,
    ) -> Option<String> {
        let here = |text: &str| sums::in_rounds(text, from, to);
        let mut when: Vec<String> = told.when.iter().map(|w| here(w)).collect();
        if told.count != "1" || position != "0" {
            when.push(format!("(<= 0 {position})"));
            when.push(last_of(position, &here(&told.count)));
        }
        // Each level down has all of those above it, so they get one name.
        if free.is_empty() && when.iter().map(String::len).sum::<usize>() > LONG_TERM {
            self.fresh += 1;
            let name = self.constant(&format!("there {}", self.fresh), "Bool", None);
            self.state(format!("(= {name} (and true {}))", when.join(" ")));
            self.there
                .insert(name.clone(), std::mem::replace(&mut when, vec![name]));
        }
        let read = |unit: &mut Self| unit.facts_at(told, position, (from, to), &when, &known);
        let facts = match free.is_empty() {
            true => self.facts_at(told, position, (from, to), &when, &known),
            false => match self.every_item(free, &when, read) {
                (facts, true) => facts,
                (_, false) => return None,
            },
        };
        let said = format!(
            "(=> (and true {}) (and {}))",
            when.join(" "),
            facts.join(" ")
        );
        if free.is_empty() {
            return Some(said);
        }
        let binders: Vec<String> = free.iter().map(|name| format!("({name} Int)")).collect();
        Some(format!("(forall ({}) {said})", binders.join(" ")))
    }

    /// What `told` says of the item at `position`, where what it reads of the positions
    /// `from` is at `to`.
    fn facts_at(
        &mut self,
        told: &Told,
        position: &str,
        (from, to): (&[String], &[String]),
        when: &[String],
        known: &Option<String>,
    ) -> Vec<String> {
        let list = self.moved(told.list, (from, to));
        let item = self.read_only(|unit| unit.item_at(list, &told.ty, position));
        let mut facts = vec!["true".to_string()];
        match &told.of {
            Of::Valid => {
                let around = std::mem::take(&mut self.validating);
                self.when_valid(when.to_vec(), |unit| {
                    unit.valid(&told.ty, &item, &mut facts)
                });
                self.validating = around;
            }
            Of::Equal { with, digits } => {
                let list = self.moved(*with, (from, to));
                let other = self.read_only(|unit| unit.item_at(list, &told.ty, position));
                // Of the parts of these it is said where those are read, and it is
                // written the same from either side.
                let around = std::mem::replace(&mut self.items_compared, vec![told.ty.clone()]);
                let (a, b) = match *with < told.list {
                    true => (&other, &item),
                    false => (&item, &other),
                };
                let same = self.read_only(|unit| unit.equal(&told.ty, a, b, *digits));
                facts.push(same);
                self.items_compared = around;
            }
        }
        if self.far > RULES_READ {
            match self.ends_here(&told.ty, &item, END_FIELDS) {
                Some(ends) => facts.push(match known {
                    Some(known) => format!("(or {known} {ends})"),
                    None => ends,
                }),
                None => self.no_end = true,
            }
        }
        facts
    }

    /// What the items of the list `name` are named by: its name, or a short one, as
    /// that of a list in the items of a list has all of those around it.
    pub(super) fn items_name(&mut self, name: &str) -> String {
        if name.len() < LONG_TERM {
            return format!("{name}[]");
        }
        let next = self.short_names.len();
        let short =
            (self.short_names.entry(name.to_string())).or_insert_with(|| format!("items {next}[]"));
        short.clone()
    }

    /// What makes an example of the solver one that can be made, as far as nothing is
    /// stated of the parts of parts that rules read on to: that they end there.
    fn say_ends(&mut self) {
        for wanted in std::mem::take(&mut self.further) {
            self.tell_now(&wanted);
        }
    }

    /// Whether rules read on to items of which nothing is stated.
    pub(super) fn goes_on_reading(&self) -> bool {
        !self.further.is_empty()
    }

    /// `answer`, what the solver gave for `obligation`, where it has no proof: an example of
    /// values that can be made, those of one that ends, if there is one. `ended` is this
    /// unit with what that takes, once an answer asked for it.
    pub(super) fn that_ends(
        &self,
        ended: &OnceCell<Self>,
        (index, assumed, obligation): (usize, &[String], &Obligation),
        answer: Answer,
    ) -> Answer {
        let on = !self.further.is_empty() && !self.kept_called && !self.lists_compared;
        if !on || !matches!(answer, Answer::Broken(_)) {
            return answer;
        }
        let ended = ended.get_or_init(|| {
            let mut unit = self.clone();
            unit.say_ends();
            unit
        });
        match ended.flat_ends[0].is_empty() && !ended.no_end {
            true => answer,
            false => ended.solve_ended(&ended.script(index, assumed, obligation)),
        }
    }

    /// An example that breaks `script` and ends: with short lists, or else with
    /// lists in lists that are not deep.
    fn solve_ended(&self, script: &str) -> Answer {
        let with = |ends: &BTreeSet<String>| {
            let mut script = script.to_string();
            ends.iter().for_each(|ends| {
                let _ = writeln!(script, "(assert {ends})");
            });
            solve_sums(&script, &self.sums)
        };
        let short = (!self.no_short_end).then_some(&self.short_ends);
        let flat = self.flat_ends.iter().filter(|_| !self.no_end);
        (short.into_iter().chain(flat))
            .map(with)
            .find(|answer| matches!(answer, Answer::Broken(_)))
            .unwrap_or(Answer::Unknown)
    }

    /// That `value`, of type `ty`, holds no part that holds one of its own type again;
    /// `None` where it always does, through `fields` fields.
    fn ends_here(&mut self, ty: &Ty, value: &Sym, fields: usize) -> Option<String> {
        if !self.goes_on(ty, &mut Vec::new(), &mut HashSet::new()) {
            return Some("true".to_string());
        }
        match (ty, value) {
            (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => {
                self.ends_here(base, value, fields)
            }
            (Ty::Option(_), Sym::Option { some, .. }) => Some(format!("(not {some})")),
            (Ty::List(_), Sym::Items(count, _)) => Some(format!("(= {count} 0)")),
            (Ty::List(of), Sym::List(items)) => {
                let ends: Option<Vec<String>> = (items.iter())
                    .map(|item| self.ends_here(of, item, fields))
                    .collect();
                Some(failing::all_of(&ends?))
            }
            (Ty::Choice(choice), Sym::Choice { tag, .. }) => {
                let cases = self.choice(choice).typed.clone();
                let ends: Vec<String> = (cases.iter().enumerate())
                    .filter(|(_, case)| !self.goes_on(case, &mut Vec::new(), &mut HashSet::new()))
                    .map(|(k, _)| format!("(= {tag} {k})"))
                    .collect();
                (!ends.is_empty()).then(|| format!("(or false {})", ends.join(" ")))
            }
            (Ty::ValueRef(_), Sym::Record(index, held)) if fields > 0 => {
                let types = self.program.value_fields[*index].clone();
                let mut ends = Vec::new();
                for (k, (ty, held)) in types.iter().zip(held).enumerate() {
                    let boxed = self.program.boxed.field(*index, k);
                    let part = self.read_only(|unit| unit.read_field(*index, k, held));
                    let ty = if boxed { Boxed::item_type(ty) } else { ty };
                    ends.push(self.ends_here(ty, &part, fields - 1)?);
                }
                Some(failing::all_of(&ends))
            }
            _ => None,
        }
    }

    /// Whether a value of type `ty` may hold one that holds one of its own type.
    fn goes_on<'t>(
        &'t self,
        ty: &'t Ty,
        inside: &mut Vec<&'t str>,
        ends: &mut HashSet<&'t str>,
    ) -> bool {
        let (name, parts): (Option<&str>, Vec<&Ty>) = match ty {
            Ty::Refined { base, .. } | Ty::Identity { base, .. } => (None, vec![&**base]),
            Ty::Option(of) | Ty::List(of) => (None, vec![&**of]),
            Ty::Choice(name) if name.starts_with("function(") => return false,
            Ty::ValueRef(name) | Ty::Choice(name) if ends.contains(&**name) => return false,
            Ty::ValueRef(name) => {
                let fields = &self.program.value_fields[self.value_index(name)];
                (Some(name), fields.iter().collect())
            }
            Ty::Choice(name) => (Some(name), self.choice(name).typed.iter().collect()),
            _ => return false,
        };
        let Some(name) = name else {
            return parts
                .into_iter()
                .any(|part| self.goes_on(part, inside, ends));
        };
        if inside.contains(&name) {
            return true;
        }
        inside.push(name);
        let on = parts
            .into_iter()
            .any(|part| self.goes_on(part, inside, ends));
        inside.pop();
        if !on {
            ends.insert(name);
        }
        on
    }

    /// `read`, for which nothing is to be stated of the items it reads.
    pub(super) fn read_only<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let around = std::mem::replace(&mut self.unnoted, true);
        let out = read(self);
        self.unnoted = around;
        out
    }

    /// The list that `list` is where the positions `from` are `to`.
    fn moved(&mut self, list: usize, (from, to): (&[String], &[String])) -> usize {
        let moves = from.iter().zip(to).filter(|(from, to)| from != to);
        moves.fold(list, |list, (from, to)| {
            self.renamed_list(list, from, to, 0)
        })
    }

    /// Reads with `valid` what is taken to be so `when` all of these are: also
    /// of the parts read later.
    pub(super) fn when_valid<T>(
        &mut self,
        when: Vec<String>,
        read: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let around = self.valid_when.replace(when);
        let out = read(self);
        self.valid_when = around;
        self.tell_wanted();
        out
    }

    /// `read`, which says what is so where `cond` is.
    pub(super) fn valid_where<T>(&mut self, cond: String, read: impl FnOnce(&mut Self) -> T) -> T {
        let Some(when) = &mut self.valid_when else {
            return read(self);
        };
        when.push(cond);
        let out = read(self);
        (self.valid_when.as_mut().expect("still read")).pop();
        out
    }
}

impl Told {
    /// What the positions that stand for any are, where the list is at `places`.
    fn fits(&self, places: &[String]) -> Option<(Vec<String>, Vec<String>)> {
        let (mut from, mut to): (Vec<String>, Vec<String>) = (Vec::new(), Vec::new());
        if self.places.len() != places.len() {
            return None;
        }
        for (any, place) in self.places.iter().zip(places) {
            match from.iter().position(|name| name == any) {
                Some(k) if to[k] != *place => return None,
                Some(_) => {}
                None if any.starts_with("|each ") => {
                    from.push(any.clone());
                    to.push(place.clone());
                }
                None if any != place => return None,
                None => {}
            }
        }
        Some((from, to))
    }
}
