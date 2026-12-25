//! How many entities of a list are in each combination of states, as far as
//! the state checker ([`crate::states`]) knows. Two of these are compared
//! for every line it runs, so the numbers are kept side by side as bits.

use crate::states::Tags;
use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// How many entities there may be, as a set of numbers: none, one, more.
pub type Number = u8;
pub const NONE: Number = 1;
pub const ONE: Number = 2;
pub const MORE: Number = 4;
pub const ANY: Number = NONE | ONE | MORE;

/// The number of two groups of entities together.
pub fn sum(a: Number, b: Number) -> Number {
    let each = |n: Number| {
        [NONE, ONE, MORE]
            .into_iter()
            .filter(move |one| n & one != 0)
    };
    each(a)
        .flat_map(|a| {
            each(b).map(move |b| match (a, b) {
                (NONE, n) | (n, NONE) => n,
                _ => MORE,
            })
        })
        .fold(0, |all, one| all | one)
}

/// The combinations of states of one list, each with its place in every
/// [`Counts`] of it.
#[derive(Debug, Default)]
pub struct Kinds(RefCell<(HashMap<Tags, usize>, Vec<Tags>)>);

impl Kinds {
    fn known(&self, tags: &Tags) -> Option<usize> {
        self.0.borrow().0.get(tags).copied()
    }

    fn place(&self, tags: &Tags) -> usize {
        if let Some(place) = self.known(tags) {
            return place;
        }
        let (places, all) = &mut *self.0.borrow_mut();
        places.insert(tags.clone(), all.len());
        all.push(tags.clone());
        all.len() - 1
    }

    fn tags(&self, place: usize) -> Tags {
        self.0.borrow().1[place].clone()
    }
}

/// The bits of one number, and how many numbers a word has.
const BITS: usize = 4;
const WORD: usize = 16;
/// The bit of [`NONE`] in every number of a word.
const NONES: u64 = 0x1111_1111_1111_1111;

/// How many entities may be in each combination of states, whatever the
/// others are; none where nothing was set.
#[derive(Debug, Clone)]
pub struct Counts {
    kinds: Rc<Kinds>,
    /// The numbers by the place of their combination, [`NONE`] turned over,
    /// so that none at all is 0. The last word is not 0.
    words: Vec<u64>,
}

impl PartialEq for Counts {
    fn eq(&self, other: &Counts) -> bool {
        self.words == other.words
    }
}

impl Eq for Counts {}

impl Hash for Counts {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.words.hash(state);
    }
}

impl Counts {
    /// No entity at all.
    pub fn none(kinds: &Rc<Kinds>) -> Counts {
        Counts {
            kinds: kinds.clone(),
            words: Vec::new(),
        }
    }

    pub fn kinds(&self) -> &Rc<Kinds> {
        &self.kinds
    }

    /// The same, leaving none here.
    pub fn take(&mut self) -> Counts {
        let none = Counts::none(&self.kinds);
        std::mem::replace(self, none)
    }

    fn at(&self, place: usize) -> Number {
        let word = self.words.get(place / WORD).copied().unwrap_or(0);
        (word >> (place % WORD * BITS)) as Number & ANY ^ NONE
    }

    fn put(&mut self, place: usize, number: Number) {
        let (word, shift) = (place / WORD, place % WORD * BITS);
        if self.words.len() <= word {
            self.words.resize(word + 1, 0);
        }
        self.words[word] &= !(u64::from(ANY) << shift);
        self.words[word] |= u64::from(number ^ NONE) << shift;
        while self.words.last() == Some(&0) {
            self.words.pop();
        }
    }

    pub fn number(&self, tags: &Tags) -> Number {
        self.kinds.known(tags).map_or(NONE, |place| self.at(place))
    }

    pub fn set(&mut self, tags: &Tags, number: Number) {
        let place = self.kinds.place(tags);
        self.put(place, number);
    }

    pub fn add(&mut self, tags: &Tags, more: Number) {
        self.set(tags, sum(self.number(tags), more));
    }

    /// The combinations of states an entity may be in, with their numbers.
    pub fn iter(&self) -> impl Iterator<Item = (Tags, Number)> {
        (0..self.words.len() * WORD).filter_map(|place| {
            let number = self.at(place);
            (number != NONE).then(|| (self.kinds.tags(place), number))
        })
    }

    /// Whether there may be no entity at all.
    pub fn may_be_none(&self) -> bool {
        self.words.iter().all(|w| w & NONES == 0)
    }

    pub fn is_none(&self) -> bool {
        self.words.is_empty()
    }

    /// How many combinations there is room for.
    pub fn size(&self) -> usize {
        self.words.len() * WORD
    }

    /// How much this says: the numbers there may be, all together.
    pub fn weight(&self) -> u32 {
        self.words.iter().map(|w| (w ^ NONES).count_ones()).sum()
    }

    fn words<'c>(&'c self, other: &'c Counts) -> impl Iterator<Item = (u64, u64)> {
        (0..self.words.len().max(other.words.len())).map(|k| {
            let of = |c: &Counts| c.words.get(k).copied().unwrap_or(0);
            (of(self), of(other))
        })
    }

    /// Whether `other` says all that this does, and maybe more.
    pub fn within(&self, other: &Counts) -> bool {
        (self.words(other)).all(|(a, b)| (a ^ NONES) & !(b ^ NONES) == 0)
    }

    /// What either of the two says.
    pub fn or(&self, other: &Counts) -> Counts {
        Counts {
            kinds: self.kinds.clone(),
            words: (self.words(other))
                .map(|(a, b)| ((a ^ NONES) | (b ^ NONES)) ^ NONES)
                .collect(),
        }
    }

    /// Where the two differ in one number, that with what either says.
    /// `Err` when they differ in more.
    pub fn differs(&self, other: &Counts) -> Result<Option<Counts>, ()> {
        let mut found = None;
        for (k, (a, b)) in self.words(other).enumerate().filter(|(_, (a, b))| a != b) {
            let first = ((a ^ b).trailing_zeros() as usize) / BITS;
            if found.is_some() || (a ^ b) >> (first * BITS) > u64::from(ANY) {
                return Err(());
            }
            found = Some(k * WORD + first);
        }
        Ok(found.map(|place| {
            let mut both = self.clone();
            both.put(place, self.at(place) | other.at(place));
            both
        }))
    }
}
