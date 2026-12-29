//! Values that contain themselves (SPEC.md §5.3, §7.65).
//!
//! What the proofs know of a value is written out part by part, which for a
//! value that contains itself would have no end. So a part that leads back to
//! the value it is in is read as a list of exactly one item: what is known of
//! the item is only written out where something reads it, as the items of any
//! other list. The parts stay what they are for the rest of the compiler: this
//! is only how the proofs hold them.

use super::*;
use entia_check::run::Boxed;

/// What is known of a part of a value that is valid, for where it is read:
/// its type, and when the value has it.
#[derive(Debug, Clone)]
pub(super) struct Told {
    ty: Ty,
    when: Vec<String>,
    /// What was stated of it, and its place among all that is stated.
    said: Option<(usize, String)>,
}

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

/// The type of the one item of a part that is held as a list.
pub(super) fn item_type(ty: &Ty) -> &Ty {
    match ty {
        Ty::List(of) => of,
        other => unreachable!("a part that leads back, not {other:?}"),
    }
}

/// `part` as the list of one item that a value holds it as.
pub(super) fn as_one(part: Sym) -> Sym {
    Sym::List(Rc::new(vec![part]))
}

/// The part `held`, of the type `ty` it is held as, for what is written of it:
/// `one`, a list of one item, is that item, and none where it is not written out.
pub(super) fn written<'s>(one: bool, ty: &'s Ty, held: &'s Sym) -> Option<(&'s Ty, &'s Sym)> {
    match held {
        _ if !one => Some((ty, held)),
        Sym::List(items) => items.first().map(|item| (item_type(ty), item)),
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
        let ty = item_type(ty);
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
            let part = self.any(item_type(ty), name, show);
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
        let ty = item_type(ty);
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
        if let (Some(when), 0, ListDef::Named(name, places)) =
            (&self.valid_when, self.bound, &self.lists[list])
        {
            let told = Told {
                ty: ty.clone(),
                when: when.clone(),
                said: None,
            };
            self.to_tell.insert((name.clone(), places.clone()), told);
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

    /// States what is so of the one item of the list `name` in the items at
    /// `places`, which is being read, where it is in a value that is valid.
    pub(super) fn tell(&mut self, name: &str, places: &[String], item: &Sym) {
        if self.to_tell.is_empty() || self.bound > 0 || self.valid_when.is_some() {
            return;
        }
        let key = (name.to_string(), places.to_vec());
        let Some(told) = self.to_tell.get(&key).cloned() else {
            return;
        };
        let stated = |(at, said): &(usize, String)| {
            (self.extra.get(*at)).is_some_and(|fact| fact.said == *said)
        };
        if told.said.as_ref().is_some_and(stated) {
            return;
        }
        let mut facts = vec!["true".to_string()];
        self.when_valid(told.when.clone(), |unit| {
            unit.valid(&told.ty, item, &mut facts)
        });
        let said = format!(
            "(=> (and true {}) (and {}))",
            told.when.join(" "),
            facts.join(" ")
        );
        let at = self.extra.len();
        self.learn(said.clone());
        if let Some(told) = self.to_tell.get_mut(&key) {
            told.said = Some((at, said));
        }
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
