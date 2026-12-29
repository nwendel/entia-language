//! What tells a `Decimal` from an equal one (SPEC.md §7.30.5).
//!
//! `12.50 = 12.5` is true, and a text shows the first as `12.50` and the second
//! as `12.5`. The proofs read a `Decimal` as its number, so two that are equal
//! there may still give different results to a function. So what the proofs
//! take to be the same wherever it is given to a function (a call of one that
//! is not known, what stands for a list) is told apart by the digits after the
//! point too, and equal numbers say nothing of those.

use super::{Sym, Unit, failing, literal, names_in, parts, quoted};
use entia_check::core::Ty;

/// What stands for the numbers of a list: the same for lists that are equal,
/// whose decimals may be written with other digits.
const NUMBERS: &str = "|the numbers of|";
/// The larger of two numbers of digits.
const LARGER: &str = "|the larger of|";

/// Whether `term` has a sum in it that the proof put together (`Sums::sum`).
fn lost(term: &str) -> bool {
    term.contains("|sum ") || term.contains("(to_real (")
}

impl Unit<'_> {
    /// How many digits after its point the `Decimal` `term` has, as a term: the
    /// same term, or terms the proof finds equal, only where a run has as many.
    /// None where the proof's own rewriting of the number has lost them.
    pub(super) fn digits_of(&mut self, term: &str) -> Option<String> {
        if let Some(digits) = failing::digits(term) {
            return Some(digits.to_string());
        }
        if let Some(added) = self.sums_added.get(term) {
            let bound = names_in(term).iter().any(|n| n.starts_with("|each "));
            return match added.is_some() && !bound {
                true => {
                    let name = quoted(&format!("the digits of {}", term.replace('|', "'")));
                    self.declare_kept(&name, Vec::new, "Int");
                    Some(name)
                }
                false => None,
            };
        }
        if let Some((positions, is)) = self.named_as(term) {
            let is = is.to_string();
            return match positions {
                false => self.digits_of(&is),
                true => None,
            };
        }
        let Some(inside) = parts(term) else {
            return self.digits_function(term, "");
        };
        match inside[..] {
            ["-", of] => self.digits_of(of),
            ["+" | "-", first, ref rest @ ..] => {
                let mut most = self.digits_of(first)?;
                for of in rest {
                    let of = self.digits_of(of)?;
                    most = self.larger(most, of);
                }
                Some(most)
            }
            ["*", a, b] => {
                let (a, b) = (self.digits_of(a)?, self.digits_of(b)?);
                Some(format!("(+ {a} {b})"))
            }
            ["ite", cond, a, b] => {
                let (a, b) = (self.digits_of(a)?, self.digits_of(b)?);
                Some(match a == b {
                    true => a,
                    false => format!("(ite {cond} {a} {b})"),
                })
            }
            [name, ..] => {
                let given = term[1 + name.len()..term.len() - 1].trim();
                self.digits_function(name, given)
            }
            [] => None,
        }
    }

    /// The sum a loop left in a `var` that was `old`: `sum`, for what it `added`.
    /// What is added is put together there as numbers are (`x - x` is nothing),
    /// so another loop may leave the same term with other digits.
    pub(super) fn summed(&mut self, old: &str, sum: &str, added: &[&str]) -> String {
        // A sum put together to a plain number is told from one the program has.
        let term = match lost(sum) {
            true => format!("(+ {old} {sum})"),
            false => format!("(+ {old} {sum} (to_real (+ 0 0)))"),
        };
        let added = added.join(" ");
        match self.sums_added.get_mut(&term) {
            Some(before) if before.as_ref() == Some(&added) => {}
            Some(before) => *before = None,
            None => {
                self.sums_added.insert(term.clone(), Some(added));
            }
        }
        term
    }

    /// Whether the same term as `term` always is a number with the same digits.
    pub(super) fn tells_digits(&self, term: &str) -> bool {
        if let Some(added) = self.sums_added.get(term) {
            return added.is_some();
        }
        if let Some((_, is)) = self.named_as(term) {
            return self.tells_digits(is);
        }
        if !lost(term) && !term.contains("|term ") {
            return true;
        }
        match parts(term).as_deref() {
            Some(["+" | "-" | "*", of @ ..]) => of.iter().all(|of| self.tells_digits(of)),
            // The same test is as true.
            Some(["ite", _, a, b]) => self.tells_digits(a) && self.tells_digits(b),
            Some([name, ..]) => *name != "to_real" && !name.starts_with("|sum "),
            _ => true,
        }
    }

    /// What the name `term` stands for, where it is one that a long term was
    /// given (`Unit::named_term`), and whether positions are given to it.
    fn named_as(&self, term: &str) -> Option<(bool, &str)> {
        let name = match parts(term) {
            Some(parts) => parts[0],
            None => term,
        };
        if !name.starts_with("|term ") {
            return None;
        }
        (self.named.iter().flat_map(|n| &n.definitions))
            .find(|(n, ..)| n == name)
            .map(|(_, positions, _, is)| (!positions.is_empty(), is.as_str()))
    }

    fn larger(&mut self, a: String, b: String) -> String {
        if a == b {
            return a;
        }
        match (literal(&a), literal(&b)) {
            (Some(x), Some(y)) => x.max(y).to_string(),
            _ => {
                self.declare_kept(LARGER, || vec!["Int", "Int"], "Int");
                format!("({LARGER} {a} {b})")
            }
        }
    }

    /// The digits of the value `name` is, or gives for `given`: a function of
    /// its own of the same. Only of what stands for a value a run has.
    fn digits_function(&mut self, name: &str, given: &str) -> Option<String> {
        let known = match self.consts.has(name) {
            true => Some(0),
            false => (self.funs.list.iter())
                .find(|(n, ..)| n == name)
                .map(|(_, arity, _)| *arity),
        };
        let sorts = match known {
            Some(arity) => vec!["Int"; arity],
            None => (self.kept_funs.iter())
                .find(|(n, _, _)| n == name)
                .map(|(_, sorts, _)| sorts.clone())?,
        };
        let digits = quoted(&format!("the digits of {}", name.trim_matches('|')));
        self.declare_kept(&digits, || sorts, "Int");
        Some(match given {
            "" => digits,
            _ => format!("({digits} {given})"),
        })
    }

    pub(super) fn declare_kept(
        &mut self,
        name: &str,
        sorts: impl FnOnce() -> Vec<&'static str>,
        sort: &'static str,
    ) {
        if !self.kept_funs.iter().any(|(n, _, _)| n == name) {
            self.sums.declared(name, sort);
            self.kept_funs.push((name.to_string(), sorts(), sort));
        }
    }

    /// `a = b` for two `Decimal`s, and with `digits` that they are written the
    /// same too.
    pub(super) fn equal_decimals(&mut self, a: &str, b: &str, digits: bool) -> String {
        let equal = format!("(= {a} {b})");
        if !digits || a == b {
            return equal;
        }
        // An example shows the numbers, not how they are written, so none is
        // shown (no `E0310`).
        if failing::digits(a).is_none() || failing::digits(b).is_none() {
            self.lists_compared = true;
        }
        let written = match (self.digits_of(a), self.digits_of(b)) {
            (Some(x), Some(y)) if x == y => return equal,
            (Some(x), Some(y)) => format!("(= {x} {y})"),
            _ => self.unknown("Bool"),
        };
        format!("(and {equal} {written})")
    }

    /// `term` stands for a list: what stands for its numbers.
    pub(super) fn numbers(&mut self, term: &str) -> String {
        self.declare_kept(NUMBERS, || vec!["Int"], "Int");
        format!("({NUMBERS} {term})")
    }

    /// Whether two equal values of type `ty` may be written differently: one
    /// with a `Decimal` in it, at any depth. What a function in it read is
    /// compared by its digits (SPEC.md §7.50.8). `inside` are the types around
    /// it.
    pub(super) fn has_decimal<'t>(&'t self, ty: &'t Ty, inside: &mut Vec<&'t str>) -> bool {
        let parts: Vec<&Ty> = match ty {
            Ty::Decimal => return true,
            Ty::Choice(name) if name.starts_with("function(") => return false,
            Ty::Refined { base, .. }
            | Ty::Identity { base, .. }
            | Ty::Option(base)
            | Ty::List(base) => vec![&**base],
            Ty::ValueRef(name) | Ty::Choice(name) if inside.contains(&&**name) => return false,
            Ty::ValueRef(name) => {
                inside.push(name);
                self.program.value_fields[self.value_index(name)]
                    .iter()
                    .collect()
            }
            Ty::Choice(name) => {
                inside.push(name);
                self.choice(name).cases.iter().collect()
            }
            // Never compared as wholes: `=` takes neither.
            Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Deleted(_) => {
                return true;
            }
            Ty::Function { .. } | Ty::Bool | Ty::Int | Ty::String | Ty::Date | Ty::Instant => {
                return false;
            }
        };
        parts.into_iter().any(|part| self.has_decimal(part, inside))
    }

    /// The type of the parts of `sym`, a value of type `ty`, that `=` compares
    /// one by one.
    pub(super) fn part_types(&self, ty: &Ty, sym: &Sym) -> Vec<Ty> {
        match (ty, sym) {
            (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => self.part_types(base, sym),
            (_, Sym::Record(value, _)) => self.program.value_fields[*value].clone(),
            (Ty::Choice(name), _) => self.choice(name).cases.clone(),
            (Ty::Option(of) | Ty::List(of), _) => vec![(**of).clone()],
            (_, Sym::Entity { entity, .. }) => (self.owner(*entity).fields.iter())
                .map(|f| f.ty.clone())
                .collect(),
            _ => Vec::new(),
        }
    }
}
