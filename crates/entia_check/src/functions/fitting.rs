//! Where a value of one type is expected and one of another type is given
//! (SPEC.md §7.63): one rule says whether it fits, and what then becomes of
//! the value, also of what it holds at any depth. A type that holds a narrower
//! one fits where the same type holding a wider one is expected: a list, an
//! option, a value made from one with type parameters, a choice, and a function,
//! whose parameters go the other way. What has to be proved of it, at any depth,
//! is in [`super::holding`].

use super::kept::Written;
use super::{Given, Instance, Take, take_sides, widens};
use crate::Checker;
use crate::core::{Field, Ty};
use crate::run::{Expr, FnStmt, Function as RunFunction, Places, Refined, Role};
use entia_diagnostics::Span;
use std::collections::HashMap;

/// How a value of one type becomes one of another (SPEC.md §7.63.1).
#[derive(Debug, Clone)]
pub(crate) enum Way {
    /// It is one as it is.
    Same,
    /// It is one where the rules of these refinements hold, outermost last.
    Proved { way: Box<Way>, rules: Vec<usize> },
    /// A side of a combination, outermost first, and then `way`.
    Side { takes: Vec<Take>, way: Box<Way> },
    /// The case of a choice.
    Case {
        choice: String,
        case: usize,
        held: Box<Way>,
    },
    /// The option that holds it.
    Some(Box<Way>),
    /// Of an option of `from`, what it holds, as a `to`.
    Option { from: Ty, to: Ty, held: Box<Way> },
    /// Of a list of `from`, every item, as a `to`.
    List { from: Ty, to: Ty, item: Box<Way> },
    /// Made again by a function of its own: a value made for other types or as
    /// a shape, a choice with other cases, or a function of another type.
    Remade { found: Ty, target: Ty },
}

/// What a value or a function that is remade is made of, each as what is
/// expected.
pub(super) enum Parts {
    /// The fields.
    Value(Vec<Way>),
    /// The cases, each as the whole choice that is expected.
    Choice(Vec<Way>),
    /// The fields that a shape lists, each by its place in the value.
    Shape(Vec<(usize, Way)>),
    /// What it is given and what it gives.
    Function { params: Vec<Way>, result: Box<Way> },
}

/// What a way does to a value, without the types it goes through: two ways
/// from one type to another that are the same route give the same values
/// (SPEC.md §7.63.5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Route {
    Same,
    Side(Vec<Take>, Box<Route>),
    Case(String, usize, Box<Route>),
    Some(Box<Route>),
    Option(Box<Route>),
    List(Box<Route>),
    Value(Vec<Route>),
    /// These fields of a value, as a shape.
    Shape(Vec<(usize, Route)>),
    Function(Vec<Route>, Box<Route>),
    /// Of a choice, for each case.
    Cases(Vec<Route>),
    /// Inside itself: from the one type to the other.
    Again(Ty, Ty),
    /// One and then another, where nothing simpler is known.
    Then(Box<Route>, Box<Route>),
    /// As a function of this type, by a call that no way says.
    By(Ty),
}

impl Route {
    fn all_same(routes: &[Route]) -> bool {
        routes.iter().all(|r| *r == Route::Same)
    }

    fn inside(self, whole: fn(Box<Route>) -> Route) -> Route {
        match self {
            Route::Same => Route::Same,
            route => whole(Box::new(route)),
        }
    }

    fn value(fields: Vec<Route>) -> Route {
        match Self::all_same(&fields) {
            true => Route::Same,
            false => Route::Value(fields),
        }
    }

    fn function(params: Vec<Route>, result: Route) -> Route {
        match Self::all_same(&params) && result == Route::Same {
            true => Route::Same,
            false => Route::Function(params, Box::new(result)),
        }
    }

    fn side(takes: Vec<Take>, route: Route) -> Route {
        match route {
            Route::Side(more, route) => Route::Side([takes, more].concat(), route),
            route => Route::Side(takes, Box::new(route)),
        }
    }

    /// This route and then `next`.
    pub(crate) fn then(self, next: Route) -> Route {
        let both = |a: Vec<Route>, b: Vec<Route>| -> Vec<Route> {
            (a.into_iter().zip(b)).map(|(a, b)| a.then(b)).collect()
        };
        match (self, next) {
            (Route::Same, route) | (route, Route::Same) => route,
            (first, Route::Some(held)) => Route::Some(Box::new(first.then(*held))),
            (first, Route::Case(choice, case, held)) => {
                Route::Case(choice, case, Box::new(first.then(*held)))
            }
            (Route::Side(takes, first), next) => Route::side(takes, first.then(next)),
            (Route::Some(held), Route::Option(next)) => Route::Some(Box::new(held.then(*next))),
            (Route::Option(held), Route::Option(next)) => held.then(*next).inside(Route::Option),
            (Route::List(item), Route::List(next)) => item.then(*next).inside(Route::List),
            (Route::Value(a), Route::Value(b)) => Route::value(both(a, b)),
            (Route::Value(a), Route::Shape(b)) => {
                let each = b.into_iter().map(|(k, b)| (k, a[k].clone().then(b)));
                Route::Shape(each.collect())
            }
            (Route::Shape(a), Route::Shape(b)) => {
                let each = (b.into_iter()).map(|(k, b)| (a[k].0, a[k].1.clone().then(b)));
                Route::Shape(each.collect())
            }
            // What the second is given reaches the first last.
            (Route::Function(a, given), Route::Function(b, gives)) => {
                Route::function(both(b, a), given.then(*gives))
            }
            (Route::Cases(cases), next) => {
                let each = cases.into_iter().map(|case| case.then(next.clone()));
                Route::Cases(each.collect())
            }
            (Route::Case(_, case, held), Route::Cases(mut cases)) => {
                held.then(cases.swap_remove(case))
            }
            (Route::Again(from, _), Route::Again(_, to)) => Route::Again(from, to),
            (first, next) => Route::Then(Box::new(first), Box::new(next)),
        }
    }
}

/// A type that is read as another by a function of its own, somewhere in the
/// program: a function type, a value made for some types, a choice, and a list or
/// an option of which something is proved.
#[derive(Debug, Clone)]
pub(crate) struct Fitted {
    pub(crate) found: Ty,
    pub(crate) target: Ty,
    /// The function of the run form that makes the one of the other.
    pub(crate) function: usize,
    /// Of two function types, the function that calls one of `found` for the
    /// arguments of `target`.
    pub(crate) call: Option<usize>,
    pub(crate) route: Route,
}

/// A function that is given where one of another type is asked for: the
/// function of the run form that calls it.
#[derive(Debug, Clone)]
pub(crate) struct CalledAs {
    of: usize,
    asked: Ty,
    pub(super) function: usize,
    /// The written function that it is, and how that is read.
    pub(super) written: Written,
    pub(super) route: Route,
}

/// The pairs of types that are known to fit, or are being looked at: what
/// holds itself fits where everything else it holds does.
pub(super) type Looked = Vec<(Ty, Ty)>;

/// One question whether a type becomes another: the pairs it came by.
#[derive(Default)]
pub(super) struct Search {
    /// The pairs that are being looked at, or were found to fit.
    pairs: Looked,
    /// The first of them that what is looked at now went back to: what it found holds
    /// only if that pair fits.
    back_to: Option<usize>,
    /// What was found and hangs on no other pair, so that a type that is reached
    /// along many ways is looked at once.
    known: HashMap<(Ty, Ty), Option<Way>>,
}

/// The first of two places that a search went back to.
fn first_of(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

impl Search {
    /// Whether the pair is among those looked at; it is after this.
    fn again(&mut self, pair: &(Ty, Ty)) -> bool {
        match self.pairs.iter().position(|p| p == pair) {
            Some(k) => {
                self.back_to = first_of(self.back_to, Some(k));
                true
            }
            None => {
                self.pairs.push(pair.clone());
                false
            }
        }
    }
}

/// Where a value becomes another: the file and the place in it.
#[derive(Clone, Copy)]
pub(super) struct Place<'p> {
    pub(super) path: &'p str,
    pub(super) span: Span,
    /// Whether what it takes is proved there. Inside a function that makes the
    /// one of the other it was, where that is called.
    pub(super) proves: bool,
}

impl Parts {
    pub(super) fn ways(&self) -> Vec<&Way> {
        match self {
            Parts::Value(ways) | Parts::Choice(ways) => ways.iter().collect(),
            Parts::Shape(ways) => ways.iter().map(|(_, way)| way).collect(),
            Parts::Function { params, result } => params.iter().chain([&**result]).collect(),
        }
    }
}

impl Way {
    fn proved(self, rules: Vec<usize>) -> Way {
        match self {
            way if rules.is_empty() => way,
            Way::Proved { way, rules: before } => Way::Proved {
                way,
                rules: [before, rules].concat(),
            },
            way => Way::Proved {
                way: Box::new(way),
                rules,
            },
        }
    }
}

impl<'a> Checker<'a> {
    /// How a value of type `found` becomes one of `target`, if it can.
    pub(crate) fn way(&self, found: &Ty, target: &Ty) -> Option<Way> {
        self.way_in(found, target, &mut Search::default())
    }

    /// Whether a value of type `found` may be given where `target` is
    /// expected, if need be with rules to prove (SPEC.md §7.23.3).
    pub(crate) fn becomes(&self, found: &Ty, target: &Ty) -> bool {
        self.way(found, target).is_some()
    }

    /// Whether it may in a way that does not go through one of these choices.
    pub(super) fn becomes_beside(&self, found: &Ty, target: &Ty, choices: &[String]) -> bool {
        self.reaches(
            found,
            target,
            choices,
            &mut Vec::new(),
            &mut Search::default(),
        )
    }

    /// The same, for the ways through the cases of choices that lead back to
    /// themselves: whether there is any. `seen` are the pairs asked already, so
    /// each is asked once, however many ways lead to it.
    fn reaches(
        &self,
        found: &Ty,
        target: &Ty,
        beside: &[String],
        seen: &mut Looked,
        looked: &mut Search,
    ) -> bool {
        if beside.is_empty() && seen.is_empty() || self.right_in(target).is_empty() {
            return self.way_in(found, target, looked).is_some();
        }
        if self.narrowing(found, target).is_some() || self.side_way(found, target, looked).is_some()
        {
            return true;
        }
        if let Ty::Refined { base, .. } = found
            && self.reaches(base, target, beside, seen, looked)
        {
            return true;
        }
        match target {
            Ty::Choice(choice) => {
                let pair = (found.clone(), target.clone());
                if beside.contains(choice) || seen.contains(&pair) {
                    return false;
                }
                seen.push(pair);
                self.case_of(found, choice).is_some()
                    || self.remade_way(found, target, looked).is_some()
                    || (self.choice_cases(choice).iter().flatten())
                        .any(|case| self.reaches(found, case, beside, seen, looked))
            }
            Ty::Option(inner) => {
                self.reaches(found, inner, beside, seen, looked)
                    || matches!(found, Ty::Option(from)
                        if self.way_in(from, inner, looked).is_some())
            }
            Ty::Refined { base, .. } => self.reaches(found, base, beside, seen, looked),
            _ => self.way_in(found, target, looked).is_some(),
        }
    }

    /// The choices that a value of type `ty` may be, or hold right away: not
    /// those of the items of a list or the fields of a value.
    fn right_in(&self, ty: &Ty) -> Vec<String> {
        match ty {
            Ty::Choice(choice) if !self.is_state(choice) => vec![choice.clone()],
            Ty::Option(of) | Ty::Refined { base: of, .. } => self.right_in(of),
            _ => Vec::new(),
        }
    }

    /// Whether a value of type `ty` may be the choice `choice`, or hold one, as
    /// one of its cases or a case of those.
    pub(super) fn leads_back(&self, ty: &Ty, choice: &str) -> bool {
        let (mut seen, mut next) = (Vec::new(), self.right_in(ty));
        while let Some(of) = next.pop() {
            if of == choice {
                return true;
            }
            if !seen.contains(&of) {
                let cases = self.choice_cases(&of);
                next.extend(cases.iter().flatten().flat_map(|case| self.right_in(case)));
                seen.push(of);
            }
        }
        false
    }

    /// Whether it may without anything to prove, as what a type holds must.
    pub(crate) fn fits_as_held(&self, found: &Ty, target: &Ty) -> bool {
        (self.way(found, target)).is_some_and(|way| !self.proves(&way))
    }

    /// Whether something is to be proved of what becomes another this way.
    pub(super) fn proves(&self, way: &Way) -> bool {
        self.any_way(
            way,
            &|way| matches!(way, Way::Proved { .. }),
            &mut Vec::new(),
        )
    }

    /// Whether a function of the run form is made for it.
    pub(super) fn remakes(&self, way: &Way) -> bool {
        let made = |way: &Way| match way {
            Way::Remade { found, target } => self.as_shape(found, target).is_none(),
            Way::Option { .. } | Way::List { .. } => self.proves(way),
            _ => false,
        };
        self.any_way(way, &made, &mut Vec::new())
    }

    /// Whether a list is made again on the way, item by item.
    pub(super) fn item_by_item(&self, way: &Way) -> bool {
        let made = |way: &Way| match way {
            Way::List { item, .. } => !matches!(**item, Way::Same) && !self.proves(way),
            _ => false,
        };
        self.any_way(way, &made, &mut Vec::new())
    }

    /// Whether `such` is so of the way or of one inside it.
    pub(super) fn any_way(
        &self,
        way: &Way,
        such: &dyn Fn(&Way) -> bool,
        looked: &mut Looked,
    ) -> bool {
        such(way)
            || match way {
                Way::Same => false,
                Way::Proved { way: held, .. }
                | Way::Side { way: held, .. }
                | Way::Case { held, .. }
                | Way::Some(held)
                | Way::Option { held, .. }
                | Way::List { item: held, .. } => self.any_way(held, such, looked),
                Way::Remade { found, target } => {
                    let pair = (found.clone(), target.clone());
                    if looked.contains(&pair) {
                        return false;
                    }
                    looked.push(pair);
                    (self.parts(found, target)).is_some_and(|parts| {
                        (parts.ways().iter()).any(|way| self.any_way(way, such, looked))
                    })
                }
            }
    }

    /// Whether every value of type `small` is one of `large` too, or is read
    /// as one wherever one is expected (SPEC.md §7.29.2).
    pub(crate) fn is_one_of(&self, small: &Ty, large: &Ty) -> bool {
        widens(small, large) || (self.way(small, large)).is_some_and(|way| Self::only_reads(&way))
    }

    fn only_reads(way: &Way) -> bool {
        match way {
            Way::Same => true,
            Way::Side { way: held, .. }
            | Way::Option { held, .. }
            | Way::List { item: held, .. } => Self::only_reads(held),
            Way::Proved { .. } | Way::Case { .. } | Way::Some(_) | Way::Remade { .. } => false,
        }
    }

    fn way_in(&self, found: &Ty, target: &Ty, looked: &mut Search) -> Option<Way> {
        // Only these are made of others that can be reached along many ways.
        if !matches!(
            target,
            Ty::Choice(_) | Ty::ValueRef(_) | Ty::Function { .. }
        ) {
            return self.find_way(found, target, &[], looked);
        }
        let pair = (found.clone(), target.clone());
        if let Some(known) = looked.known.get(&pair) {
            return known.clone();
        }
        let (before, around) = (looked.pairs.len(), looked.back_to.take());
        let way = self.find_way(found, target, &[], looked);
        let back_to = looked.back_to.filter(|k| *k < before);
        if back_to.is_none() {
            looked.known.insert(pair, way.clone());
        }
        looked.back_to = first_of(around, back_to);
        way
    }

    /// The way that does not go through one of the choices `beside`, where there
    /// is one ([`Self::reaches`]).
    fn way_beside(
        &self,
        found: &Ty,
        target: &Ty,
        beside: &[String],
        looked: &mut Search,
    ) -> Option<Way> {
        match beside.is_empty() {
            true => self.way_in(found, target, looked),
            false if !self.reaches(found, target, beside, &mut Vec::new(), looked) => None,
            false => self.find_way(found, target, beside, looked),
        }
    }

    fn find_way(
        &self,
        found: &Ty,
        target: &Ty,
        beside: &[String],
        looked: &mut Search,
    ) -> Option<Way> {
        if let Some(rules) = self.narrowing(found, target) {
            return Some(Way::Same.proved(rules));
        }
        // A combination where one of its sides is expected (SPEC.md §7.31.4).
        if let Some((takes, way)) = self.side_way(found, target, looked) {
            return Some(Way::Side {
                takes,
                way: Box::new(way),
            });
        }
        // Refinements of one base that do not fit are siblings (SPEC.md §7.23.3).
        if let (Ty::Refined { .. } | Ty::Identity { .. }, _) | (_, Ty::Identity { .. }) =
            (found, target)
            && !matches!(target, Ty::List(_) | Ty::Option(_) | Ty::Function { .. })
            && found.erased() == target.erased()
        {
            return None;
        }
        // A case where its choice is expected, or a choice with fewer cases
        // (SPEC.md §7.29.4, §7.63.1).
        if let Ty::Choice(choice) = target {
            if let Some(case) = self.case_of(found, choice) {
                return Some(Way::Case {
                    choice: choice.clone(),
                    case,
                    held: Box::new(Way::Same),
                });
            }
            if let Some(way) = self.remade_way(found, target, looked) {
                return Some(way);
            }
            if let Some((case, held)) = self.case_way(found, choice, beside, looked) {
                return Some(Way::Case {
                    choice: choice.clone(),
                    case,
                    held: Box::new(held),
                });
            }
        }
        // The option that holds it (SPEC.md §7.17.5).
        if let Ty::Option(inner) = target
            && let Some(held) = self.way_beside(found, inner, beside, looked)
        {
            return Some(Way::Some(Box::new(held)));
        }
        match (found, target) {
            (Ty::Option(from), Ty::Option(to)) => {
                let held = Box::new(self.way_in(from, to, looked)?);
                Some(Way::Option {
                    from: (**from).clone(),
                    to: (**to).clone(),
                    held,
                })
            }
            (Ty::List(from), Ty::List(to)) => {
                let item = Box::new(self.way_in(from, to, looked)?);
                Some(Way::List {
                    from: (**from).clone(),
                    to: (**to).clone(),
                    item,
                })
            }
            (Ty::ValueRef(_), Ty::ValueRef(_)) | (Ty::Function { .. }, Ty::Function { .. }) => {
                self.remade_way(found, target, looked)
            }
            // One of a refinement is one of its base.
            (Ty::Refined { base, .. }, _) => self.way_beside(base, target, beside, looked),
            // What becomes one of the base, and then keeps the rules.
            (_, Ty::Refined { name, base }) => {
                let way = self.way_beside(found, base, beside, looked)?;
                Some(way.proved(vec![self.refinement_index(name)]))
            }
            _ => None,
        }
    }

    /// The way of what is made of parts, where each becomes what is expected
    /// of it: what holds itself does where everything else in it does.
    fn remade_way(&self, found: &Ty, target: &Ty, looked: &mut Search) -> Option<Way> {
        let pair = (found.clone(), target.clone());
        let before = looked.pairs.len();
        if !looked.again(&pair) && self.parts_in(found, target, looked).is_none() {
            looked.pairs.truncate(before);
            return None;
        }
        Some(Way::Remade {
            found: found.clone(),
            target: target.clone(),
        })
    }

    /// The case of `choice` that a value of type `found` becomes, and how
    /// (SPEC.md §7.29.4) where it is of none: the only one that takes it. A case
    /// that leads back to the choice takes what it does without that: a way to
    /// become the choice does not go through the choice.
    fn case_way(
        &self,
        found: &Ty,
        choice: &str,
        beside: &[String],
        looked: &mut Search,
    ) -> Option<(usize, Way)> {
        let own = [choice.to_string()];
        let mut takes = Vec::new();
        for (case, ty) in self.choice_cases(choice).into_iter().enumerate() {
            let Some(ty) = ty else { continue };
            if !self.leads_back(&ty, choice) {
                let way = self.way_in(found, &ty, looked);
                takes.extend(way.map(|way| (case, ty, Some(way))));
            } else if self.reaches(found, &ty, &own, &mut Vec::new(), looked) {
                takes.push((case, ty, None));
            }
        }
        match (takes.pop(), takes.is_empty()) {
            (Some((case, _, Some(way))), true) => Some((case, way)),
            // It goes through each choice once at most, so it has an end.
            (Some((case, ty, None)), true) => {
                let beside = [beside, &own].concat();
                Some((case, self.way_beside(found, &ty, &beside, looked)?))
            }
            _ => None,
        }
    }

    /// The first side of a combination that fits where `target` is expected,
    /// also through a side that is a combination itself (SPEC.md §7.31.4).
    fn side_way(&self, found: &Ty, target: &Ty, looked: &mut Search) -> Option<(Vec<Take>, Way)> {
        for (take, side) in self.sides_of(found) {
            if let Some(rules) = self.narrowing(&side, target) {
                return Some((vec![take], Way::Same.proved(rules)));
            }
            // A value for other types; an option or a choice takes the
            // combination itself.
            if let (Ty::ValueRef(_), Ty::ValueRef(_)) | (Ty::List(_), Ty::List(_)) = (&side, target)
                && let Some(way) = self.way_in(&side, target, looked)
            {
                return Some(match way {
                    Way::Side { takes, way } => ([vec![take], takes].concat(), *way),
                    way => (vec![take], way),
                });
            }
            if let Some((rest, way)) = self.side_way(&side, target, looked) {
                return Some(([vec![take], rest].concat(), way));
            }
        }
        None
    }

    /// A combination of type `found` as the side `target`, and how that is
    /// taken (SPEC.md §7.31.5); `None` when no side fits.
    pub(super) fn as_side_way(&self, found: &Ty, target: &Ty) -> Option<Way> {
        let (takes, way) = self.side_way(found, target, &mut Search::default())?;
        Some(Way::Side {
            takes,
            way: Box::new(way),
        })
    }

    /// What a value or a function of type `found` is made of, as what `target`
    /// is made of; `None` where one of them does not fit.
    pub(super) fn parts(&self, found: &Ty, target: &Ty) -> Option<Parts> {
        let mut looked = Search::default();
        looked.again(&(found.clone(), target.clone()));
        self.parts_in(found, target, &mut looked)
    }

    fn parts_in(&self, found: &Ty, target: &Ty, looked: &mut Search) -> Option<Parts> {
        match (found, target) {
            // A shape is fit by the fields it lists (SPEC.md §7.18.3).
            (Ty::ValueRef(own), Ty::ValueRef(shape)) if self.is_fit_by_fields(shape) => {
                let (own, shape) = (
                    self.declared.get(own.as_str())?,
                    self.declared.get(shape.as_str())?,
                );
                let fields = (shape.decl.fields.iter())
                    .map(|asked| {
                        let own = &own.decl.fields;
                        let index = own.iter().position(|f| f.name.text == asked.name.text)?;
                        let (own, asked) =
                            (self.resolve(&own[index].ty)?, self.resolve(&asked.ty)?);
                        Some((index, self.way_in(&own, &asked, looked)?))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(Parts::Shape(fields))
            }
            (Ty::ValueRef(a), Ty::ValueRef(b)) => {
                let (from, of) = self.made_parts(a)?;
                let (to, _) = self.made_parts(b)?;
                if from != to || of.is_empty() {
                    return None;
                }
                let (a, b) = (
                    self.declared.get(a.as_str())?,
                    self.declared.get(b.as_str())?,
                );
                let fields = (a.decl.fields.iter().zip(&b.decl.fields))
                    .map(|(a, b)| self.way_in(&self.resolve(&a.ty)?, &self.resolve(&b.ty)?, looked))
                    .collect::<Option<Vec<Way>>>()?;
                Some(Parts::Value(fields))
            }
            // A state is of its own `state`.
            (Ty::Choice(own), Ty::Choice(choice))
                if !self.is_state(own) && !self.is_state(choice) =>
            {
                let cases = (self.choice_cases(own).iter())
                    .map(|case| self.way_in(case.as_ref()?, target, looked))
                    .collect::<Option<Vec<Way>>>()?;
                (!cases.is_empty()).then_some(Parts::Choice(cases))
            }
            (
                Ty::Function { params, result },
                Ty::Function {
                    params: given,
                    result: asked,
                },
            ) if params.len() == given.len() => {
                let params = (params.iter().zip(given))
                    .map(|(own, given)| self.way_in(given, own, looked))
                    .collect::<Option<Vec<Way>>>()?;
                let result = Box::new(self.way_in(result, asked, looked)?);
                Some(Parts::Function { params, result })
            }
            _ => None,
        }
    }

    /// The route from `found` to `target`; `None` where it does not fit.
    pub(super) fn route(&self, found: &Ty, target: &Ty) -> Option<Route> {
        let way = self.way(found, target)?;
        Some(self.route_of(&way, &mut Vec::new()))
    }

    fn route_of(&self, way: &Way, inside: &mut Looked) -> Route {
        match way {
            Way::Same => Route::Same,
            Way::Proved { way, .. } => self.route_of(way, inside),
            Way::Side { takes, way } => Route::side(takes.clone(), self.route_of(way, inside)),
            Way::Case { choice, case, held } => {
                Route::Case(choice.clone(), *case, Box::new(self.route_of(held, inside)))
            }
            Way::Some(held) => Route::Some(Box::new(self.route_of(held, inside))),
            Way::Option { held, .. } => self.route_of(held, inside).inside(Route::Option),
            Way::List { item, .. } => self.route_of(item, inside).inside(Route::List),
            Way::Remade { found, target } => {
                let pair = (found.clone(), target.clone());
                if inside.contains(&pair) {
                    return Route::Again(pair.0, pair.1);
                }
                inside.push(pair);
                let route = match self.parts(found, target) {
                    Some(Parts::Value(fields)) => {
                        Route::value(fields.iter().map(|w| self.route_of(w, inside)).collect())
                    }
                    Some(Parts::Choice(cases)) => {
                        Route::Cases(cases.iter().map(|w| self.route_of(w, inside)).collect())
                    }
                    Some(Parts::Shape(fields)) => {
                        let fields = fields.iter().map(|(k, w)| (*k, self.route_of(w, inside)));
                        Route::Shape(fields.collect())
                    }
                    Some(Parts::Function { params, result }) => {
                        let params = params.iter().map(|w| self.route_of(w, inside)).collect();
                        Route::function(params, self.route_of(&result, inside))
                    }
                    None => Route::Again(found.clone(), target.clone()),
                };
                inside.pop();
                route
            }
        }
    }

    /// `of` made what `way` says, at `place`.
    pub(super) fn follow(&mut self, place: Place<'_>, way: &Way, of: Expr) -> Expr {
        match way {
            Way::Same => of,
            Way::Proved { way, rules } => {
                let of = self.follow(place, way, of);
                match place.proves {
                    true => self.refine(place.span, of, rules.clone()),
                    false => of,
                }
            }
            Way::Side { takes, way } => {
                let of = take_sides(of, takes.clone());
                self.follow(place, way, of)
            }
            Way::Case { choice, case, held } => {
                let of = Box::new(self.follow(place, held, of));
                Expr::Case {
                    choice: self.choice_index(choice),
                    case: *case,
                    of,
                }
            }
            Way::Some(held) => Expr::Some(Box::new(self.follow(place, held, of))),
            // What it holds is proved where the function that makes the one of
            // the other is called.
            Way::Option { from, to, .. } if place.proves && self.proves(way) => {
                let whole = |ty: &Ty| Ty::Option(Box::new(ty.clone()));
                self.made_as(place, &whole(from), &whole(to), of)
            }
            Way::List { from, to, .. } if place.proves && self.proves(way) => {
                let whole = |ty: &Ty| Ty::List(Box::new(ty.clone()));
                self.made_as(place, &whole(from), &whole(to), of)
            }
            Way::Option { from, to, held } => {
                let option = || Box::new(Expr::Param(0));
                let held = self.follow(place, held, Expr::Held(option()));
                // It is the same option where nothing is made of what it holds.
                if held == Expr::Held(option()) {
                    return of;
                }
                let ty = Ty::Option(Box::new(from.erased()));
                Expr::Once {
                    of: Box::new(of),
                    item: Box::new(Expr::Choose {
                        cond: Box::new(Expr::Not(Box::new(Expr::IsNone(option())))),
                        then: Box::new(Expr::Some(Box::new(held))),
                        otherwise: Box::new(Expr::None { of: to.erased() }),
                    }),
                    ty,
                }
            }
            Way::List { from, to, item } => match self.follow(place, item, Expr::Param(0)) {
                Expr::Param(0) => of,
                item => Expr::ListMap {
                    from: from.erased(),
                    to: to.erased(),
                    of: Box::new(of),
                    item: Box::new(item),
                },
            },
            Way::Remade { found, target } => match self.as_shape(found, target) {
                Some((shape, fields)) => Expr::Shape {
                    of: Box::new(of),
                    shape,
                    fields,
                },
                None => self.made_as(place, found, target, of),
            },
        }
    }

    /// The fields of a `found` that are those of the shape `target` as they are,
    /// where all are.
    fn as_shape(&self, found: &Ty, target: &Ty) -> Option<(usize, Vec<usize>)> {
        let (Ty::ValueRef(shape), Some(Parts::Shape(fields))) = (target, self.parts(found, target))
        else {
            return None;
        };
        let fields = (fields.into_iter())
            .map(|(field, way)| matches!(way, Way::Same).then_some(field))
            .collect::<Option<_>>()?;
        Some((self.value_index(shape), fields))
    }

    /// Whether `name` is a shape that a value fits by its fields alone, so that
    /// it may be the type of a parameter (SPEC.md §7.18.2, §7.24.2).
    pub(super) fn is_fit_by_fields(&self, name: &str) -> bool {
        self.is_shape(name) && !self.limits.contains_key(name) && !self.asks(name)
    }

    /// `of`, a `found`, given to the function that makes a `target` of it. What
    /// it takes is what that one `requires`.
    fn made_as(&mut self, place: Place<'_>, found: &Ty, target: &Ty, of: Expr) -> Expr {
        let function = self.remade(place, found, target);
        let call = Expr::Call {
            function,
            args: vec![of],
            written: Places::default(),
        };
        match place.proves {
            true => self.at(place.span, call),
            false => call,
        }
    }

    /// The function of the run form that makes a `target` of a `found`, made
    /// the first time, where `place` says.
    fn remade(&mut self, place: Place<'_>, found: &Ty, target: &Ty) -> usize {
        let span = place.span;
        // Its callers proved what it takes.
        let place = Place {
            proves: false,
            ..place
        };
        let known = |f: &&Fitted| f.found == *found && f.target == *target;
        if let Some(fitted) = self.fitted.iter().find(known) {
            return fitted.function;
        }
        let way = self.way(found, target).expect("what fits");
        let route = self.route(found, target).expect("what fits");
        let name = format!("{} as {}", found.text(), target.text());
        let own = Expr::Param(0);
        let whole = matches!(way, Way::Option { .. } | Way::List { .. });
        let parts = self.parts(found, target).filter(|_| !whole);
        if !matches!(parts, Some(Parts::Function { .. })) {
            let params = [("value".to_string(), found.clone())];
            let function = self.make(name.clone(), &params, target);
            self.fitted.push(Fitted {
                found: found.clone(),
                target: target.clone(),
                function,
                call: None,
                route: route.clone(),
            });
        }
        let last = self.instance_base + self.instances.len() - 1;
        match parts {
            None => {
                self.body_of_made(place.path, last, |c| c.follow(place, &way, own));
                last
            }
            Some(Parts::Choice(cases)) => {
                let Ty::Choice(choice) = found else {
                    unreachable!("a choice");
                };
                let choice = self.choice_index(choice);
                self.body_of_made(place.path, last, |c| {
                    let mut made: Option<Expr> = None;
                    for (case, way) in cases.iter().enumerate().rev() {
                        let of = Expr::CaseOf {
                            of: Box::new(own.clone()),
                            choice,
                            case,
                        };
                        let this = c.follow(place, way, of);
                        made = Some(match made {
                            None => this,
                            Some(others) => Expr::Choose {
                                cond: Box::new(Expr::IsCase {
                                    choice,
                                    case,
                                    of: Box::new(own.clone()),
                                }),
                                then: Box::new(this),
                                otherwise: Box::new(others),
                            },
                        });
                    }
                    made.expect("a choice has cases")
                });
                last
            }
            Some(parts @ (Parts::Value(_) | Parts::Shape(_))) => {
                let fields = match parts {
                    Parts::Shape(fields) => fields,
                    parts => (parts.ways().into_iter().cloned().enumerate()).collect(),
                };
                let function = last;
                let (Ty::ValueRef(from), Ty::ValueRef(to)) = (found, target) else {
                    unreachable!("values made for types");
                };
                let (from, to) = (self.value_index(from), self.value_index(to));
                self.body_of_made(place.path, function, |c| {
                    let fields = (fields.iter())
                        .map(|(field, way)| {
                            let of = Expr::Field {
                                of: Box::new(own.clone()),
                                value: from,
                                field: *field,
                            };
                            c.follow(place, way, of)
                        })
                        .collect();
                    let record = Expr::Record {
                        value: to,
                        fields,
                        written: Places::default(),
                    };
                    c.at(span, record)
                });
                function
            }
            Some(Parts::Function { params, result }) => {
                let (kind, _) = (self.kept_type(found), self.kept_type(target));
                let Ty::Function {
                    params: given,
                    result: gives,
                } = target
                else {
                    unreachable!("a function type");
                };
                let function = self.make(
                    name.clone(),
                    &[("function".to_string(), found.clone())],
                    target,
                );
                let mut called: Vec<(String, Ty)> = (given.iter().enumerate())
                    .map(|(k, ty)| (format!("argument{}", k + 1), ty.clone()))
                    .collect();
                called.push(("function".to_string(), found.clone()));
                let call = self.make(format!("call {name}"), &called, gives);
                self.made_at(function).role = Role::Reads { call };
                self.fitted.push(Fitted {
                    found: found.clone(),
                    target: target.clone(),
                    function,
                    call: Some(call),
                    route,
                });
                let through = self.kept_types[kind].call;
                self.body_of_made(place.path, call, |c| {
                    let mut args: Vec<Expr> = (params.iter().enumerate())
                        .map(|(k, way)| c.follow(place, way, Expr::Param(k)))
                        .collect();
                    args.push(Expr::Param(params.len()));
                    let called = Expr::Call {
                        function: through,
                        args,
                        written: Places::default(),
                    };
                    let called = c.at(span, called);
                    c.follow(place, &result, called)
                });
                function
            }
        }
    }

    /// The function `given`, of the type `own`, as one that is called with what
    /// `asked` says, and then with what `given` reads of where it was written:
    /// `held`. One that is a value already is read as a value of that type.
    pub(super) fn called_as(
        &mut self,
        path: &str,
        span: Span,
        (given, held): (Given, Vec<Expr>),
        own: &Ty,
        asked: &Ty,
    ) -> (Given, Vec<Expr>) {
        let Some(Parts::Function { params, result }) = self.parts(own, asked) else {
            unreachable!("function types that fit");
        };
        let place = Place {
            path,
            span,
            proves: true,
        };
        let same = |way: &Way| matches!(way, Way::Same);
        if params.iter().all(same) && same(&result) {
            return (given, held);
        }
        let kept = (self.kept_types.iter()).any(|k| k.ty == *own && k.call == given.function);
        if kept && let [value] = &held[..] {
            let way = self.way(own, asked).expect("function types that fit");
            let value = self.follow(place, &way, value.clone());
            return self.kept_argument(asked, value);
        }
        let Ty::Function {
            params: takes,
            result: gives,
        } = asked
        else {
            unreachable!("a function type");
        };
        let name = format!("{} called as {}", given.name, asked.text());
        let known = (self.called_as.iter()).find(|c| c.of == given.function && c.asked == *asked);
        let function = match known {
            Some(known) => known.function,
            None => {
                let called: Vec<(String, Ty)> = (takes.iter().enumerate())
                    .map(|(k, ty)| (format!("argument{}", k + 1), ty.clone()))
                    .chain(given.captures.iter().cloned())
                    .collect();
                let function = self.make(name, &called, gives);
                self.body_of_made(path, function, |c| {
                    let args = (params.iter().enumerate())
                        .map(|(k, way)| c.follow(place, way, Expr::Param(k)))
                        .chain((params.len()..called.len()).map(Expr::Param))
                        .collect();
                    let call = Expr::Call {
                        function: given.function,
                        args,
                        written: Places::default(),
                    };
                    let call = c.at(span, call);
                    c.follow(place, &result, call)
                });
                let (written, route) = self.written_by(given.function);
                let read = self.route(own, asked).expect("function types that fit");
                self.called_as.push(CalledAs {
                    of: given.function,
                    asked: asked.clone(),
                    function,
                    written,
                    route: route.then(read),
                });
                function
            }
        };
        (Given { function, ..given }, held)
    }

    fn made_at(&mut self, function: usize) -> &mut RunFunction {
        let instance = &mut self.instances[function - self.instance_base];
        instance.made.as_mut().expect("a function made here")
    }

    /// A function of the run form without its body: its index there.
    pub(super) fn make(&mut self, name: String, params: &[(String, Ty)], result: &Ty) -> usize {
        let made = RunFunction {
            name: name.clone(),
            params: (params.iter())
                .map(|(name, ty)| Field {
                    name: name.clone(),
                    ty: ty.erased(),
                })
                .collect(),
            result: result.erased(),
            requires: Vec::new(),
            path: String::new(),
            sites: Vec::new(),
            let_types: Vec::new(),
            body: Vec::new(),
            commits: Vec::new(),
            fails: Vec::new(),
            pasted: Vec::new(),
            read_names: Default::default(),
            role: Role::Plain,
            refined: Refined {
                params: params.iter().map(|(_, ty)| ty.kept()).collect(),
                result: Some(result.kept()),
                lets: Vec::new(),
                sites: Vec::new(),
                ensures: Vec::new(),
                new: Vec::new(),
            },
        };
        self.instances.push(Instance {
            generic: String::new(),
            types: Vec::new(),
            given: Vec::new(),
            name,
            made: Some(Box::new(made)),
            constructor: None,
        });
        self.instance_base + self.instances.len() - 1
    }

    /// Writes the body of the function `function`, whose places are in `path`.
    pub(super) fn body_of_made(
        &mut self,
        path: &str,
        function: usize,
        body: impl FnOnce(&mut Self) -> Expr,
    ) {
        let sites = std::mem::take(&mut self.sites);
        let refine_sites = std::mem::take(&mut self.refine_sites);
        let expr = body(self);
        let sites = std::mem::replace(&mut self.sites, sites);
        let refine_sites = std::mem::replace(&mut self.refine_sites, refine_sites);
        let made = self.made_at(function);
        made.path = path.to_string();
        made.sites = sites;
        made.refined.sites = refine_sites;
        made.body = vec![FnStmt::Return(expr)];
    }

    /// `ty` and every function type that one of it is read as, or that is read
    /// as it, also through others.
    pub(super) fn read_with(&self, ty: &Ty) -> Vec<Ty> {
        let mut all = vec![ty.clone()];
        let mut next = 0;
        while let Some(ty) = all.get(next).cloned() {
            next += 1;
            for Fitted { found, target, .. } in &self.fitted {
                for (one, other) in [(found, target), (target, found)] {
                    if *one == ty && !all.contains(other) {
                        all.push(other.clone());
                    }
                }
            }
        }
        all
    }
}
