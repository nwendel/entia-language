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
use std::collections::{HashMap, HashSet};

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

/// One question whether a type becomes another. What is made again fits where
/// everything it is made of does, and what holds itself is asked of itself: so
/// a pair of types is taken to fit until it is found not to. When one that
/// something was built on turns out not to, the question is asked once more with
/// that known ([`Checker::settled`]).
#[derive(Default)]
pub(super) struct Search {
    /// What was found, of each pair of types: they are asked once.
    known: HashMap<(Ty, Ty), (Option<Way>, bool)>,
    /// The pairs that are made again.
    remade: HashMap<(Ty, Ty), Remaking>,
    /// The pairs that do not fit, from the times it was asked before.
    never: HashSet<(Ty, Ty)>,
    /// Those that do not as far as is known: one that two cases of a choice take
    /// does not fit, until one of the two is found not to take it.
    unsure: HashSet<(Ty, Ty)>,
    /// Whether what is found now may be so only as far as is known.
    doubt: bool,
    /// Whether something was built on a pair that turned out not to fit.
    again: bool,
    /// The choices that each type leads to.
    leads: HashMap<Ty, HashSet<String>>,
}

/// What is known of a pair that is made again.
enum Remaking {
    /// It is being looked at; whether something was built on it.
    Open(bool),
    Fits,
    /// It does not; whether that is only as far as is known.
    Not(bool),
}

/// The choices that a value is becoming a case of: a way to become one of them does
/// not go through it again.
#[derive(Default)]
struct Trail {
    beside: Vec<String>,
    /// Where it is only asked whether there is a way: the pairs that were asked,
    /// so each is asked once, however many ways lead to it.
    asked: Option<HashSet<(Ty, Ty)>>,
}

impl Trail {
    fn asking(beside: &[String]) -> Trail {
        Trail {
            beside: beside.to_vec(),
            asked: Some(HashSet::new()),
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
        self.settled(|looked| self.way_in(found, target, looked))
    }

    /// Whether a value of type `found` may be given where `target` is
    /// expected, if need be with rules to prove (SPEC.md §7.23.3).
    pub(crate) fn becomes(&self, found: &Ty, target: &Ty) -> bool {
        self.way(found, target).is_some()
    }

    /// Whether it may in a way that does not go through one of these choices.
    /// `looked` is what questions before this one found.
    pub(super) fn becomes_beside(
        &self,
        found: &Ty,
        target: &Ty,
        choices: &[String],
        looked: &mut Search,
    ) -> bool {
        self.settled_in(looked, |looked| {
            self.way_beside(found, target, &mut Trail::asking(choices), looked)
                .is_some()
        })
    }

    fn settled<T>(&self, ask: impl Fn(&mut Search) -> T) -> T {
        self.settled_in(&mut Search::default(), ask)
    }

    /// What `ask` finds when nothing it is built on turns out wrong. Each time
    /// more pairs are known not to fit, so this ends; what `looked` holds then is
    /// so for the next question too.
    fn settled_in<T>(&self, looked: &mut Search, ask: impl Fn(&mut Search) -> T) -> T {
        loop {
            let found = ask(looked);
            if !looked.again {
                return found;
            }
            let Search {
                remade,
                mut never,
                mut unsure,
                leads,
                ..
            } = std::mem::take(looked);
            let before = never.len();
            for (pair, now) in remade {
                match now {
                    Remaking::Not(false) => never.insert(pair),
                    Remaking::Not(true) => unsure.insert(pair),
                    Remaking::Open(_) | Remaking::Fits => false,
                };
            }
            // What two cases took may be taken by one now.
            if never.len() > before {
                unsure.clear();
            }
            *looked = Search {
                never,
                unsure,
                leads,
                ..Search::default()
            };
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

    /// The choices that a value of type `ty` may be, or hold, as one of its
    /// cases or a case of those.
    pub(super) fn leads_to(&self, ty: &Ty) -> HashSet<String> {
        let (mut seen, mut next) = (HashSet::new(), self.right_in(ty));
        while let Some(of) = next.pop() {
            if seen.insert(of.clone()) {
                let cases = self.choice_cases(&of);
                next.extend(cases.iter().flatten().flat_map(|case| self.right_in(case)));
            }
        }
        seen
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
            return self.find_way(found, target, &mut Trail::default(), looked);
        }
        let pair = (found.clone(), target.clone());
        if let Some((way, doubt)) = looked.known.get(&pair) {
            looked.doubt |= doubt;
            return way.clone();
        }
        let around = std::mem::take(&mut looked.doubt);
        let way = self.find_way(found, target, &mut Trail::default(), looked);
        looked.known.insert(pair, (way.clone(), looked.doubt));
        looked.doubt |= around;
        way
    }

    /// The way that does not go through a choice that `trail` came by. What
    /// leads to none of them becomes `target` as it does anywhere.
    fn way_beside(
        &self,
        found: &Ty,
        target: &Ty,
        trail: &mut Trail,
        looked: &mut Search,
    ) -> Option<Way> {
        match self.goes_back(target, &trail.beside, looked) {
            true => self.find_way(found, target, trail, looked),
            false => self.way_in(found, target, looked),
        }
    }

    /// Whether `ty` leads to one of the choices.
    fn goes_back(&self, ty: &Ty, choices: &[String], looked: &mut Search) -> bool {
        if self.right_in(ty).is_empty() {
            return false;
        }
        let leads = (looked.leads.entry(ty.clone())).or_insert_with(|| self.leads_to(ty));
        choices.iter().any(|choice| leads.contains(choice))
    }

    fn find_way(
        &self,
        found: &Ty,
        target: &Ty,
        trail: &mut Trail,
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
            if trail.beside.contains(choice) {
                return None;
            }
            if let Some(asked) = &mut trail.asked
                && !asked.insert((found.clone(), target.clone()))
            {
                return None;
            }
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
            if let Some((case, held)) = self.case_way(found, choice, trail, looked) {
                return Some(Way::Case {
                    choice: choice.clone(),
                    case,
                    held: Box::new(held),
                });
            }
        }
        // The option that holds it (SPEC.md §7.17.5).
        if let Ty::Option(inner) = target
            && let Some(held) = self.way_beside(found, inner, trail, looked)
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
            (Ty::Refined { base, .. }, _) => self.way_beside(base, target, trail, looked),
            // What becomes one of the base, and then keeps the rules.
            (_, Ty::Refined { name, base }) => {
                let way = self.way_beside(found, base, trail, looked)?;
                Some(way.proved(vec![self.refinement_index(name)]))
            }
            _ => None,
        }
    }

    /// The way of what is made of parts, where each becomes what is expected
    /// of it: what holds itself does where everything else in it does.
    fn remade_way(&self, found: &Ty, target: &Ty, looked: &mut Search) -> Option<Way> {
        let pair = (found.clone(), target.clone());
        let way = Way::Remade {
            found: found.clone(),
            target: target.clone(),
        };
        match looked.remade.get_mut(&pair) {
            Some(Remaking::Open(used)) => {
                *used = true;
                return Some(way);
            }
            Some(Remaking::Fits) => return Some(way),
            Some(Remaking::Not(doubt)) => {
                looked.doubt |= *doubt;
                return None;
            }
            None => {}
        }
        if looked.never.contains(&pair) {
            return None;
        }
        if looked.unsure.contains(&pair) {
            looked.doubt = true;
            return None;
        }
        let around = std::mem::take(&mut looked.doubt);
        looked.remade.insert(pair.clone(), Remaking::Open(false));
        let fits = self.parts_in(found, target, looked).is_some();
        let now = match fits {
            true => Remaking::Fits,
            false => Remaking::Not(looked.doubt),
        };
        looked.doubt |= around;
        if let Some(Remaking::Open(true)) = looked.remade.insert(pair, now) {
            looked.again |= !fits;
        }
        fits.then_some(way)
    }

    /// The case of `choice` that a value of type `found` becomes, and how
    /// (SPEC.md §7.29.4) where it is of none: the only one that takes it. A case
    /// that leads back to the choice takes what it does without that. Where it is
    /// only asked whether there is a way, one of those will do.
    fn case_way(
        &self,
        found: &Ty,
        choice: &str,
        trail: &mut Trail,
        looked: &mut Search,
    ) -> Option<(usize, Way)> {
        let beside = [&trail.beside[..], &[choice.to_string()]].concat();
        let (mut takes, mut back) = (Vec::new(), Vec::new());
        for (case, ty) in self.choice_cases(choice).into_iter().enumerate() {
            let Some(ty) = ty else { continue };
            match self.goes_back(&ty, &beside, looked) {
                true => back.push((case, ty)),
                false => takes.extend((self.way_in(found, &ty, looked)).map(|way| (case, way))),
            }
        }
        if takes.is_empty() && trail.asked.is_some() {
            return (back.iter())
                .find_map(|(case, ty)| Some((*case, self.way_beside(found, ty, trail, looked)?)));
        }
        if trail.asked.is_none() {
            // What was asked of one without finding a way has none for the next.
            let mut trail = Trail::asking(&beside);
            back.retain(|(_, ty)| {
                let way = self.way_beside(found, ty, &mut trail, looked);
                if way.is_some() {
                    trail = Trail::asking(&beside);
                }
                way.is_some()
            });
            if let ([(case, ty)], true) = (&back[..], takes.is_empty()) {
                // It goes through each choice once at most, so it has an end.
                let mut trail = Trail {
                    beside,
                    asked: None,
                };
                return Some((*case, self.way_beside(found, ty, &mut trail, looked)?));
            }
            if !back.is_empty() {
                looked.doubt = true;
                return None;
            }
        }
        looked.doubt |= takes.len() > 1;
        match takes.len() {
            1 => takes.pop(),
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
        let (takes, way) = self.settled(|looked| self.side_way(found, target, looked))?;
        Some(Way::Side {
            takes,
            way: Box::new(way),
        })
    }

    /// What a value or a function of type `found` is made of, as what `target`
    /// is made of; `None` where one of them does not fit.
    pub(super) fn parts(&self, found: &Ty, target: &Ty) -> Option<Parts> {
        let pair = (found.clone(), target.clone());
        self.settled(|looked| {
            looked.remade.insert(pair.clone(), Remaking::Fits);
            self.parts_in(found, target, looked)
        })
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
                let held = takes.len()..called.len();
                self.made_at(function).refined.given = vec![(given.function, held.collect())];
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
            declared: None,
            role: Role::Plain,
            refined: Refined {
                params: params.iter().map(|(_, ty)| ty.kept()).collect(),
                result: Some(result.kept()),
                lets: Vec::new(),
                sites: Vec::new(),
                ensures: Vec::new(),
                new: Vec::new(),
                given: Vec::new(),
                as_written: None,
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
