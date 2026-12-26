//! Which function a call means, and which operator a use of one, where several
//! share the name (SPEC.md §7.24.5): those that the arguments fit, and of them
//! the closest. Also what a call gives where its place says it, at any depth
//! (§7.22.4).

use super::fitting::Place;
use super::shapes::literal_as;
use super::{Cx, OperatorUse, Scope, Typed, operator_use};
use crate::Checker;
use crate::core::Ty;
use crate::run::Expr;
use entia_syntax::ast::{ValueExpr, ValueExprKind};
use std::cmp::Ordering;
use std::collections::HashMap;

/// What a name or a symbol means for some arguments.
pub(super) enum Meant<'a> {
    /// The function with this name among the signatures.
    One(&'a str),
    /// Each of these fits, and none is closer than the others.
    Several(Vec<&'a str>),
    None,
}

/// How arguments are read to find the function they are for, in the order in
/// which it is tried.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Reading {
    /// As the types they are of.
    Exact,
    /// A literal as what is asked: `2` as a `Decimal`.
    Literals,
    /// Every argument as what it becomes there: a `Cash` as a `Pay`.
    Becomes,
    /// As the base of what it is, though nothing can prove it to be what is
    /// asked, or it is not within a limit. Such a call is refused, and its
    /// message says why.
    Never,
}

/// How far what is asked is from what an argument is, the nearest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Same,
    /// It is one of those already: a refinement as its base, a value as a
    /// shape it fits.
    Wider,
    /// It has to be proved to be one.
    Proved,
    /// It becomes another value.
    Other,
}

/// What the limit of a type parameter asks for: the types of its parameters, and
/// what it gives.
pub(super) struct Asked {
    pub(super) params: Vec<Ty>,
    pub(super) result: Option<Ty>,
}

/// A function that could be meant, with its parameters as the arguments say
/// what its type parameters stand for.
struct Candidate<'a> {
    key: &'a str,
    generic: bool,
    params: Vec<Option<Ty>>,
    /// Whether that is within the limits of its type parameters.
    within: bool,
    result: Option<Ty>,
}

impl<'a> Checker<'a> {
    /// The function that `name`, or the symbol `name`, means for these
    /// arguments: one without type parameters that they fit, or else one with
    /// them, and of several the closest. Where the arguments fit none, or
    /// several equally well, `asked` helps: what the place of the call asks for,
    /// which says what a type parameter stands for.
    pub(super) fn meant(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[&ValueExpr],
        asked: Option<&Ty>,
    ) -> Meant<'a> {
        let of_as_many =
            |key: &&'a str| (cx.signatures.get(key)).is_some_and(|s| s.params.len() == args.len());
        let keys: Vec<&'a str> = (cx.overloads.get(name).into_iter().flatten().copied())
            .filter(of_as_many)
            .collect();
        if keys.is_empty() {
            return Meant::None;
        }
        // In a use of a generic function: what the call means for every type.
        if self.witnessing.is_none()
            && !self.type_parameters.is_empty()
            && let Some(first) = args.first()
            && let Some(key) =
                (self.decided).get(&(scope.path.to_string(), first.span, name.to_string()))
        {
            return Meant::One(key);
        }
        if let Some(key) = self.asked_key(cx, scope, name, args) {
            return Meant::One(key);
        }
        let provided = self.library.provided_stem(name).is_some();
        // What the file sees comes first (SPEC.md §1.5.3); what a shape asks
        // for is the same in every file, that of a library first (§7.24.3).
        let limit = self.of_a_limit(scope, name, args);
        let first: Vec<&'a str> = match keys.len() == 1 && !provided {
            true => Vec::new(),
            false => (keys.iter().copied())
                .filter(|key| match limit {
                    true => self.of_library(key),
                    false => self.sees(scope.path, key),
                })
                .collect(),
        };
        // Beside a function that the compiler provides, one of the program is
        // for its own types only.
        let beside = provided && (limit || self.sees_provided(scope.path, name));
        if !first.is_empty() {
            let meant = self.meant_of(cx, scope, args, &first, asked, beside);
            if !matches!(meant, Meant::None) {
                return meant;
            }
        }
        // One that the file sees and that these are for goes before all it does not
        // see.
        let provided_first = beside && !limit && self.fits_provided(cx, scope, name, args, true);
        if first.len() < keys.len() && !provided_first {
            let meant = self.meant_of(cx, scope, args, &keys, asked, provided);
            if !matches!(meant, Meant::None) {
                return meant;
            }
        }
        // The one that is nearly meant.
        let nearly = |keys: &[&'a str]| {
            let candidates = self.candidates(cx, scope, keys, args, None);
            self.of_these(cx, scope, args, &candidates, &[Reading::Never])
        };
        let meant = match (beside, nearly(&first)) {
            (true, _) => Meant::None,
            (false, Meant::None) if !provided => nearly(&keys),
            (false, meant) => meant,
        };
        match meant {
            // None of them fits, so not more than one does.
            Meant::Several(_) => Meant::None,
            meant => meant,
        }
    }

    /// Whether one of the functions of the program named `name`, or several,
    /// are for these arguments.
    pub(super) fn fits_one(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[&ValueExpr],
    ) -> bool {
        let keys: Vec<&'a str> = (cx.overloads.get(name).into_iter().flatten().copied()).collect();
        !matches!(
            self.meant_of(cx, scope, args, &keys, None, false),
            Meant::None
        )
    }

    /// The types that the function or operator `key` takes these arguments as;
    /// `None` where it is not for them.
    pub(super) fn params_for(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        key: &'a str,
        args: &[&ValueExpr],
    ) -> Option<Vec<Ty>> {
        let candidates = self.candidates(cx, scope, &[key], args, None);
        let readings = [Reading::Exact, Reading::Literals, Reading::Becomes];
        let one = (self.closest(cx, scope, args, &candidates, &readings)).pop()?;
        one.params.iter().cloned().collect()
    }

    /// The one of `keys` that these arguments mean; with `exact` only one that
    /// is for exactly their types.
    pub(super) fn meant_of(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        keys: &[&'a str],
        asked: Option<&Ty>,
        exact: bool,
    ) -> Meant<'a> {
        let alone = self.candidates(cx, scope, keys, args, None);
        if exact {
            return self.of_these(cx, scope, args, &alone, &[Reading::Exact]);
        }
        let readings = [Reading::Exact, Reading::Literals, Reading::Becomes];
        let meant = match (self.of_these(cx, scope, args, &alone, &readings), asked) {
            (Meant::None, Some(asked)) => {
                let candidates = self.candidates(cx, scope, keys, args, Some(asked));
                self.of_these(cx, scope, args, &candidates, &readings)
            }
            (meant, _) => meant,
        };
        match (meant, asked) {
            (Meant::Several(keys), Some(asked)) => {
                let candidates = self.candidates(cx, scope, &keys, args, Some(asked));
                match self.for_place(cx, scope, args, &candidates, asked) {
                    Some(one) => Meant::One(one.key),
                    None => Meant::Several(keys),
                }
            }
            (meant, _) => meant,
        }
    }

    /// Of several that fit, the only one that gives what the place asks for.
    fn for_place<'c>(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        several: &'c [Candidate<'a>],
        asked: &Ty,
    ) -> Option<&'c Candidate<'a>> {
        let mut giving = several.iter().filter(|c| {
            (c.result.as_ref()).is_some_and(|given| self.becomes(given, asked))
                && self.all_fit(cx, scope, args, c, Reading::Becomes)
        });
        giving.next().filter(|_| giving.next().is_none())
    }

    /// Of what limits ask for under one name, given by their parameters and what
    /// they give, those that these arguments mean, by the rule for any
    /// functions: one, none, or several that fit as well.
    pub(super) fn meant_of_limit(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        all: Vec<Asked>,
        asked: Option<&Ty>,
    ) -> Vec<Asked> {
        let candidates: Vec<Candidate<'a>> = (all.into_iter())
            .map(|of| Candidate {
                key: "",
                generic: false,
                params: of.params.into_iter().map(Some).collect(),
                within: true,
                result: of.result,
            })
            .collect();
        let readings = [Reading::Exact, Reading::Literals, Reading::Becomes];
        let closest = self.closest(cx, scope, args, &candidates, &readings);
        let place = asked
            .filter(|_| closest.len() > 1)
            .and_then(|asked| self.for_place(cx, scope, args, &candidates, asked));
        (place.map_or(closest, |one| vec![one]).into_iter())
            .map(|c| Asked {
                params: c.params.iter().flatten().cloned().collect(),
                result: c.result.clone(),
            })
            .collect()
    }

    /// Whether the file `path` sees the function or operator `key` (SPEC.md
    /// §1.5.3).
    pub(super) fn sees(&self, path: &str, key: &str) -> bool {
        self.standard || self.names().sees_key(path, key)
    }

    /// Whether the file `path` sees the function `name` that the compiler
    /// provides.
    pub(super) fn sees_provided(&self, path: &str, name: &str) -> bool {
        (self.library.provided_stem(name)).is_some_and(|stem| self.sees(path, stem))
    }

    /// The functions with a body that `name` names in the file `path`: those
    /// that it sees, or all where it sees none; and whether it names one that
    /// the compiler provides.
    pub(super) fn named_in(&self, cx: &Cx<'_, 'a>, path: &str, name: &str) -> (Vec<&'a str>, bool) {
        let all: Vec<&'a str> = (cx.overloads.get(name).into_iter().flatten().copied()).collect();
        let provided = self.library.provided_stem(name).is_some();
        if all.is_empty() || all.len() == 1 && !provided {
            return (all, provided);
        }
        let seen: Vec<&'a str> = (all.iter().copied())
            .filter(|key| self.sees(path, key))
            .collect();
        match self.sees_provided(path, name) {
            true => (seen, true),
            false if seen.is_empty() => (all, provided),
            false => (seen, false),
        }
    }

    /// Whether a library declares the function or operator `key`.
    pub(super) fn of_library(&self, key: &str) -> bool {
        self.standard || (self.names().keyed(key)).is_some_and(|t| t.of_library())
    }

    /// Notes that what a type parameter's limit asks for is meant by a use of
    /// `name` with these arguments (SPEC.md §7.24.3).
    pub(super) fn asks_of_limit(
        &mut self,
        scope: &Scope<'_>,
        name: &str,
        first: &ValueExpr,
        params: Vec<Ty>,
    ) {
        let used = (scope.path.to_string(), first.span, name.to_string());
        self.limit_uses.insert(used, params);
    }

    /// Notes that `e` is what a type parameter's limit asks for, which says its
    /// type (SPEC.md §7.24.3).
    pub(super) fn gives_of_limit(&mut self, scope: &Scope<'_>, e: &ValueExpr, typed: &Typed) {
        if let Some(ty) = &typed.ty {
            let place = (scope.path.to_string(), e.span);
            self.limit_gives.insert(place, ty.clone());
        }
    }

    /// In a use of a generic function, the type that the limit says of `e`,
    /// where what it is for this use, a `found`, is of another.
    pub(super) fn limit_type(&self, scope: &Scope<'_>, e: &ValueExpr, found: &Ty) -> Option<Ty> {
        if self.type_parameters.is_empty() || self.limit_gives.is_empty() {
            return None;
        }
        let asked = self.limit_gives.get(&(scope.path.to_string(), e.span))?;
        let asked = self.stands_for(asked, &self.type_parameters);
        (asked != *found && self.fits_as_held(found, &asked)).then_some(asked)
    }

    /// `typed`, what `e` is, as the limit says that it is.
    pub(super) fn as_limit_gives(
        &mut self,
        scope: &Scope<'_>,
        e: &ValueExpr,
        typed: Typed,
    ) -> Typed {
        let Some(found) = typed.ty.clone() else {
            return typed;
        };
        let Some(asked) = self.limit_type(scope, e, &found) else {
            return typed;
        };
        let way = self.way(&found, &asked).expect("what fits");
        let pair = |(f, t, _): &(Ty, Ty, Expr)| *f == found && *t == asked;
        if self.witnessing.is_none() && !self.given_as_limit.iter().any(pair) {
            let place = Place {
                path: scope.path,
                span: e.span,
                proves: false,
            };
            let made = self.follow(place, &way, Expr::Param(0));
            (self.given_as_limit).push((found.clone(), asked.clone(), made));
        }
        self.taken(scope.path, e.span, typed.expr, &way, &asked)
    }

    /// Whether a use of `name` with these arguments means what a limit asks
    /// for, whatever its type parameter stands for now.
    pub(super) fn of_a_limit(&self, scope: &Scope<'_>, name: &str, args: &[&ValueExpr]) -> bool {
        self.limit_use(scope, name, args).is_some()
    }

    fn limit_use(&self, scope: &Scope<'_>, name: &str, args: &[&ValueExpr]) -> Option<&Vec<Ty>> {
        if self.limit_uses.is_empty() {
            return None;
        }
        let used = (scope.path.to_string(), args.first()?.span, name.to_string());
        self.limit_uses.get(&used)
    }

    /// In a use of a generic function, the function or operator with a body
    /// that is what the limit asks for here: the one for exactly the types that
    /// the limit states, whatever the arguments are by themselves (SPEC.md
    /// §7.24.3). `None` elsewhere, and where the compiler provides it.
    pub(super) fn asked_key(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        name: &str,
        args: &[&ValueExpr],
    ) -> Option<&'a str> {
        if self.witnessing.is_some() || self.type_parameters.is_empty() {
            return None;
        }
        let types: Vec<Ty> = (self.limit_use(scope, name, args)?.iter())
            .map(|p| self.stands_for(p, &self.type_parameters))
            .collect();
        let key = self.key_for(cx, name, &types, 0)?;
        (!self.is_for_others(cx, name, key, &types)).then_some(key)
    }

    /// The functions `keys` that take as many arguments.
    fn candidates(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        keys: &[&'a str],
        args: &[&ValueExpr],
        asked: Option<&Ty>,
    ) -> Vec<Candidate<'a>> {
        (keys.iter().copied())
            .filter_map(|key| {
                let s = cx.signatures.get(key)?;
                if s.params.len() != args.len() {
                    return None;
                }
                let generic = !s.type_parameters.is_empty();
                let mut bound = HashMap::new();
                if generic {
                    bound = self.arguments_say(cx, scope, s, args);
                    if let (Some(asked), Some(result)) = (asked, &s.result) {
                        let given: Vec<(&ValueExpr, Ty)> = (args.iter().copied().zip(&s.params))
                            .filter_map(|(arg, param)| Some((arg, param.clone()?)))
                            .collect();
                        let parameters = &s.type_parameters;
                        self.place_says(cx, scope, parameters, &given, result, asked, &mut bound);
                    }
                }
                let params = (s.params.iter())
                    .map(|p| p.as_ref().map(|p| self.stands_for(p, &bound)))
                    .collect();
                Some(Candidate {
                    key,
                    generic,
                    params,
                    within: (s.type_parameters.iter()).any(|(n, _)| !bound.contains_key(n))
                        || self.within_limits(cx, s, &bound, 0),
                    result: (s.result.as_ref()).map(|r| self.stands_for(r, &bound)),
                })
            })
            .collect()
    }

    /// Whether every argument fits its parameter of `c`.
    fn all_fit(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        c: &Candidate<'a>,
        reading: Reading,
    ) -> bool {
        let open = |ty: &Ty| self.leaves_open(cx, c.key, ty);
        (c.within || reading == Reading::Never)
            && (args.iter().zip(&c.params)).all(|(arg, param)| {
                (param.as_ref()).is_none_or(|p| self.fits(cx, scope, arg, p, &open, reading))
            })
    }

    /// Of `candidates`, what the arguments mean, read in these ways in turn.
    fn of_these(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        candidates: &[Candidate<'a>],
        readings: &[Reading],
    ) -> Meant<'a> {
        match (self.closest(cx, scope, args, candidates, readings)).as_slice() {
            [] => Meant::None,
            [one] => Meant::One(one.key),
            several => Meant::Several(several.iter().map(|c| c.key).collect()),
        }
    }

    /// Of `candidates`, the closest that the arguments fit, read in these ways in
    /// turn: several where none is closer than the others.
    fn closest<'c>(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        candidates: &'c [Candidate<'a>],
        readings: &[Reading],
    ) -> Vec<&'c Candidate<'a>> {
        for reading in readings {
            let mut found: Vec<&'c Candidate<'a>> = (candidates.iter())
                .filter(|c| self.all_fit(cx, scope, args, c, *reading))
                .collect();
            // What a lambda gives tells apart those that differ in it only.
            if found.len() > 1 {
                let gives = |c: &&Candidate<'a>| {
                    let open = |ty: &Ty| self.leaves_open(cx, c.key, ty);
                    (args.iter().zip(&c.params)).all(|(arg, param)| {
                        (param.as_ref())
                            .is_none_or(|p| self.lambda_gives(cx, scope, arg, p, &open, *reading))
                    })
                };
                if found.iter().any(gives) {
                    found.retain(gives);
                }
            }
            if found.iter().any(|c| !c.generic) {
                found.retain(|c| !c.generic);
            }
            if found.len() > 1 {
                let closer =
                    |a: &Candidate<'a>, b: &Candidate<'a>| self.closer(cx, scope, args, a, b);
                let closest = (found.iter())
                    .find(|a| (found.iter()).all(|b| std::ptr::eq(**a, *b) || closer(a, b)));
                if let Some(one) = closest {
                    return vec![one];
                }
                // Without those that another is closer than.
                let all = found.clone();
                found.retain(|a| !all.iter().any(|b| closer(b, a)));
            }
            if !found.is_empty() {
                return found;
            }
        }
        Vec::new()
    }

    /// Whether a type parameter of the function `key` still stands in `ty`.
    fn leaves_open(&self, cx: &Cx<'_, 'a>, key: &str, ty: &Ty) -> bool {
        (cx.signatures.get(key))
            .is_some_and(|s| !self.all_bound(ty, &s.type_parameters, &HashMap::new()))
    }

    /// Whether the parameters of `a` are closer to the arguments than those of
    /// `b`: no further for any of them, and closer for one; or for all of them
    /// the same, and `a` is written for fewer types: for `List<Item>` where `b`
    /// is for `Item`, or for the same with a narrower limit.
    fn closer(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        args: &[&ValueExpr],
        a: &Candidate<'a>,
        b: &Candidate<'a>,
    ) -> bool {
        let mut one = false;
        for (arg, (a, b)) in args.iter().zip(a.params.iter().zip(&b.params)) {
            let (Some(a), Some(b)) = (a, b) else {
                continue;
            };
            match self.nearer(self.alone(cx, scope, arg).as_ref(), a, b) {
                Some(Ordering::Less) => one = true,
                Some(Ordering::Equal) => {}
                Some(Ordering::Greater) | None => return false,
            }
        }
        one || self.written_closer(cx, a.key, b.key)
    }

    /// Whether the function `a` is written for fewer types than `b`.
    pub(super) fn written_closer(&self, cx: &Cx<'_, 'a>, a: &str, b: &str) -> bool {
        match (self.written_for(cx, b, a), self.written_for(cx, a, b)) {
            (Some(limits), Some(back)) => limits && !back,
            (b_all, a_all) => b_all.is_some() && a_all.is_none(),
        }
    }

    /// Whether the parameters of the function `all` are for all types that those
    /// of `some` are for, as `Item` is for all that `List<Item>` is; and then
    /// whether the limits of `all` are for all that the limits of `some` are.
    fn written_for(&self, cx: &Cx<'_, 'a>, all: &str, some: &str) -> Option<bool> {
        let (all, some) = (cx.signatures.get(all)?, cx.signatures.get(some)?);
        let mut bound = HashMap::new();
        let params =
            (all.params.iter().zip(&some.params)).all(|(all_of, one)| match (all_of, one) {
                (Some(all_of), Some(one)) => {
                    (self.bind(all_of, one, &all.type_parameters, &mut bound)).is_ok()
                        && self.stands_for(all_of, &bound) == *one
                }
                _ => false,
            });
        params.then(|| {
            (all.type_parameters.iter()).all(|(name, limit)| {
                let Some(Ty::ValueRef(one)) = bound.get(name) else {
                    return true;
                };
                (some.type_parameters.iter().find(|(name, _)| name == one))
                    .is_none_or(|(_, own)| self.limit_within(own, limit))
            })
        })
    }

    /// Which of `a` and `b` is nearer to what an argument is; `None` where
    /// neither is.
    fn nearer(&self, found: Option<&Ty>, a: &Ty, b: &Ty) -> Option<Ordering> {
        if a == b {
            return Some(Ordering::Equal);
        }
        let steps = found.map(|found| (self.step(found, a), self.step(found, b)));
        let by_step = steps.map_or(Ordering::Equal, |(a, b)| a.cmp(&b));
        if by_step != Ordering::Equal {
            return Some(by_step);
        }
        let within = |a: &Ty, b: &Ty| {
            self.is_one_of(a, b)
                || matches!(b, Ty::ValueRef(shape)
                    if self.is_shape(shape) && self.has_fields_of(a, shape))
        };
        // Of those it becomes another value of, one that nothing is to be proved
        // for, and of these one that becomes the other: a `Payment` before a
        // choice with more cases.
        if let (Some(found), Some((Step::Other, _))) = (found, steps) {
            let proof = |of: &Ty| !self.fits_as_held(found, of);
            match (proof(a), proof(b)) {
                (false, true) => return Some(Ordering::Less),
                (true, false) => return Some(Ordering::Greater),
                (false, false) => {
                    return match (self.fits_as_held(a, b), self.fits_as_held(b, a)) {
                        (true, false) => Some(Ordering::Less),
                        (false, true) => Some(Ordering::Greater),
                        _ => None,
                    };
                }
                (true, true) => {}
            }
        }
        // Of those it already is one of, the narrowest; of those it has to be
        // proved to be one of, the widest.
        let (a_in_b, b_in_a) = match steps.map(|(a, _)| a) {
            None | Some(Step::Same | Step::Wider) => (within(a, b), within(b, a)),
            Some(Step::Proved | Step::Other) => (within(b, a), within(a, b)),
        };
        match (a_in_b, b_in_a) {
            (true, false) => Some(Ordering::Less),
            (false, true) => Some(Ordering::Greater),
            _ => None,
        }
    }

    fn step(&self, found: &Ty, asked: &Ty) -> Step {
        match () {
            _ if found == asked => Step::Same,
            _ if self.is_one_of(found, asked) => Step::Wider,
            _ if found.erased() == asked.erased() => Step::Proved,
            _ if self.is_as_asked(asked, found) => Step::Wider,
            _ => Step::Other,
        }
    }

    /// Whether the argument `arg` fits a parameter of the type `param`, read
    /// in that way. `open` says whether a type leaves a type parameter open.
    fn fits(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        arg: &ValueExpr,
        param: &Ty,
        open: &dyn Fn(&Ty) -> bool,
        reading: Reading,
    ) -> bool {
        if let Ty::Function { .. } = param {
            let through = matches!(reading, Reading::Becomes | Reading::Never);
            return self.function_fits(cx, scope, arg, param, open, through);
        }
        let becomes = reading == Reading::Becomes;
        let Some(found) = self.alone(cx, scope, arg) else {
            let shape_of = |list: bool| match param {
                Ty::List(_) => list,
                Ty::Option(_) => !list,
                _ => open(param),
            };
            return match &arg.ungrouped().kind {
                // A type parameter may stand for a function too.
                _ if self.writes_function(cx, scope, arg) => {
                    open(param) && matches!(param, Ty::ValueRef(_))
                }
                ValueExprKind::None => shape_of(false),
                ValueExprKind::List(items) if items.is_empty() => shape_of(true),
                ValueExprKind::List(_) if open(param) => shape_of(true),
                ValueExprKind::List(_) => becomes && self.takes(cx, scope, arg, param),
                // What it is of is not known, as it has a report of its own.
                _ => (self.given_as(cx, scope, arg, param)).is_none_or(|given| becomes && given),
            } || becomes && self.takes(cx, scope, arg, param);
        };
        let literal = self.peek(cx, scope, arg).is_none();
        // Of the same base, unless nothing can prove it to be one: a refinement
        // beside another (SPEC.md §7.23.3).
        self.is_as_asked(param, &found)
            && (reading == Reading::Never
                || param.erased() != found.erased()
                || self.takes(cx, scope, arg, param))
            || literal && reading != Reading::Exact && literal_as(&found, param)
            || (becomes || literal && reading == Reading::Literals)
                && self.takes(cx, scope, arg, param)
    }

    /// Whether what a lambda gives fits what is asked of it; true of every
    /// other expression.
    pub(super) fn lambda_gives(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        asked: &Ty,
        open: &dyn Fn(&Ty) -> bool,
        reading: Reading,
    ) -> bool {
        let (ValueExprKind::Lambda { body, .. }, Ty::Function { params, result }) =
            (&e.ungrouped().kind, asked)
        else {
            return true;
        };
        if open(asked) {
            return true;
        }
        self.in_lambda(scope, e.ungrouped(), params, |inner| {
            self.fits(cx, inner, body, result, open, reading)
        })
    }

    /// Whether `e` is known not to be readable as `ty`: it says another type,
    /// or it is a call whose arguments cannot give that.
    pub(super) fn clashes(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        ty: &Ty,
    ) -> bool {
        if self.writes_function(cx, scope, e) {
            // Which function it is, its place says; it is nothing else.
            return !matches!(ty.plain(), Ty::Function { .. }) && !self.takes(cx, scope, e, ty);
        }
        match self.alone(cx, scope, e) {
            Some(_) => !self.takes(cx, scope, e, ty),
            None => match &e.ungrouped().kind {
                ValueExprKind::List(_) | ValueExprKind::None => !self.takes(cx, scope, e, ty),
                _ => self.given_as(cx, scope, e, ty) == Some(false),
            },
        }
    }

    /// Whether `e` is a call whose arguments do not agree on what it gives.
    pub(super) fn disagrees(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        self.peek(cx, scope, e).is_none()
            && self.given_as(cx, scope, e, &Ty::ValueRef(String::new())) == Some(false)
    }

    /// Whether the call or the operator `e` gives a `ty` when its place asks for
    /// one, which then says what a type parameter stands for (SPEC.md
    /// §7.22.4). `None` for what no place says anything of.
    pub(super) fn given_as(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        ty: &Ty,
    ) -> Option<bool> {
        let e = e.ungrouped();
        let key = match &e.kind {
            ValueExprKind::Call { name, .. } if scope.function(&name.text).is_some() => {
                return None;
            }
            ValueExprKind::Call { .. } => None,
            _ => Some(operator_use(e)?),
        };
        self.once_as(scope, e, ty, |checker| match (key, &e.kind) {
            (Some((symbol, _, operands)), _) => {
                match checker.operator_for(cx, scope, symbol, &operands, Some(ty)) {
                    OperatorUse::Own(key) => checker.key_gives(cx, scope, key, &operands, ty),
                    OperatorUse::Missing(_) => Some(false),
                    OperatorUse::Standard => None,
                }
            }
            (None, ValueExprKind::Call { name, args, .. }) => {
                let name = name.text.as_str();
                let read: Vec<&ValueExpr> = args.iter().collect();
                if checker.library.of_list(name) && !checker.own(cx, scope, name, args, None) {
                    let ("append", [list, item]) = (name, &args[..]) else {
                        return None;
                    };
                    let element = checker.appended(cx, scope, list, item, Some(ty))?;
                    let whole = Ty::List(Box::new(element.clone()));
                    return Some(
                        checker.becomes(&whole, ty)
                            && checker.takes(cx, scope, list, &whole)
                            && checker.takes(cx, scope, item, &element),
                    );
                }
                if Self::is_overloaded(cx, name) {
                    return match checker.meant(cx, scope, name, &read, Some(ty)) {
                        Meant::One(key) => checker.key_gives(cx, scope, key, &read, ty),
                        _ => Some(false),
                    };
                }
                checker.key_gives(cx, scope, name, &read, ty)
            }
            _ => None,
        })
    }

    /// The same of a call of the function `key`.
    fn key_gives(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        key: &str,
        args: &[&ValueExpr],
        ty: &Ty,
    ) -> Option<bool> {
        let signature = cx.signatures.get(key)?;
        let result = signature.result.as_ref()?;
        if signature.params.len() != args.len() {
            return None;
        }
        if signature.type_parameters.is_empty() {
            return Some(self.becomes(result, ty));
        }
        let given: Vec<(&ValueExpr, Ty)> = (args.iter().copied().zip(&signature.params))
            .filter_map(|(arg, param)| Some((arg, param.clone()?)))
            .collect();
        let mut bound = self.peek_type_parameters(cx, scope, signature, args);
        let parameters = &signature.type_parameters;
        self.place_says(cx, scope, parameters, &given, result, ty, &mut bound);
        Some(
            (parameters.iter()).all(|(name, _)| bound.contains_key(name))
                && self.becomes(&self.stands_for(result, &bound), ty)
                && (given.iter()).all(|(arg, param)| {
                    self.reads_as(cx, scope, arg, &self.stands_for(param, &bound))
                }),
        )
    }
}
