//! One type that several expressions are read as: the items of a list
//! written on its own, the arguments that say what a type parameter stands
//! for, and the field values that do. The rule is one (SPEC.md §7.17.5): the
//! type of the one that all the others can be read as, in whatever order
//! they stand.

use super::limits::Limited;
use super::meant::Reading;
use super::{Cx, Scope, Signature, siblings};
use crate::Checker;
use crate::core::Ty;
use entia_syntax::ast::{ValueExpr, ValueExprKind};
use std::collections::HashMap;

impl<'a> Checker<'a> {
    /// The type an expression is seen to have, or is read as on its own.
    pub(super) fn alone(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> Option<Ty> {
        self.peek(cx, scope, e).or_else(|| self.guess(cx, scope, e))
    }

    /// Whether `e` says its type itself, as a literal does not.
    fn says_itself(&self, cx: &Cx<'_, 'a>, scope: &Scope<'_>, e: &ValueExpr) -> bool {
        match &e.ungrouped().kind {
            ValueExprKind::List(items) => items.iter().any(|i| self.says_itself(cx, scope, i)),
            _ => self.peek(cx, scope, e).is_some(),
        }
    }

    /// Of the types that several expressions are of, each with whether its
    /// expression says it itself, the one that all can be read as: one that
    /// is said before one of a literal, and of several the widest.
    fn one_type(&self, types: Vec<(Ty, bool)>, all_read_as: impl Fn(&Ty) -> bool) -> Option<Ty> {
        for literals in [false, true] {
            let mut here: Vec<&Ty> = Vec::new();
            for (ty, said) in &types {
                if (literals || *said) && !here.contains(&ty) {
                    here.push(ty);
                }
            }
            here.retain(|ty| all_read_as(ty));
            let widest = |ty: &&&Ty| here.iter().all(|other| self.is_one_of(other, ty));
            if let Some(ty) = here.iter().find(widest).or(here.first()) {
                return Some((*ty).clone());
            }
        }
        None
    }

    /// What the items of a list written on its own are read as.
    pub(super) fn item_type(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        items: &[ValueExpr],
    ) -> Option<Ty> {
        let types: Vec<Option<Ty>> = (items.iter())
            .map(|item| self.alone(cx, scope, item))
            .collect();
        if let Some(first @ Some(_)) = types.first()
            && types.iter().all(|ty| ty == first)
        {
            return first.clone();
        }
        let said = (types.into_iter().zip(items))
            .filter_map(|(ty, item)| Some((ty?, self.says_itself(cx, scope, item))))
            .collect();
        self.one_type(said, |ty| {
            items.iter().all(|item| self.takes(cx, scope, item, ty))
        })
    }

    /// What the arguments that are no functions say of the type parameters
    /// (SPEC.md §7.22.4).
    pub(super) fn arguments_say(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        signature: &Signature,
        args: &[&ValueExpr],
    ) -> HashMap<String, Ty> {
        let given: Vec<(&ValueExpr, Ty)> = (args.iter().copied())
            .zip(signature.params.iter().cloned())
            .filter_map(|(arg, param)| Some((arg, param?)))
            .filter(|(_, param)| !matches!(param, Ty::Function { .. }))
            .collect();
        self.values_say(cx, scope, &signature.type_parameters, &given)
    }

    /// What each of them says alone.
    pub(super) fn each_alone_says(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        signature: &Signature,
        args: &[&ValueExpr],
    ) -> Vec<HashMap<String, Ty>> {
        let given: Vec<(&ValueExpr, Ty)> = (args.iter().copied())
            .zip(signature.params.iter().flatten().cloned())
            .filter(|(_, param)| !matches!(param, Ty::Function { .. }))
            .collect();
        self.each_says(cx, scope, &signature.type_parameters, &given)
    }

    /// Whether each of `given` can be read as what is asked where the type
    /// parameters stand for `bound`; true of one that they do not say yet.
    pub(super) fn all_suit(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        parameters: &[Limited],
        given: &[(&ValueExpr, &Ty)],
        bound: &HashMap<String, Ty>,
    ) -> bool {
        given.iter().all(|(value, pattern)| {
            !self.all_bound(pattern, parameters, bound)
                || self.reads_as(cx, scope, value, &self.stands_for(pattern, bound))
        })
    }

    /// Whether `e` can be read as a `ty`, with what a lambda gives.
    pub(super) fn reads_as(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        e: &ValueExpr,
        ty: &Ty,
    ) -> bool {
        self.takes(cx, scope, e, ty)
            && self.lambda_gives(cx, scope, e, ty, &|_| false, Reading::Becomes)
    }

    /// What `of else otherwise` is made of, where `of` is an option of
    /// `held`: the one type that both can be read as (SPEC.md §7.27.8).
    pub(super) fn else_type(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        held: &Ty,
        otherwise: &ValueExpr,
        keep: bool,
    ) -> Ty {
        let other = match self.alone(cx, scope, otherwise) {
            Some(Ty::Option(inner)) if keep => Some(*inner),
            other => other.filter(|_| !keep),
        };
        let mut types = vec![(held.clone(), true)];
        if let Some(other) = other.filter(|other| other != held) {
            types.push((other, self.says_itself(cx, scope, otherwise)));
        }
        let whole = |ty: &Ty| match keep {
            true => Ty::Option(Box::new(ty.clone())),
            false => ty.clone(),
        };
        self.one_type(types, |ty| {
            self.fits_as_held(held, ty) && self.reads_as(cx, scope, otherwise, &whole(ty))
        })
        .unwrap_or_else(|| held.clone())
    }

    /// Whether both what `of` holds and `otherwise` can be read as a `ty`, or
    /// as what it is an option of where `otherwise` is an option too: then
    /// that is what they are made of.
    pub(super) fn else_as(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        of: &ValueExpr,
        otherwise: &ValueExpr,
        ty: &Ty,
    ) -> bool {
        let part = match (self.keeps_option(cx, scope, otherwise), ty) {
            (true, Ty::Option(inner)) => &**inner,
            (true, _) => return false,
            (false, _) => ty,
        };
        let held = self.peek(cx, scope, of);
        matches!(held, Some(Ty::Option(held)) if self.fits_as_held(&held, part))
            && self.reads_as(cx, scope, otherwise, ty)
    }

    /// What the items are of in `list |> append(item)` (SPEC.md §7.40.3).
    pub(super) fn appended(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        list: &ValueExpr,
        item: &ValueExpr,
        asked: Option<&Ty>,
    ) -> Option<Ty> {
        let name = "Item".to_string();
        let one = Ty::ValueRef(name.clone());
        let result = Ty::List(Box::new(one.clone()));
        let given = [(list, result.clone()), (item, one)];
        let list = self.alone(cx, scope, list);
        if list.is_some_and(|ty| !matches!(ty.plain(), Ty::List(_))) {
            return None;
        }
        let parameters = [(name.clone(), "Type".to_string())];
        let mut bound = self.values_say(cx, scope, &parameters, &given);
        if let Some(asked) = asked {
            self.place_says(cx, scope, &parameters, &given, &result, asked, &mut bound);
        }
        bound.remove(&name)
    }

    /// Where the arguments leave a type parameter open, or what the call then
    /// gives is not what its place asks for: what the place says, when every
    /// argument can be read so (`let pays: List<Pay> := [] |> append(Cash)`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn place_says(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        parameters: &[Limited],
        given: &[(&ValueExpr, Ty)],
        result: &Ty,
        asked: &Ty,
        bound: &mut HashMap<String, Ty>,
    ) {
        let fits = |bound: &HashMap<String, Ty>| {
            self.becomes(&self.stands_for(result, bound), asked)
                && given.iter().all(|(value, pattern)| match pattern {
                    Ty::Function { .. } => true,
                    _ => self.reads_as(cx, scope, value, &self.stands_for(pattern, bound)),
                })
        };
        let known = (parameters.iter()).all(|(name, _)| bound.contains_key(name));
        if known && fits(bound) {
            return;
        }
        // Siblings do not mix through a type parameter, nor through the base
        // that the place asks for (SPEC.md §7.23.3).
        let each = self.each_says(cx, scope, parameters, given);
        let mix = (parameters.iter()).any(|(name, _)| {
            let said: Vec<&Ty> = each.iter().filter_map(|says| says.get(name)).collect();
            (said.iter()).any(|a| said.iter().any(|b| siblings(a, b).is_some()))
        });
        if mix {
            return;
        }
        // `Option<Pay>` asks for a `Pay` too.
        let mut said = asked;
        loop {
            let mut says = HashMap::new();
            if self.bind(result, said, parameters, &mut says).is_ok() {
                let mut all = bound.clone();
                all.extend(says);
                if fits(&all) {
                    *bound = all;
                    return;
                }
            }
            match said {
                Ty::Option(inner) => said = inner,
                _ => return,
            }
        }
    }

    /// What each of the values alone says that `parameters` stand for.
    fn each_says(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        parameters: &[Limited],
        given: &[(&ValueExpr, Ty)],
    ) -> Vec<HashMap<String, Ty>> {
        (given.iter())
            .map(|(value, pattern)| {
                let mut bound = HashMap::new();
                let says = (self.alone(cx, scope, value))
                    .is_some_and(|ty| self.bind(pattern, &ty, parameters, &mut bound).is_ok());
                if says { bound } else { HashMap::new() }
            })
            .collect()
    }

    /// What `parameters` stand for when each of `given` is given where the
    /// type beside it is asked, which has them in it: each one type for all
    /// that say something of it. Where no type is one for all, it is the first
    /// that is said, for the message.
    pub(super) fn values_say(
        &self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'_>,
        parameters: &[Limited],
        given: &[(&ValueExpr, Ty)],
    ) -> HashMap<String, Ty> {
        let each = self.each_says(cx, scope, parameters, given);
        let mut out = HashMap::new();
        for (name, _) in parameters {
            let types: Vec<(Ty, bool)> = (given.iter().zip(&each))
                .filter_map(|((value, _), says)| {
                    Some((says.get(name)?.clone(), self.says_itself(cx, scope, value)))
                })
                .collect();
            let first = types.iter().find(|(_, said)| *said).or(types.first());
            let Some((first, _)) = first.cloned() else {
                continue;
            };
            let one = match types.iter().all(|(ty, _)| *ty == first) {
                true => None,
                false => self.one_type(types, |ty| {
                    given.iter().zip(&each).all(|((value, pattern), says)| {
                        if !says.contains_key(name) {
                            return true;
                        }
                        let mut says = says.clone();
                        says.insert(name.clone(), ty.clone());
                        self.takes(cx, scope, value, &self.stands_for(pattern, &says))
                    })
                }),
            };
            out.insert(name.clone(), one.unwrap_or(first));
        }
        out
    }
}
