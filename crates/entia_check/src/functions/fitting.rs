//! Where a value of one type is expected and one of another type is given
//! (SPEC.md §7.63): one rule says whether it fits, and what then becomes of
//! the value, also of what it holds at any depth. A type that holds a narrower
//! one fits where the same type holding a wider one is expected: a list, an
//! option, a value made from one with type parameters, and a function, whose
//! parameters go the other way.

use super::kept::Written;
use super::{Given, Instance, Take, take_sides, widens};
use crate::Checker;
use crate::core::{Field, Ty};
use crate::run::{Expr, FnStmt, Function as RunFunction, Refined, Role};
use entia_diagnostics::Span;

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
    /// Made again by a function of its own: a value made for other types, or
    /// a function of another type.
    Remade { found: Ty, target: Ty },
}

/// What a value or a function that is remade is made of, each as what is
/// expected.
enum Parts {
    /// The fields.
    Value(Vec<Way>),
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
    Function(Vec<Route>, Box<Route>),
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
            // What the second is given reaches the first last.
            (Route::Function(a, given), Route::Function(b, gives)) => {
                Route::function(both(b, a), given.then(*gives))
            }
            (Route::Again(from, _), Route::Again(_, to)) => Route::Again(from, to),
            (first, next) => Route::Then(Box::new(first), Box::new(next)),
        }
    }
}

/// A function type that is read as another, or a value made for some types
/// that is read as one made for others, somewhere in the program.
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
type Looked = Vec<(Ty, Ty)>;

impl Way {
    /// Whether a function of the run form is made for it.
    pub(super) fn remakes(&self) -> bool {
        match self {
            Way::Same => false,
            Way::Remade { .. } => true,
            Way::Proved { way, .. } | Way::Side { way, .. } => way.remakes(),
            Way::Case { held, .. } | Way::Some(held) | Way::Option { held, .. } => held.remakes(),
            Way::List { item, .. } => item.remakes(),
        }
    }

    fn proves(&self) -> bool {
        match self {
            Way::Same | Way::Remade { .. } => false,
            Way::Proved { .. } => true,
            Way::Side { way, .. } => way.proves(),
            Way::Case { held, .. } | Way::Some(held) | Way::Option { held, .. } => held.proves(),
            Way::List { item, .. } => item.proves(),
        }
    }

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
        self.way_in(found, target, &mut Vec::new())
    }

    /// Whether a value of type `found` may be given where `target` is
    /// expected, if need be with rules to prove (SPEC.md §7.23.3).
    pub(crate) fn becomes(&self, found: &Ty, target: &Ty) -> bool {
        self.way(found, target).is_some()
    }

    /// Whether it may without anything to prove, as what a type holds must.
    pub(crate) fn fits_as_held(&self, found: &Ty, target: &Ty) -> bool {
        self.held_way(found, target, &mut Vec::new()).is_some()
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

    fn way_in(&self, found: &Ty, target: &Ty, looked: &mut Looked) -> Option<Way> {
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
        // Refinements of one base that do not fit are siblings, or a base
        // inside a list (SPEC.md §7.23.3).
        if found.erased() == target.erased() {
            return None;
        }
        // A case where its choice is expected (SPEC.md §7.29.4).
        if let Ty::Choice(choice) = target
            && let Some((case, held)) = self.case_way(found, choice, looked)
        {
            return Some(Way::Case {
                choice: choice.clone(),
                case,
                held: Box::new(held),
            });
        }
        // The option that holds it (SPEC.md §7.17.5).
        if let Ty::Option(inner) = target
            && let Some(held) = self.way_in(found, inner, looked)
        {
            return Some(Way::Some(Box::new(held)));
        }
        match (found, target) {
            (Ty::Option(from), Ty::Option(to)) => {
                let held = Box::new(self.held_way(from, to, looked)?);
                Some(Way::Option {
                    from: (**from).clone(),
                    to: (**to).clone(),
                    held,
                })
            }
            (Ty::List(from), Ty::List(to)) => {
                let item = Box::new(self.held_way(from, to, looked)?);
                Some(Way::List {
                    from: (**from).clone(),
                    to: (**to).clone(),
                    item,
                })
            }
            (Ty::ValueRef(_), Ty::ValueRef(_)) | (Ty::Function { .. }, Ty::Function { .. }) => {
                let pair = (found.clone(), target.clone());
                if !looked.contains(&pair) {
                    let before = looked.len();
                    looked.push(pair);
                    if self.parts_in(found, target, looked).is_none() {
                        looked.truncate(before);
                        return None;
                    }
                }
                Some(Way::Remade {
                    found: found.clone(),
                    target: target.clone(),
                })
            }
            // One of a refinement is one of its base.
            (Ty::Refined { base, .. }, _) => self.way_in(base, target, looked),
            // What becomes one of the base, and then keeps the rules.
            (_, Ty::Refined { name, base }) => {
                let way = self.way_in(found, base, looked)?;
                Some(way.proved(vec![self.refinement_index(name)]))
            }
            _ => None,
        }
    }

    /// The same for what another type holds: nothing is proved of it, since a
    /// list has any number of items.
    fn held_way(&self, found: &Ty, target: &Ty, looked: &mut Looked) -> Option<Way> {
        (self.way_in(found, target, looked)).filter(|way| !way.proves())
    }

    /// The case of `choice` that a value of type `found` becomes, and how
    /// (SPEC.md §7.29.4): the one it is of, or the only one that takes it.
    fn case_way(&self, found: &Ty, choice: &str, looked: &mut Looked) -> Option<(usize, Way)> {
        if let Some(case) = self.case_of(found, choice) {
            return Some((case, Way::Same));
        }
        let mut takes = Vec::new();
        for (case, ty) in self.choice_cases(choice).iter().enumerate() {
            if let Some(way) = ty.as_ref().and_then(|ty| self.way_in(found, ty, looked)) {
                takes.push((case, way));
            }
        }
        match takes.len() {
            1 => takes.pop(),
            _ => None,
        }
    }

    /// The first side of a combination that fits where `target` is expected,
    /// also through a side that is a combination itself (SPEC.md §7.31.4).
    fn side_way(&self, found: &Ty, target: &Ty, looked: &mut Looked) -> Option<(Vec<Take>, Way)> {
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
        let (takes, way) = self.side_way(found, target, &mut Vec::new())?;
        Some(Way::Side {
            takes,
            way: Box::new(way),
        })
    }

    /// What a value or a function of type `found` is made of, as what `target`
    /// is made of; `None` where one of them does not fit.
    fn parts(&self, found: &Ty, target: &Ty) -> Option<Parts> {
        self.parts_in(found, target, &mut vec![(found.clone(), target.clone())])
    }

    fn parts_in(&self, found: &Ty, target: &Ty, looked: &mut Looked) -> Option<Parts> {
        match (found, target) {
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
                    .map(|(a, b)| {
                        self.held_way(&self.resolve(&a.ty)?, &self.resolve(&b.ty)?, looked)
                    })
                    .collect::<Option<Vec<Way>>>()?;
                Some(Parts::Value(fields))
            }
            (
                Ty::Function { params, result },
                Ty::Function {
                    params: given,
                    result: asked,
                },
            ) if params.len() == given.len() => {
                let params = (params.iter().zip(given))
                    .map(|(own, given)| self.held_way(given, own, looked))
                    .collect::<Option<Vec<Way>>>()?;
                let result = Box::new(self.held_way(result, asked, looked)?);
                Some(Parts::Function { params, result })
            }
            _ => None,
        }
    }

    /// The route from `found` to `target`; `None` where it does not fit
    /// without a proof.
    pub(super) fn route(&self, found: &Ty, target: &Ty) -> Option<Route> {
        let way = self.held_way(found, target, &mut Vec::new())?;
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

    /// `of` made what `way` says, written at `span` of the file `path`.
    pub(super) fn follow(&mut self, path: &str, span: Span, way: &Way, of: Expr) -> Expr {
        match way {
            Way::Same => of,
            Way::Proved { way, rules } => {
                let of = self.follow(path, span, way, of);
                self.refine(span, of, rules.clone())
            }
            Way::Side { takes, way } => {
                let of = take_sides(of, takes.clone());
                self.follow(path, span, way, of)
            }
            Way::Case { choice, case, held } => {
                let of = Box::new(self.follow(path, span, held, of));
                Expr::Case {
                    choice: self.choice_index(choice),
                    case: *case,
                    of,
                }
            }
            Way::Some(held) => Expr::Some(Box::new(self.follow(path, span, held, of))),
            Way::Option { from, to, held } => {
                let option = || Box::new(Expr::Param(0));
                let held = self.follow(path, span, held, Expr::Held(option()));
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
            Way::List { from, to, item } => Expr::ListMap {
                from: from.erased(),
                to: to.erased(),
                of: Box::new(of),
                item: Box::new(self.follow(path, span, item, Expr::Param(0))),
            },
            Way::Remade { found, target } => {
                let function = self.remade(path, span, found, target);
                self.at(
                    span,
                    Expr::Call {
                        function,
                        args: vec![of],
                    },
                )
            }
        }
    }

    /// The function of the run form that makes a `target` of a `found`, made
    /// the first time, where `path` and `span` say.
    fn remade(&mut self, path: &str, span: Span, found: &Ty, target: &Ty) -> usize {
        let known = |f: &&Fitted| f.found == *found && f.target == *target;
        if let Some(fitted) = self.fitted.iter().find(known) {
            return fitted.function;
        }
        let parts = self.parts(found, target).expect("what fits");
        let route = self.route(found, target).expect("what fits");
        let name = format!("{} as {}", found.text(), target.text());
        let own = Expr::Param(0);
        match parts {
            Parts::Value(fields) => {
                let params = [("value".to_string(), found.clone())];
                let function = self.make(name, &params, target);
                self.fitted.push(Fitted {
                    found: found.clone(),
                    target: target.clone(),
                    function,
                    call: None,
                    route,
                });
                let (Ty::ValueRef(from), Ty::ValueRef(to)) = (found, target) else {
                    unreachable!("values made for types");
                };
                let (from, to) = (self.value_index(from), self.value_index(to));
                self.body_of_made(path, function, |c| {
                    let fields = (fields.iter().enumerate())
                        .map(|(field, way)| {
                            let of = Expr::Field {
                                of: Box::new(own.clone()),
                                value: from,
                                field,
                            };
                            c.follow(path, span, way, of)
                        })
                        .collect();
                    c.at(span, Expr::Record { value: to, fields })
                });
                function
            }
            Parts::Function { params, result } => {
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
                self.body_of_made(path, call, |c| {
                    let mut args: Vec<Expr> = (params.iter().enumerate())
                        .map(|(k, way)| c.follow(path, span, way, Expr::Param(k)))
                        .collect();
                    args.push(Expr::Param(params.len()));
                    let called = Expr::Call {
                        function: through,
                        args,
                    };
                    let called = c.at(span, called);
                    c.follow(path, span, &result, called)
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
        let same = |way: &Way| matches!(way, Way::Same);
        if params.iter().all(same) && same(&result) {
            return (given, held);
        }
        let kept = (self.kept_types.iter()).any(|k| k.ty == *own && k.call == given.function);
        if kept && let [value] = &held[..] {
            let way = self.way(own, asked).expect("function types that fit");
            let value = self.follow(path, span, &way, value.clone());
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
                        .map(|(k, way)| c.follow(path, span, way, Expr::Param(k)))
                        .chain((params.len()..called.len()).map(Expr::Param))
                        .collect();
                    let call = Expr::Call {
                        function: given.function,
                        args,
                    };
                    let call = c.at(span, call);
                    c.follow(path, span, &result, call)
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
    fn make(&mut self, name: String, params: &[(String, Ty)], result: &Ty) -> usize {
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
    fn body_of_made(&mut self, path: &str, function: usize, body: impl FnOnce(&mut Self) -> Expr) {
        let sites = std::mem::take(&mut self.sites);
        let refine_sites = std::mem::take(&mut self.refine_sites);
        let expr = body(self);
        let sites = std::mem::replace(&mut self.sites, sites);
        self.refine_sites = refine_sites;
        let made = self.made_at(function);
        made.path = path.to_string();
        made.sites = sites;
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
