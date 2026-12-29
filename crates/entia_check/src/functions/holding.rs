//! What is to be proved of a value that becomes another type because of what
//! it holds (SPEC.md §7.63.7): a `List<Int>` is a `List<Positive>` where every item
//! is above 0. The function that makes the one of the other (`fitting`)
//! `requires` it, so it is proved wherever one becomes the other, as what any
//! function requires.

use super::fitting::{Parts, Place, Way};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Expr, Invariant, Places, Requires};
use entia_diagnostics::Span;

/// The function that says whether a rule holds of what a type holds that another
/// is made of (SPEC.md §7.63.7).
#[derive(Debug, Clone)]
pub(crate) struct Holds {
    found: Ty,
    target: Ty,
    asks: Asks,
    function: usize,
}

/// What is asked of a value that becomes another type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Asks {
    /// One rule, by its place among the invariants of the program, of the
    /// refinement with this index.
    One { rule: usize, refinement: usize },
    /// Every rule of every refinement, as `is` does (SPEC.md §7.61.1): those of
    /// what is inside first, as a rule is proved to work for a sound value only.
    All,
}

impl Asks {
    /// Whether it asks something of what becomes one of these refinements.
    fn of(self, rules: &[usize]) -> bool {
        match self {
            Asks::One { refinement, .. } => rules.contains(&refinement),
            Asks::All => !rules.is_empty(),
        }
    }
}

fn boxed(e: Expr) -> Box<Expr> {
    Box::new(e)
}

fn both(a: Option<Expr>, b: Option<Expr>) -> Option<Expr> {
    match (a, b) {
        (Some(a), Some(b)) => Some(Expr::And(boxed(a), boxed(b))),
        (a, b) => a.or(b),
    }
}

impl<'a> Checker<'a> {
    /// What the function `function` requires, which makes one type of another:
    /// each rule of a refinement that something inside has to keep. Nothing for
    /// any other function.
    pub(super) fn requires_of_made(&mut self, function: usize) -> Vec<Requires> {
        let Some(fitted) = self.fitted.iter().find(|f| f.function == function) else {
            return Vec::new();
        };
        let (found, target) = (fitted.found.clone(), fitted.target.clone());
        let way = self.way(&found, &target).expect("what fits");
        if !self.proves(&way) {
            return Vec::new();
        }
        let mut out = Vec::new();
        for rule in 0..self.invariants.len() {
            let Invariant {
                refinement, value, ..
            } = self.invariants[rule];
            let holds = match refinement {
                true => {
                    let refinement = value;
                    self.holds(&way, Asks::One { rule, refinement }, Expr::Param(0))
                }
                false => None,
            };
            if let Some(expr) = holds {
                out.push(Requires {
                    name: self.invariants[rule].name.clone(),
                    of: Some(self.refinement_order[value].to_string()),
                    expr,
                    at: None,
                });
            }
        }
        out
    }

    /// Whether what is asked holds of all that has to keep it where `of` becomes
    /// another as `way` says; `None` where nothing has to.
    pub(super) fn holds(&mut self, way: &Way, asks: Asks, of: Expr) -> Option<Expr> {
        match way {
            Way::Same => None,
            Way::Proved { way, rules } => {
                let inside = self.holds(way, asks, of.clone());
                if !asks.of(rules) {
                    return inside;
                }
                let of = self.follow(nowhere(), way, of);
                let refinement = match asks {
                    Asks::One { refinement, .. } => refinement,
                    Asks::All => rules[0],
                };
                let base = self.refined_base(self.refinement_order[refinement]);
                let own = match asks {
                    Asks::One { rule, .. } => Some(Expr::Once {
                        ty: base.expect("a refinement").erased(),
                        of: boxed(of),
                        // Its own calls are proved where it is declared.
                        item: boxed(self.invariants[rule].expr.without_places()),
                    }),
                    Asks::All => {
                        let mut keeps = None;
                        let own = Expr::once(&base?.clone(), of, |of| {
                            keeps = self.keeps_rules(rules, of);
                            keeps.clone().unwrap_or(Expr::Bool(true))
                        });
                        keeps.map(|_| own)
                    }
                };
                both(inside, own)
            }
            Way::Side { takes, way } => self.holds(way, asks, super::take_sides(of, takes.clone())),
            Way::Case { held, .. } | Way::Some(held) => self.holds(held, asks, of),
            Way::Option { from, held, .. } => {
                let option = || boxed(Expr::Param(0));
                let held = self.holds(held, asks, Expr::Held(option()))?;
                Some(Expr::Once {
                    ty: Ty::Option(Box::new(from.erased())),
                    of: boxed(of),
                    item: boxed(Expr::Or(boxed(Expr::IsNone(option())), boxed(held))),
                })
            }
            Way::List { from, item, .. } => Some(Expr::ListAll {
                element: from.erased(),
                item: boxed(self.holds(item, asks, Expr::Param(0))?),
                of: boxed(of),
            }),
            Way::Remade { found, target } => {
                let function = self.holds_in(found, target, asks)?;
                Some(Expr::Call {
                    function,
                    args: vec![of],
                    written: Places::default(),
                })
            }
        }
    }

    /// The function that says whether what is asked holds in a `found` that becomes a
    /// `target`, made the first time.
    fn holds_in(&mut self, found: &Ty, target: &Ty, asks: Asks) -> Option<usize> {
        let known = (self.holding.iter())
            .find(|h| h.asks == asks && h.found == *found && h.target == *target);
        if let Some(known) = known {
            return Some(known.function);
        }
        let such = |way: &Way| matches!(way, Way::Proved { rules, .. } if asks.of(rules));
        let way = Way::Remade {
            found: found.clone(),
            target: target.clone(),
        };
        if !self.any_way(&way, &such, &mut Vec::new()) {
            return None;
        }
        let what = match asks {
            Asks::One { rule, refinement } => format!(
                "{} of {}",
                self.invariants[rule].name, self.refinement_order[refinement]
            ),
            Asks::All => "the rules".to_string(),
        };
        let name = format!("{what} in {} as {}", found.text(), target.text());
        let function = self.make(name, &[("value".to_string(), found.clone())], &Ty::Bool);
        self.holding.push(Holds {
            found: found.clone(),
            target: target.clone(),
            asks,
            function,
        });
        let parts = self.parts(found, target).expect("what fits");
        self.body_of_made("", function, |c| {
            (c.holds_of_parts(found, target, &parts, asks)).expect("one of them asks it")
        });
        Some(function)
    }

    /// The body of [`Self::holds_in`]: that it holds of each part of parameter 0.
    fn holds_of_parts(
        &mut self,
        found: &Ty,
        target: &Ty,
        parts: &Parts,
        asks: Asks,
    ) -> Option<Expr> {
        let own = || boxed(Expr::Param(0));
        match (parts, found, target) {
            (Parts::Value(_) | Parts::Shape(_), Ty::ValueRef(name), _) => {
                let value = self.value_index(name);
                let mut all = None;
                for (k, way) in parts.ways().into_iter().enumerate() {
                    let field = match parts {
                        Parts::Shape(fields) => fields[k].0,
                        _ => k,
                    };
                    let of = Expr::Field {
                        of: own(),
                        value,
                        field,
                    };
                    all = both(all, self.holds(way, asks, of));
                }
                all
            }
            (Parts::Choice(cases), Ty::Choice(name), _) => {
                let choice = self.choice_index(name);
                let mut all = None;
                for (case, way) in cases.iter().enumerate() {
                    let of = Expr::CaseOf {
                        of: own(),
                        choice,
                        case,
                    };
                    let is = Expr::IsCase {
                        choice,
                        case,
                        of: own(),
                    };
                    let this = (self.holds(way, asks, of))
                        .map(|holds| Expr::Implies(boxed(is), boxed(holds)));
                    all = both(all, this);
                }
                all
            }
            // For whatever it is given: what the one is given then, and what it
            // gives.
            (Parts::Function { params, result }, _, Ty::Function { params: given, .. }) => {
                let count = given.len();
                let mut all = None;
                let mut args = Vec::new();
                for (k, way) in params.iter().enumerate() {
                    all = both(all, self.holds(way, asks, Expr::Param(k)));
                    args.push(self.follow(nowhere(), way, Expr::Param(k)));
                }
                args.push(Expr::Param(count));
                let kind = self.kept_type(found);
                let call = Expr::Call {
                    function: self.kept_types[kind].call,
                    args,
                    written: Places::default(),
                };
                let all = both(all, self.holds(result, asks, call))?;
                Some(Expr::ForEvery {
                    params: given.iter().map(Ty::kept).collect(),
                    item: boxed(all),
                })
            }
            _ => unreachable!("parts of `{}`", found.text()),
        }
    }
}

/// Where something is only read and nothing is proved.
fn nowhere() -> Place<'static> {
    let first = entia_diagnostics::Position { line: 1, column: 1 };
    Place {
        path: "",
        span: Span {
            start: first,
            end: first,
        },
        proves: false,
    }
}
