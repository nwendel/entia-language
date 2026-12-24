//! What the body of a constructor, an action or a deletion needs of the
//! expressions in it (SPEC.md §7.15.1): asked right before the line they
//! are in, so that what is not known there is proved where the body is
//! called.

use crate::core::Ty;
use crate::run::{Bodies, Expr, FnStmt, Function, Need, Refined, Role};

/// What an expression needs where it is worked out, with what says that it
/// is so.
pub(crate) type Asked = Vec<(Need, Expr)>;

fn not(e: Expr) -> Expr {
    Expr::Not(Box::new(e))
}

/// `body` with a `Check` in front of each line for what `asks` says that
/// the expressions in it need.
pub(crate) fn before_each(body: Vec<FnStmt>, asks: &dyn Fn(&Expr) -> Asked) -> Vec<FnStmt> {
    let mut out = Vec::new();
    for mut statement in body {
        let mut found = Vec::new();
        match &mut statement {
            FnStmt::Let { value: e, .. } | FnStmt::Return(e) | FnStmt::Check { cond: e, .. } => {
                asked(e, asks, &mut found);
            }
            FnStmt::If {
                cond,
                then,
                otherwise,
            } => {
                asked(cond, asks, &mut found);
                for block in [then, otherwise] {
                    *block = before_each(std::mem::take(block), asks);
                }
            }
            FnStmt::For { from, to, body, .. } => {
                asked(from, asks, &mut found);
                asked(to, asks, &mut found);
                *body = before_each(std::mem::take(body), asks);
            }
            FnStmt::Match { of, arms } => {
                asked(of, asks, &mut found);
                for arm in arms {
                    *arm = before_each(std::mem::take(arm), asks);
                }
            }
            _ => {}
        }
        out.extend(
            found
                .into_iter()
                .map(|(need, cond)| FnStmt::Check { cond, need }),
        );
        out.push(statement);
    }
    out
}

/// What `e` and the expressions in it need, in the order they are worked
/// out, each with what says that it is so wherever `e` comes to ask it.
fn asked(e: &Expr, asks: &dyn Fn(&Expr) -> Asked, out: &mut Asked) {
    let mut under = |e: &Expr, says: &dyn Fn(Expr) -> Expr| {
        let mut inner = Vec::new();
        asked(e, asks, &mut inner);
        out.extend(inner.into_iter().map(|(need, cond)| (need, says(cond))));
    };
    let or = |a: Expr, b: Expr| Expr::Or(Box::new(a), Box::new(b));
    let same = |cond: Expr| cond;
    match e {
        // What is read only on some runs is needed only on those.
        Expr::And(left, right) | Expr::Implies(left, right) => {
            under(left, &same);
            under(right, &|cond| or(not((**left).clone()), cond));
        }
        Expr::Or(left, right) => {
            under(left, &same);
            under(right, &|cond| or((**left).clone(), cond));
        }
        Expr::Choose {
            cond: test,
            then,
            otherwise,
        } => {
            under(test, &same);
            under(then, &|cond| or(not((**test).clone()), cond));
            under(otherwise, &|cond| or((**test).clone(), cond));
        }
        Expr::Else { of, otherwise, .. } => {
            under(of, &same);
            under(otherwise, &|cond| {
                or(not(Expr::IsNone(Box::new((**of).clone()))), cond)
            });
        }
        // `item` reads the item as parameter 0.
        Expr::ListAll { element, of, item } => {
            under(of, &same);
            under(item, &|cond| Expr::ListAll {
                element: element.clone(),
                of: of.clone(),
                item: Box::new(cond),
            });
        }
        Expr::ListMap { of, .. } => under(of, &same),
        Expr::ListUpdate { of, position, .. } => {
            under(of, &same);
            under(position, &same);
        }
        _ => {
            for child in e.children() {
                under(child, &same);
            }
        }
    }
    out.extend(asks(e));
}

/// The needs of `body`, in the order they are written.
fn needs_of<'b>(body: &'b [FnStmt], out: &mut Vec<&'b Need>) {
    for s in body {
        if let FnStmt::Check { need, .. } = s {
            out.push(need);
        }
        s.blocks().into_iter().for_each(|b| needs_of(b, out));
    }
}

/// The constructors `body` calls.
fn made_in(body: &[FnStmt], functions: &[Function]) -> Vec<usize> {
    let mut called = Vec::new();
    crate::functions::typed_block_calls(body, &mut called);
    called.retain(|k| functions[*k].makes().is_some());
    called
}

/// The body that says whether need `which` of `body` holds, `next` being
/// the number of the first need in it: it gives `false` where that need
/// does not hold, and otherwise `true`; what an earlier one asks is asked
/// for itself.
fn whether(body: &[FnStmt], which: usize, next: &mut usize, looped: bool) -> Vec<FnStmt> {
    let mut out = Vec::new();
    for s in body {
        let mut block = |b: &[FnStmt], looped: bool| whether(b, which, next, looped);
        out.push(match s {
            FnStmt::Check { cond, .. } => {
                let k = *next;
                *next += 1;
                let cond = cond.without_places();
                match k == which {
                    true if !looped => {
                        out.push(FnStmt::Return(cond));
                        continue;
                    }
                    true => ended(not(cond), false),
                    false if k < which => ended(not(cond), true),
                    false => continue,
                }
            }
            FnStmt::Return(_) => FnStmt::Return(Expr::Bool(true)),
            FnStmt::Let { slot, value } => FnStmt::Let {
                slot: *slot,
                value: value.without_places(),
            },
            FnStmt::If {
                cond,
                then,
                otherwise,
            } => FnStmt::If {
                cond: cond.without_places(),
                then: block(then, looped),
                otherwise: block(otherwise, looped),
            },
            FnStmt::For {
                slot,
                from,
                to,
                invariants,
                body,
            } => FnStmt::For {
                slot: *slot,
                from: from.without_places(),
                to: to.without_places(),
                invariants: invariants.clone(),
                body: block(body, true),
            },
            FnStmt::Match { of, arms } => FnStmt::Match {
                of: of.without_places(),
                arms: arms.iter().map(|arm| block(arm, looped)).collect(),
            },
            other => unreachable!("a constructor has no {other:?}"),
        });
    }
    // Nothing is read after a `return`.
    if let Some(end) = out.iter().position(|s| matches!(s, FnStmt::Return(_))) {
        out.truncate(end + 1);
    }
    out
}

/// `if cond { return holds }`.
fn ended(cond: Expr, holds: bool) -> FnStmt {
    FnStmt::If {
        cond,
        then: vec![FnStmt::Return(Expr::Bool(holds))],
        otherwise: Vec::new(),
    }
}

/// Asks in every constructor, action and deletion what the constructors
/// it calls need, by functions added for it.
pub(crate) fn of_constructors(functions: &mut Vec<Function>, bodies: &mut [Bodies]) {
    // Those called first: none calls itself, also not through others.
    let mut order: Vec<usize> = Vec::new();
    let makers = |functions: &[Function]| -> Vec<usize> {
        (0..functions.len())
            .filter(|k| functions[*k].makes().is_some())
            .collect()
    };
    let all = makers(functions);
    while order.len() < all.len() {
        let ready: Vec<usize> = (all.iter().copied())
            .filter(|k| !order.contains(k))
            .filter(|k| {
                let called = made_in(&functions[*k].body, functions);
                called.iter().all(|c| order.contains(c))
            })
            .collect();
        assert!(!ready.is_empty(), "no constructor calls itself");
        order.extend(ready);
    }
    // Per constructor that some body calls, what says that each of its
    // needs holds.
    let mut asking: Vec<Option<Vec<usize>>> = vec![None; functions.len()];
    for k in order {
        let body = std::mem::take(&mut functions[k].body);
        functions[k].body = ask(body, functions, &mut asking);
    }
    for b in bodies {
        for action in b.actions.iter_mut().chain(&mut b.deletions) {
            let body = std::mem::take(&mut action.body);
            action.body = ask(body, functions, &mut asking);
        }
    }
}

/// `body` with what the constructors it calls need asked before each line.
fn ask(
    body: Vec<FnStmt>,
    functions: &mut Vec<Function>,
    asking: &mut [Option<Vec<usize>>],
) -> Vec<FnStmt> {
    let called = made_in(&body, functions);
    if called.is_empty() {
        return body;
    }
    for k in called {
        if asking[k].is_none() {
            let f = functions[k].clone();
            let mut needs = Vec::new();
            needs_of(&f.body, &mut needs);
            let mut asked = Vec::new();
            for which in 0..needs.len() {
                asked.push(functions.len());
                functions.push(Function {
                    name: format!("{} needs {}", f.name, which + 1),
                    params: f.params.clone(),
                    result: Ty::Bool,
                    requires: Vec::new(),
                    path: String::new(),
                    sites: Vec::new(),
                    pasted: Vec::new(),
                    let_types: f.let_types.clone(),
                    body: whether(&f.body, which, &mut 0, false),
                    commits: Vec::new(),
                    fails: Vec::new(),
                    role: Role::Asks,
                    refined: Refined {
                        params: f.refined.params.clone(),
                        result: Some(Ty::Bool),
                        lets: f.refined.lets.clone(),
                        ..Refined::default()
                    },
                });
            }
            asking[k] = Some(asked);
        }
    }
    let functions = &*functions;
    before_each(body, &|e| {
        let Expr::At { site, of } = e else {
            return Vec::new();
        };
        let Expr::Call { function, args } = &**of else {
            return Vec::new();
        };
        let Some(asked) = asking.get(*function).and_then(Option::as_ref) else {
            return Vec::new();
        };
        let constructor = &functions[*function];
        let mut needs = Vec::new();
        needs_of(&constructor.body, &mut needs);
        (needs.into_iter().zip(asked).enumerate())
            .map(|(k, (need, asks))| {
                let need = Need {
                    what: need.what.clone(),
                    of: Some((*function, k)),
                    within: Some(need.within.clone().unwrap_or(constructor.name.clone())),
                    site: *site,
                };
                let args = args.iter().map(Expr::without_places).collect();
                let cond = Expr::Call {
                    function: *asks,
                    args,
                };
                (need, cond)
            })
            .collect()
    })
}
