//! What the body of a constructor, an action or a deletion needs of the
//! expressions in it (SPEC.md §7.15.1): asked right before the line they
//! are in, so that what is not known there is proved where the body is
//! called.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::core::Ty;
use crate::run::{Bodies, Expr, FnStmt, Function, Need, Needed, Places, Refined, Role};
use crate::states::reads;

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
        Expr::Once { ty, of, item } => {
            under(of, &same);
            under(item, &|cond| Expr::Once {
                ty: ty.clone(),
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
pub fn made_in(body: &[FnStmt], functions: &[Function]) -> Vec<usize> {
    let mut called = Vec::new();
    crate::functions::typed_block_calls(body, &mut called);
    called.retain(|k| functions[*k].makes().is_some());
    called
}

/// What the function `f`, whose role is [`Role::Asks`], does: it gives
/// `false` where what it asks for does not hold, and otherwise `true`; what
/// an earlier need asks is asked for itself. Those that `settled` knows,
/// which hold wherever the constructor is called as it may be, are not
/// asked.
pub fn whether(f: &Function, settled: &dyn Fn(usize) -> bool) -> Vec<FnStmt> {
    let (_, which) = f.asks().expect("a function that asks");
    let mut body = whether_in(&f.body, which, settled, &mut 0, false);
    // What can only end in `true` need not be read to its end.
    let last = body.iter().rposition(|s| says_no(std::slice::from_ref(s)));
    body.truncate(last.map_or(0, |last| last + 1));
    body.push(FnStmt::Return(Expr::Bool(true)));
    let mut read = BTreeSet::new();
    loop {
        let before = read.len();
        read_by(&body, &mut read);
        if read.len() == before {
            break;
        }
    }
    without_unread(&mut body, &read);
    // Nothing is read after a `return`.
    if let Some(end) = body.iter().position(|s| matches!(s, FnStmt::Return(_))) {
        body.truncate(end + 1);
    }
    body
}

/// Whether some `return` in `body` may give `false`.
fn says_no(body: &[FnStmt]) -> bool {
    let mut no = false;
    crate::belongs::each(body, &mut |s| {
        no |= matches!(s, FnStmt::Return(e) if !matches!(e, Expr::Bool(true)));
    });
    no
}

/// Whether what `body` answers, or a slot of `read`, comes from it.
fn matters(body: &[FnStmt], read: &BTreeSet<usize>) -> bool {
    let mut found = false;
    crate::belongs::each(body, &mut |s| {
        found |= match s {
            FnStmt::Return(_) => true,
            FnStmt::Let { slot, .. } => read.contains(slot),
            _ => false,
        }
    });
    found
}

/// Adds to `read` the slots that the statements of `body` that matter read.
fn read_by(body: &[FnStmt], read: &mut BTreeSet<usize>) {
    for s in body {
        if !matters(std::slice::from_ref(s), read) {
            continue;
        }
        match s {
            FnStmt::Let { value: e, .. }
            | FnStmt::Return(e)
            | FnStmt::If { cond: e, .. }
            | FnStmt::Match { of: e, .. } => reads(e, read),
            FnStmt::For {
                from,
                to,
                invariants,
                ..
            } => {
                let rules = invariants.iter().map(|rule| &rule.expr);
                [from, to]
                    .into_iter()
                    .chain(rules)
                    .for_each(|e| reads(e, read));
            }
            _ => {}
        }
        s.blocks().into_iter().for_each(|b| read_by(b, read));
    }
}

/// Takes out of `body` what does not matter when only `read` is read.
fn without_unread(body: &mut Vec<FnStmt>, read: &BTreeSet<usize>) {
    body.retain(|s| matters(std::slice::from_ref(s), read));
    for s in body {
        match s {
            FnStmt::If {
                then, otherwise, ..
            } => {
                without_unread(then, read);
                without_unread(otherwise, read);
            }
            FnStmt::For { body, .. } => without_unread(body, read),
            FnStmt::Match { arms, .. } => {
                arms.iter_mut().for_each(|arm| without_unread(arm, read));
            }
            _ => {}
        }
    }
}

/// [`whether`] of the block `body`, `next` being the number of the first
/// need in it.
fn whether_in(
    body: &[FnStmt],
    which: Option<usize>,
    settled: &dyn Fn(usize) -> bool,
    next: &mut usize,
    looped: bool,
) -> Vec<FnStmt> {
    let mut out = Vec::new();
    // What the needs passed ask, said in one test: in a test each, every
    // later one would be read under all those before it.
    let mut asked: Option<Expr> = None;
    let holds = which.is_some();
    for s in body {
        // A test is asked before anything it reads changes.
        let goes_on = match s {
            FnStmt::Check { .. } | FnStmt::Return(_) => true,
            FnStmt::Let { slot, .. } => times(body, *slot) == 1,
            _ => false,
        };
        if !goes_on {
            out.extend(asked.take().map(|asked| ended(not(asked), holds)));
        }
        let mut block = |b: &[FnStmt], looped: bool| whether_in(b, which, settled, next, looped);
        out.push(match s {
            FnStmt::Check { cond, .. } => {
                let k = *next;
                *next += 1;
                let cond = cond.without_places();
                if which.is_some_and(|which| k > which) || settled(k) {
                    continue;
                }
                if which == Some(k) {
                    out.extend(asked.take().map(|asked| ended(not(asked), true)));
                    out.push(match looped {
                        true => ended(not(cond), false),
                        false => FnStmt::Return(cond),
                    });
                    continue;
                }
                asked = Some(match asked {
                    Some(asked) => Expr::And(Box::new(asked), Box::new(cond)),
                    None => cond,
                });
                continue;
            }
            FnStmt::Return(_) => FnStmt::Return(match (asked.take(), holds) {
                (Some(asked), false) => asked,
                _ => Expr::Bool(true),
            }),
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
                keeps,
                written,
                body,
            } => FnStmt::For {
                slot: *slot,
                from: from.without_places(),
                to: to.without_places(),
                invariants: invariants.clone(),
                keeps: keeps.clone(),
                written: written.clone(),
                body: block(body, true),
            },
            FnStmt::Match { of, arms } => FnStmt::Match {
                of: of.without_places(),
                arms: arms.iter().map(|arm| block(arm, looped)).collect(),
            },
            other => unreachable!("a constructor has no {other:?}"),
        });
    }
    out.extend(asked.map(|asked| ended(not(asked), holds)));
    out
}

/// How many statements of `body`, at any depth, set `slot`.
fn times(body: &[FnStmt], slot: usize) -> usize {
    let mut found = 0;
    crate::belongs::each(body, &mut |s| {
        found += usize::from(matches!(s, FnStmt::Let { slot: k, .. } if *k == slot));
    });
    found
}

/// `if cond { return holds }`.
fn ended(cond: Expr, holds: bool) -> FnStmt {
    FnStmt::If {
        cond,
        then: vec![FnStmt::Return(Expr::Bool(holds))],
        otherwise: Vec::new(),
    }
}

/// The constructors, those of each group calling only those of the groups
/// before it: none calls itself, also not through others.
pub fn called_first(functions: &[Function]) -> Vec<Vec<usize>> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut left: Vec<(usize, Vec<usize>)> = (0..functions.len())
        .filter(|k| functions[*k].makes().is_some())
        .map(|k| (k, made_in(&functions[k].body, functions)))
        .collect();
    while !left.is_empty() {
        let waits: HashSet<usize> = left.iter().map(|(k, _)| *k).collect();
        let (later, ready): (Vec<_>, Vec<_>) =
            (left.into_iter()).partition(|(_, calls)| calls.iter().any(|c| waits.contains(c)));
        assert!(!ready.is_empty(), "no constructor calls itself");
        groups.push(ready.into_iter().map(|(k, _)| k).collect());
        left = later;
    }
    groups
}

/// What a constructor that another body calls needs, as that body asks it.
struct Asking {
    /// Each of its own needs, and one for each constructor it calls:
    /// however deep the calls go, a call asks no more than these.
    needs: Vec<Need>,
    /// For each of `needs`, the function that says whether it holds.
    each: Vec<usize>,
    /// The function that says whether all of them hold.
    all: usize,
}

/// Asks in every constructor, action and deletion what the constructors
/// it calls need, by functions added for it.
pub(crate) fn of_constructors(functions: &mut Vec<Function>, bodies: &mut [Bodies]) {
    let mut called: HashSet<usize> = HashSet::new();
    for f in functions.iter() {
        called.extend(made_in(&f.body, functions));
    }
    for action in bodies
        .iter()
        .flat_map(|b| b.actions.iter().chain(&b.deletions))
    {
        called.extend(made_in(&action.body, functions));
    }
    let mut asking: HashMap<usize, Asking> = HashMap::new();
    for k in called_first(functions).into_iter().flatten() {
        let body = std::mem::take(&mut functions[k].body);
        if called.contains(&k) {
            let asks = asks_of(
                k,
                &functions[k],
                ask_once(&body, functions, &asking),
                functions.len(),
            );
            asking.insert(k, asks.0);
            functions.extend(asks.1);
        }
        functions[k].body = ask(body, &asking);
    }
    for b in bodies {
        for action in b.actions.iter_mut().chain(&mut b.deletions) {
            let body = std::mem::take(&mut action.body);
            action.body = ask(body, &asking);
        }
    }
}

/// What the constructor `f`, at `k`, whose body is `body`, needs, and the
/// functions that say whether it holds, the first of them at `next`.
fn asks_of(k: usize, f: &Function, body: Vec<FnStmt>, next: usize) -> (Asking, Vec<Function>) {
    let mut needs = Vec::new();
    needs_of(&body, &mut needs);
    let says = |which: Option<usize>, what: String| Function {
        name: format!("{} needs {what}", f.name),
        params: f.params.clone(),
        result: Ty::Bool,
        requires: Vec::new(),
        path: String::new(),
        sites: Vec::new(),
        pasted: Vec::new(),
        read_names: Default::default(),
        let_types: f.let_types.clone(),
        body: body.clone(),
        commits: Vec::new(),
        fails: Vec::new(),
        declared: None,
        role: Role::Asks { of: k, which },
        refined: Refined {
            params: f.refined.params.clone(),
            result: Some(Ty::Bool),
            lets: f.refined.lets.clone(),
            ..Refined::default()
        },
    };
    let each = (0..needs.len()).map(|k| says(Some(k), (k + 1).to_string()));
    let functions: Vec<Function> = each.chain([says(None, "all".to_string())]).collect();
    let asking = Asking {
        needs: (needs.into_iter().cloned())
            .map(|need| Need {
                within: need.within.or(Some(f.name.clone())),
                ..need
            })
            .collect(),
        each: (0..functions.len() - 1).map(|k| next + k).collect(),
        all: next + functions.len() - 1,
    };
    (asking, functions)
}

/// The constructor that `e` calls, with the place and the arguments.
fn call_of(e: &Expr) -> Option<(usize, usize, Vec<Expr>)> {
    let Expr::At { site, of } = e else {
        return None;
    };
    let Expr::Call { function, args, .. } = &**of else {
        return None;
    };
    let args = args.iter().map(Expr::without_places).collect();
    Some((*function, *site, args))
}

/// `body` with each thing the constructors it calls need asked before each
/// line.
fn ask(body: Vec<FnStmt>, asking: &HashMap<usize, Asking>) -> Vec<FnStmt> {
    before_each(body, &|e| {
        let Some((k, site, args)) = call_of(e) else {
            return Vec::new();
        };
        let Some(asks) = asking.get(&k) else {
            return Vec::new();
        };
        (asks.needs.iter().zip(&asks.each).enumerate())
            .map(|(which, (need, function))| {
                let need = Need {
                    of: Some((k, which)),
                    site,
                    ..need.clone()
                };
                let args = args.clone();
                let function = *function;
                let call = Expr::Call {
                    function,
                    args,
                    written: Places::default(),
                };
                (need, call)
            })
            .collect()
    })
}

/// `body` with all that a constructor it calls needs asked as one.
fn ask_once(
    body: &[FnStmt],
    functions: &[Function],
    asking: &HashMap<usize, Asking>,
) -> Vec<FnStmt> {
    before_each(body.to_vec(), &|e| {
        let Some((k, site, args)) = call_of(e) else {
            return Vec::new();
        };
        let Some(asks) = asking.get(&k) else {
            return Vec::new();
        };
        let need = match asks.needs.as_slice() {
            [] => return Vec::new(),
            [need] => Need {
                site,
                ..need.clone()
            },
            _ => Need {
                what: Needed::Call(functions[k].name.clone()),
                of: None,
                within: None,
                site,
            },
        };
        let function = asks.all;
        let call = Expr::Call {
            function,
            args,
            written: Places::default(),
        };
        vec![(need, call)]
    })
}
