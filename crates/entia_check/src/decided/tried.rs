//! What the rounds of a loop do not keep (SPEC.md §7.46.16): the body is run on
//! a few small values, and what is not so before the first round of a loop or
//! after one is not worth a proof. That something was so in every run says
//! nothing: it is still to be proved. A run says nothing from where something that is
//! required does not hold: that is no run of the program.

use super::*;
use std::collections::BTreeSet;

/// What the rounds of a loop may keep.
pub struct Guessed<'p> {
    /// The slot of the loop's name.
    pub slot: usize,
    /// On what the function has; the parameters after its own are `firsts`.
    pub holds: &'p Expr,
    /// Lists, and how many of their first items are meant, or of those at other places,
    /// each by its number from 0, the parameter after those the function has.
    pub firsts: Vec<(&'p Expr, &'p Expr, Option<&'p Expr>)>,
    /// That a list has the items of the first of `firsts`, in some order.
    pub items: Option<&'p SameItems>,
}

/// That a list has the same items as another, each as often, in some order.
#[derive(Debug, Clone, PartialEq)]
pub struct SameItems {
    pub list: Expr,
    pub element: Ty,
    /// What the one has that the other has not.
    pub more: Vec<More>,
    /// Only some of the items of the other, each at most as often.
    pub some: bool,
}

/// One item more, or less, where `when` holds.
#[derive(Debug, Clone, PartialEq)]
pub struct More {
    pub when: Expr,
    pub item: Expr,
    pub less: bool,
}

/// How many times a body is run at most.
const RUNS: u64 = 80;
/// How many expressions all those runs may work out, and one of them.
const ALL_STEPS: usize = 3_000_000;
const RUN_STEPS: usize = 200_000;
/// The numbers that are given, the small ones first.
const SOME: [i64; 10] = [0, 1, 2, -1, 3, 5, 7, 10, -4, 100];
/// How many values are made at most until one keeps the rules of its type.
const TRIES: usize = 30;

/// From how deep in a value on the lists are empty and an option is `none`: a value
/// that contains itself has to end.
const ENDS: usize = 5;

/// What is looked at while a body runs.
pub(super) struct Watched<'p> {
    guesses: &'p [Guessed<'p>],
    wrong: Vec<bool>,
}

/// For each of `guesses` about the loops of `function`, whether some run shows
/// that it is wrong.
pub fn wrong(program: &Program, function: &Function, guesses: &[Guessed<'_>]) -> Vec<bool> {
    let ran = std::thread::scope(|scope| {
        let run = || {
            let mut wrong = vec![false; guesses.len()];
            let near = near(function);
            let mut left = ALL_STEPS;
            for seed in 0..RUNS {
                if left == 0 || wrong.iter().all(|wrong| *wrong) {
                    break;
                }
                let mut made = Made {
                    program,
                    next: seed,
                    small: seed < RUNS / 4,
                    near: &near,
                };
                let mut given = Vec::new();
                for ty in &function.refined.params {
                    given.extend(made.value(ty, 0));
                }
                if given.len() < function.params.len()
                    || !(function.requires.iter())
                        .all(|rule| made.holds(&rule.expr, given.clone(), &mut left))
                {
                    continue;
                }
                wrong = made.run(function, guesses, given, wrong, &mut left);
            }
            wrong
        };
        let thread = std::thread::Builder::new().stack_size(STACK);
        thread.spawn_scoped(scope, run).ok()?.join().ok()
    });
    ran.unwrap_or_else(|| vec![false; guesses.len()])
}

/// Makes small values, always the same.
struct Made<'p> {
    program: &'p Program,
    next: u64,
    small: bool,
    /// Numbers that what is run tells apart.
    near: &'p [i64],
}

/// The numbers that `function` and its rules write, and those next to them.
fn near(function: &Function) -> Vec<i64> {
    fn of(e: &Expr, out: &mut BTreeSet<i64>) {
        if let Expr::Int(n) = e {
            out.extend([n.saturating_sub(1), *n, n.saturating_add(1)]);
        }
        e.children().into_iter().for_each(|e| of(e, out));
    }
    fn of_block(block: &[FnStmt], out: &mut BTreeSet<i64>) {
        for s in block {
            s.exprs().into_iter().for_each(|e| of(e, out));
            s.blocks().into_iter().for_each(|b| of_block(b, out));
        }
    }
    let mut out = BTreeSet::new();
    of_block(&function.body, &mut out);
    let rules = function.requires.iter().map(|rule| &rule.expr);
    let ensures = function.refined.ensures.iter().map(|rule| &rule.expr);
    rules.chain(ensures).for_each(|e| of(e, &mut out));
    out.into_iter().filter(|n| !SOME.contains(n)).collect()
}

pub(super) const NOWHERE: Here = Here {
    part: None,
    own: false,
    pasted: false,
};

impl<'p> Made<'p> {
    /// The next of `many` numbers.
    fn one_of(&mut self, many: usize) -> usize {
        // The numbers of splitmix64.
        self.next = self.next.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.next;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        usize::try_from(z % many as u64).unwrap_or(0)
    }

    fn text(&mut self, of: &[&str]) -> Given {
        let k = self.one_of(of.len());
        Given::Text(of[k].to_string())
    }

    /// Some value of type `ty` that keeps its rules; `None` where none is found.
    fn value(&mut self, ty: &Ty, depth: usize) -> Option<Given> {
        if depth > 8 {
            return None;
        }
        let program = self.program;
        Some(match ty {
            Ty::Bool => Given::Bool(self.one_of(2) == 0),
            Ty::Int => {
                let k = self.one_of(match self.small {
                    true => 4,
                    false => SOME.len() + self.near.len(),
                });
                let near = || self.near[k - SOME.len()];
                Given::Int(SOME.get(k).copied().unwrap_or_else(near))
            }
            Ty::Decimal => {
                let some = ["0", "1", "0.5", "-1", "2.50", "10", "-0.25"];
                let k = self.one_of(some.len());
                Given::Dec(some[k].to_string())
            }
            Ty::String => self.text(&["a", "b", "", "ab", "a longer one", "7"]),
            Ty::Date => self.text(&["2026-01-01", "2026-01-02", "2025-12-31"]),
            Ty::Instant => self.text(&["2026-01-01T00:00:00Z", "2026-01-01T12:00:00Z"]),
            Ty::Identity { base, .. } => self.value(base, depth)?,
            Ty::List(of) => {
                let count = self.one_of(match depth {
                    0 => 5,
                    1..ENDS => 3,
                    _ => 1,
                });
                let items = (0..count).map(|_| self.value(of, depth + 1));
                Given::List(items.collect::<Option<_>>()?)
            }
            Ty::Option(of) => match self.one_of(3) {
                0 => Given::None,
                _ if depth >= ENDS => Given::None,
                _ => Given::Some(Box::new(self.value(of, depth + 1)?)),
            },
            Ty::Refined { name, base } => {
                let index = program.refinements.iter().position(|r| r.name == *name)?;
                self.keeping(depth, &mut |made| made.value(base, depth), &|given| {
                    let rules = program.invariants.iter();
                    let rules = rules.filter(|i| i.refinement && i.value == index);
                    rules.map(|i| (&i.expr, vec![given.clone()])).collect()
                })?
            }
            Ty::ValueRef(name) => {
                let index = program.values.iter().position(|v| v.name == *name)?;
                let many = program.value_fields.get(index)?.len();
                self.keeping(
                    depth,
                    &mut |made| {
                        let types = (0..many).map(|k| program.field_type(index, k));
                        let fields = types.map(|ty| made.value(ty?, depth + 1));
                        Some(Given::Record(fields.collect::<Option<_>>()?))
                    },
                    &|given| {
                        let Given::Record(fields) = given else {
                            return Vec::new();
                        };
                        let rules = program.invariants.iter();
                        let rules = rules.filter(|i| !i.refinement && i.value == index);
                        rules.map(|i| (&i.expr, fields.clone())).collect()
                    },
                )?
            }
            Ty::Choice(name) => {
                let choice = program.choices.iter().position(|c| c.name == *name)?;
                let many = program.choices[choice].typed.len();
                let first = self.one_of(many.max(1));
                // One that ends, where the first leads back too often.
                (0..many).find_map(|k| {
                    let case = (first + k) % many;
                    let inner = self.value(program.case_type(choice, case)?, depth + 1)?;
                    Some(Given::Case(case, Box::new(inner)))
                })?
            }
            Ty::EntityRef(name) | Ty::Aggregate(name) => self.entity(name, depth)?,
            Ty::Unidentified(_) | Ty::Deleted(_) | Ty::Function { .. } => return None,
        })
    }

    fn entity(&mut self, name: &str, depth: usize) -> Option<Given> {
        let program = self.program;
        let (fields, dims, shape) = match program.aggregates.iter().position(|a| a.name == *name) {
            Some(k) => {
                let of = &program.aggregates[k];
                (&of.fields, &of.dims, program.aggregate_shapes.get(k)?)
            }
            None => {
                let k = program.entities.iter().position(|e| e.name == *name)?;
                let of = &program.entities[k];
                (&of.fields, &of.dims, program.entity_shapes.get(k)?)
            }
        };
        // The type of a field with its refinements.
        fn typed<'t>(given: Option<&'t Vec<Option<Ty>>>, k: usize, plain: &'t Ty) -> &'t Ty {
            (given.and_then(|given| given.get(k)?.as_ref())).unwrap_or(plain)
        }
        let rules = program.bodies.iter().find(|b| b.owner == name);
        self.keeping(
            depth,
            &mut |made| {
                let mut parts = Vec::new();
                for (k, field) in fields.iter().enumerate() {
                    parts.push(made.value(typed(Some(&shape.fields), k, &field.ty), depth + 1)?);
                }
                for (d, dim) in dims.iter().enumerate() {
                    let state = made.one_of(dim.states.len().max(1));
                    let given = shape.states.get(d).and_then(|states| states.get(state));
                    let mut held = Vec::new();
                    for (k, field) in dim.states.get(state)?.fields.iter().enumerate() {
                        held.push(made.value(typed(given, k, &field.ty), depth + 1)?);
                    }
                    parts.push(Given::Case(state, Box::new(Given::Record(held))));
                }
                Some(Given::Record(parts))
            },
            &|given| {
                let rules = rules.iter().flat_map(|b| &b.invariants);
                rules
                    .map(|rule| (&rule.expr, vec![given.clone()]))
                    .collect()
            },
        )
    }

    /// The first value that `make` gives and that keeps the rules `asked` of it.
    #[allow(clippy::type_complexity)]
    fn keeping(
        &mut self,
        depth: usize,
        make: &mut dyn FnMut(&mut Self) -> Option<Given>,
        asked: &dyn Fn(&Given) -> Vec<(&'p Expr, Vec<Given>)>,
    ) -> Option<Given> {
        // Inside of another one that is tried again itself, fewer.
        for _ in 0..(TRIES >> depth.min(3)) {
            let given = make(self)?;
            let mut left = RUN_STEPS;
            let kept = asked(&given)
                .into_iter()
                .all(|(rule, params)| self.holds(rule, params, &mut left));
            if kept {
                return Some(given);
            }
        }
        None
    }

    /// Whether it is known that `rule` holds of `params`.
    fn holds(&self, rule: &'p Expr, params: Vec<Given>, left: &mut usize) -> bool {
        let none = no_rule();
        let mut run = Run::new(self.program, nothing_asked(&none));
        run.steps = (*left).min(RUN_STEPS);
        let steps = run.steps;
        let mut names = Names {
            params: params.iter().map(Given::known).collect(),
            lets: Vec::new(),
        };
        let holds = run.expr(rule, &mut names, NOWHERE);
        *left -= steps - run.steps;
        matches!(
            holds,
            Ok(Val {
                what: What::Bool(true),
                ..
            })
        )
    }

    /// Runs `function` on `given`: which of `guesses` are wrong, with those that are
    /// known to be.
    fn run(
        &self,
        function: &Function,
        guesses: &[Guessed<'_>],
        given: Vec<Given>,
        wrong: Vec<bool>,
        left: &mut usize,
    ) -> Vec<bool> {
        let none = no_rule();
        let mut run = Run::new(self.program, nothing_asked(&none));
        run.steps = (*left).min(RUN_STEPS);
        let steps = run.steps;
        run.watched = Some(Watched { guesses, wrong });
        let mut names = Names {
            params: given.iter().map(Given::known).collect(),
            lets: Vec::new(),
        };
        let here = Here {
            own: true,
            ..NOWHERE
        };
        // However it ends, what was seen on the way was so.
        let _ = run.block(&function.body, &mut names, here, &mut Way::default());
        *left -= steps - run.steps;
        run.watched.expect("just given").wrong
    }
}

/// No place and no rule has these.
fn no_rule() -> Rule {
    Rule {
        kind: "",
        name: String::new(),
        of: String::new(),
    }
}

fn nothing_asked(rule: &Rule) -> Asked<'_> {
    Asked {
        site: usize::MAX,
        of_call: false,
        rule,
        kept: None,
    }
}

impl<'p> Run<'p> {
    /// Looks at the guesses about the loop whose name is in `slot`, here before
    /// its first round or after one.
    pub(super) fn watch(&mut self, slot: usize, names: &mut Names) -> Got<()> {
        let Some(mut watched) = self.watched.take() else {
            return Ok(());
        };
        let mut ended = Ok(());
        for (guess, wrong) in watched.guesses.iter().zip(&mut watched.wrong) {
            if *wrong || guess.slot != slot {
                continue;
            }
            match self.is_wrong(guess, names) {
                Ok(is) => *wrong = is,
                Err(Stop::TooLong) => {
                    ended = Err(Stop::TooLong);
                    break;
                }
                // Where it is not known, it may be so.
                Err(_) => {}
            }
        }
        self.watched = Some(watched);
        ended
    }

    fn is_wrong(&mut self, guess: &'p Guessed<'p>, names: &mut Names) -> Got<bool> {
        let own = names.params.len();
        let depth = self.depth;
        let found = self.is_wrong_here(guess, names);
        names.params.truncate(own);
        self.depth = depth;
        found
    }

    fn is_wrong_here(&mut self, guess: &'p Guessed<'p>, names: &mut Names) -> Got<bool> {
        let mut firsts: Vec<Val> = Vec::new();
        for (list, count, at) in &guess.firsts {
            let list = self.expr(list, names, NOWHERE)?;
            let count = self.expr(count, names, NOWHERE)?;
            let (items, What::Int(count)) = (self.items(&list)?, &count.what) else {
                return Err(Stop::Unknown);
            };
            if let Some(at) = at {
                let mut read = Vec::new();
                for round in 0..*count {
                    names.params.push(Val::of(What::Int(round), By::default()));
                    let place = self.expr(at, names, NOWHERE);
                    names.params.pop();
                    let What::Int(place) = place?.what else {
                        return Err(Stop::Unknown);
                    };
                    let item = usize::try_from(place).ok().and_then(|n| items.get(n));
                    read.push(item.ok_or(Stop::Unknown)?.clone());
                }
                firsts.push(Val::of(What::List(Rc::new(read)), By::default()));
                continue;
            }
            // It says nothing of more items than there are.
            let some = usize::try_from(*count).ok().and_then(|n| items.get(..n));
            let Some(some) = some else {
                return Ok(false);
            };
            firsts.push(Val::of(What::List(Rc::new(some.to_vec())), By::default()));
        }
        if let Some(same) = guess.items {
            return self.has_other_items(same, &firsts[0], names);
        }
        names.params.extend(firsts);
        let holds = self.expr(guess.holds, names, NOWHERE)?;
        Ok(matches!(holds.what, What::Bool(false)))
    }

    fn has_other_items(&mut self, same: &'p SameItems, of: &Val, names: &mut Names) -> Got<bool> {
        let list = self.expr(&same.list, names, NOWHERE)?;
        let (mut has, mut should) = (self.items(&list)?.to_vec(), self.items(of)?.to_vec());
        for more in &same.more {
            let when = self.expr(&more.when, names, NOWHERE)?;
            match when.what {
                What::Bool(true) => {}
                What::Bool(false) => continue,
                _ => return Err(Stop::Unknown),
            }
            let item = self.expr(&more.item, names, NOWHERE)?;
            match more.less {
                true => has.push(item),
                false => should.push(item),
            }
        }
        if has.len() > should.len() || !same.some && has.len() != should.len() {
            return Ok(true);
        }
        for item in &has {
            let mut at = None;
            for (k, other) in should.iter().enumerate() {
                match self.equal(item, other)?.0 {
                    Some(true) => {
                        at = Some(k);
                        break;
                    }
                    Some(false) => {}
                    None => return Err(Stop::Unknown),
                }
            }
            match at {
                Some(k) => should.swap_remove(k),
                None => return Ok(true),
            };
        }
        Ok(false)
    }
}
