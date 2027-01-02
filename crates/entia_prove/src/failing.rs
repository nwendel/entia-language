//! What fails on every run that comes to it (SPEC.md §7.62): a number that
//! gets too large, and calls that nest too deep. What a store does is not
//! known here.
//!
//! A body is read once more for this, apart from what is proved of it, and
//! only as it runs. At each computation that may fail, that it ends well is a
//! doubt; what follows it is reached only where it did. A call, and a loop
//! whose rounds are known, ends well where everything in it does. A doubt that
//! is false of every run that comes to it is an error; every other one is left
//! to the run.

use super::*;
use entia_check::run::Written;

/// How deep calls nest at most, the function or command that is run being
/// the first (SPEC.md §12.8).
const DEEPEST: usize = 1000;

/// How many expressions one body is read through at most, those of the calls
/// and the rounds of the loops in it included. What comes after is read
/// without them.
const EXPRESSIONS: usize = 40_000;

/// How many computations of one call are kept to say which of them fails.
const LEAVES: usize = 4_000;

/// The resource limit of the search for one run that ends well.
const QUICK: u32 = BUDGET / 25;

/// How often it may use them up where rules for all positions are read: together half
/// of what one proof may take, however many branches a body has.
const STOPS: u32 = BUDGET / QUICK / 2;

/// A `Decimal` that is known, as a run counts it: `units` of its last digit
/// (SPEC.md §12.8). `3` has none after the point and is `(to_real 3)`, `3.0`
/// has one.
#[derive(Clone, Copy)]
struct Decimal {
    units: i128,
    scale: usize,
}

impl Decimal {
    /// The literal `term` of a script; none where it is none.
    fn read(term: &str) -> Option<Decimal> {
        if let Some(["-", of]) = parts(term).as_deref() {
            let Decimal { units, scale } = Self::read(of)?;
            return Some(Decimal {
                units: -units,
                scale,
            });
        }
        if let Some(["to_real", whole]) = parts(term).as_deref() {
            let units = whole.parse().ok()?;
            return Some(Decimal { units, scale: 0 });
        }
        let (whole, digits) = term.split_once('.')?;
        Some(Decimal {
            units: format!("{whole}{digits}").parse().ok()?,
            scale: digits.len(),
        })
    }

    fn term(self) -> String {
        let units = format!("{:0>1$}", self.units.unsigned_abs(), self.scale + 1);
        let (whole, digits) = units.split_at(units.len() - self.scale);
        let term = match self.scale {
            0 => format!("(to_real {whole})"),
            _ => format!("{whole}.{digits}"),
        };
        match self.units < 0 {
            true => format!("(- {term})"),
            false => term,
        }
    }

    /// `sides` as whole numbers of one digit, and how many digits after the
    /// point that is; none where that is far more than a run can count.
    fn brought(sides: &[Decimal]) -> Option<(Vec<i128>, usize)> {
        let scale = sides.iter().map(|s| s.scale).max().unwrap_or(0);
        let brought = |side: &Decimal| {
            if side.units == 0 {
                return Some(0);
            }
            let by = 10_i128.checked_pow(u32::try_from(scale - side.scale).ok()?)?;
            side.units.checked_mul(by)
        };
        Some((sides.iter().map(brought).collect::<Option<_>>()?, scale))
    }

    /// The units of what the operator `e` gives of `sides`, those of the
    /// sides as it counts them, and their scale.
    fn worked(e: &Expr, sides: &[Decimal]) -> Option<(Option<i128>, Vec<i128>, usize)> {
        if let Expr::Arith {
            op: ArithOp::Mul, ..
        } = e
        {
            let units: Vec<i128> = sides.iter().map(|s| s.units).collect();
            let scale = sides.iter().map(|s| s.scale).sum();
            return Some((Some(units[0].checked_mul(units[1])?), units, scale));
        }
        let (units, scale) = Self::brought(sides)?;
        let gives = match e {
            Expr::Arith {
                op: ArithOp::Add, ..
            } => Some(units[0].checked_add(units[1])?),
            Expr::Arith { .. } => Some(units[0].checked_sub(units[1])?),
            Expr::Neg { .. } => Some(-units[0]),
            _ => None,
        };
        Some((gives, units, scale))
    }

    /// Whether every number of digits in it is one a run can count (SPEC.md
    /// §12.8).
    fn fits(e: &Expr, sides: &[Decimal]) -> bool {
        Self::worked(e, sides).is_some_and(|(gives, units, _)| {
            (units.into_iter().chain(gives)).all(|units| i64::try_from(units).is_ok())
        })
    }

    /// The term of what the operator `e` gives of `sides`.
    fn computed(e: &Expr, sides: &[Decimal]) -> Option<String> {
        let (gives, units, scale) = Self::worked(e, sides)?;
        if let Expr::Order { op, .. } = e {
            let holds = match op {
                OrderOp::Lt => units[0] < units[1],
                OrderOp::Le => units[0] <= units[1],
                OrderOp::Gt => units[0] > units[1],
                OrderOp::Ge => units[0] >= units[1],
            };
            return Some(holds.to_string());
        }
        let units = gives?;
        Some(Decimal { units, scale }.term())
    }
}

/// The `Decimal` literal `term` as a run writes it (SPEC.md §7.30.3); none where
/// it is no literal.
pub(super) fn written(term: &str) -> Option<String> {
    let Decimal { units, scale } = Decimal::read(term)?;
    let sign = if units < 0 { "-" } else { "" };
    let units = format!("{:0>1$}", units.unsigned_abs(), scale + 1);
    let (whole, digits) = units.split_at(units.len() - scale);
    Some(match scale {
        0 => format!("{sign}{whole}"),
        _ => format!("{sign}{whole}.{digits}"),
    })
}

/// How many digits after the point the `Decimal` literal `term` has; none where
/// it is no literal.
pub(super) fn digits(term: &str) -> Option<usize> {
    Decimal::read(term).map(|d| d.scale)
}

/// How a run ends.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fault {
    /// `Overflow`, of a `Decimal` or an `Int`.
    Overflow {
        dec: bool,
    },
    TooDeep,
}

impl Fault {
    fn name(self) -> &'static str {
        match self {
            Fault::Overflow { .. } => "Overflow",
            Fault::TooDeep => "TooDeep",
        }
    }

    /// What is so where it happens.
    fn because(self) -> &'static str {
        match self {
            Fault::Overflow { dec: false } => "the result is too large or too small for an `Int`",
            Fault::Overflow { dec: true } => "the result has too many digits for a `Decimal`",
            Fault::TooDeep => "the calls nest more than 1000 deep",
        }
    }
}

/// One computation that may fail.
#[derive(Clone)]
struct Leaf {
    fault: Fault,
    at: Option<(String, Span)>,
    /// The call in the body itself that it is in, or its own place there.
    from: Option<(String, Span)>,
    /// Where it is reached, from where the doubt it is in is.
    guards: Vec<String>,
    /// That it ends well.
    ends: String,
}

/// What may fail as a whole.
#[derive(Clone)]
pub(super) enum What {
    /// One computation of the body itself.
    Computation,
    /// A call of this function.
    Function(String),
    /// A call of this action or command.
    Body(String),
    /// A loop whose rounds are known.
    Loop,
    /// The first round of a loop, where it has one.
    FirstRound,
}

/// That something ends well, where it is reached.
#[derive(Clone)]
pub(super) struct Doubt {
    at: Option<(String, Span)>,
    what: What,
    leaves: Vec<Leaf>,
    /// The places of the program that may fail in it, its own first.
    places: Vec<usize>,
}

/// A call or a loop being read.
#[derive(Clone)]
struct Inside {
    /// How many conditions there were where it is.
    guards: usize,
    ends: Vec<String>,
    leaves: Vec<Leaf>,
    places: BTreeSet<usize>,
}

/// How long a test of an `if` may be that is worked out before a proof reads it: those
/// that known values decide are short.
const SHORT_TEST: usize = 200;

impl Inside {
    /// Whether every run that comes here fails in what was read of it.
    fn is_over(&self) -> bool {
        self.ends.last().is_some_and(|ends| ends == "false")
    }
}

/// What the reading for this knows more than one for a proof.
#[derive(Clone)]
pub(super) struct Failing {
    pub(super) doubts: Vec<Doubt>,
    inside: Vec<Inside>,
    /// How many readings around are of something no run does here.
    quiet: usize,
    /// How many calls are going on, the body itself among them.
    depth: usize,
    /// The functions being read, with how many conditions there were.
    entered: Vec<(usize, usize)>,
    /// How many expressions were read, those a run does not do among them.
    expressions: usize,
    /// Whether the calls and the known rounds of loops are read.
    through: bool,
    /// What the calls remembered need to end well, by their place in
    /// `Unit::calls`.
    remembered: HashMap<usize, Inside>,
    /// The place in `Unit::calls` of the call of a function read last.
    call: Option<usize>,
    /// Whether what is read is a command called with `try`: where a failure
    /// in it is caught, the run goes on.
    tried: bool,
    /// Whether an operation in it may have failed before what is read now.
    caught: bool,
    /// How many digits after the point the `Decimal`s with a name have at
    /// least.
    scales: HashMap<String, usize>,
    /// Loops are read for a round of any number, though theirs are known.
    any_round: bool,
}

/// A failure found, with the places it may come from.
pub(super) struct Found {
    diagnostic: Diagnostic,
    /// The place in the program of what fails, and those in it.
    place: usize,
    inside: Vec<usize>,
}

/// What every body found, until all are read.
#[derive(Default)]
pub(super) struct AllFound(std::sync::Mutex<Vec<Found>>);

impl AllFound {
    /// The diagnostics: a call is not reported for what is reported in the
    /// body it calls.
    pub(super) fn diagnostics(self) -> Vec<Diagnostic> {
        let found = self.0.into_inner().expect("no reading panicked");
        let places: HashSet<usize> = found.iter().map(|f| f.place).collect();
        (found.into_iter())
            .filter(|f| !f.inside.iter().any(|p| places.contains(p)))
            .map(|f| f.diagnostic)
            .collect()
    }
}

/// Never a term alone: one that says that a call ended well may be left out
/// of the script (`ended_before`).
pub(super) fn all_of(terms: &[String]) -> String {
    match terms {
        [] => "true".to_string(),
        _ => format!("(and true {})", terms.join(" ")),
    }
}

fn where_reached(guards: &[String], term: &str) -> String {
    match guards {
        [] => term.to_string(),
        _ => format!("(=> {} {term})", all_of(guards)),
    }
}

/// That the `Int` term is a number an `Int` can be.
pub(super) fn in_range(term: &str) -> String {
    format!(
        "(and (<= (- {}) {term}) (<= {term} {}))",
        i64::MIN.unsigned_abs(),
        i64::MAX
    )
}

/// That a `Decimal` with at least `scale` digits after the point may be kept
/// as a whole number of its last digit (SPEC.md §12.8). It has more digits
/// than are known, so this can only be too kind.
fn has_room(term: &str, scale: usize) -> String {
    let units = match scale {
        0 => term.to_string(),
        _ => format!("(* {term} 1{}.0)", "0".repeat(scale)),
    };
    format!(
        "(and (<= (- {}.0) {units}) (<= {units} {}.0))",
        i64::MIN.unsigned_abs(),
        i64::MAX
    )
}

impl<'p> Unit<'p> {
    /// Whether what is read now with `env` is done by a run that comes here.
    fn follows_run(&self, env: &Env<'_>) -> bool {
        env.runs
            && self.bound == 0
            && self.position.is_empty()
            && self
                .failing
                .as_ref()
                .is_some_and(|f| f.quiet == 0 && !f.caught)
    }

    /// `read` of something that no run does here: a rule, a promise.
    pub(super) fn quietly<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        if let Some(failing) = &mut self.failing {
            failing.quiet += 1;
        }
        let out = read(self);
        if let Some(failing) = &mut self.failing {
            failing.quiet -= 1;
        }
        out
    }

    fn now_failing(&mut self) -> &mut Failing {
        self.failing.as_mut().expect("a reading of what fails")
    }

    fn place(&self, env: &Env<'_>, site: Option<usize>) -> Option<(String, Span)> {
        let site = site?;
        match env.function {
            Some(function) => Some((function.file(site).to_string(), function.sites[site])),
            None => self
                .rule_sites
                .map(|(path, sites)| (path.to_string(), sites[site])),
        }
    }

    /// What is done at `site` ends well where `ends` holds, and otherwise
    /// the run ends with `fault`.
    fn may_fail(
        &mut self,
        env: &Env<'_>,
        fault: Fault,
        site: Option<usize>,
        place: usize,
        ends: &str,
    ) {
        let ends = simplified(ends).term();
        if ends == "true" {
            return;
        }
        let at = self.place(env, site);
        let leaf = Leaf {
            fault,
            at: at.clone(),
            from: at.clone(),
            guards: Vec::new(),
            ends: ends.clone(),
        };
        self.doubt(at, What::Computation, vec![leaf], vec![place], ends);
    }

    fn doubt(
        &mut self,
        at: Option<(String, Span)>,
        what: What,
        leaves: Vec<Leaf>,
        places: Vec<usize>,
        ends: String,
    ) {
        // What is stated from here on may count on it.
        self.extra.push(Stated {
            said: where_reached(&self.guards, &ends),
            from: self.obligations.len() + 1,
            learned: true,
            settled: Vec::new(),
        });
        let guards = self.guards.clone();
        let failing = self.now_failing();
        if let Some(around) = failing.inside.last_mut() {
            // No run gets here.
            if around.is_over() {
                return;
            }
            let here = &guards[around.guards..];
            around.ends.push(where_reached(here, &ends));
            around.places.extend(places);
            let room = LEAVES.saturating_sub(around.leaves.len());
            around
                .leaves
                .extend(leaves.into_iter().take(room).map(|leaf| Leaf {
                    guards: here.iter().chain(&leaf.guards).cloned().collect(),
                    ..leaf
                }));
            return;
        }
        failing.doubts.push(Doubt {
            at,
            what,
            leaves,
            places,
        });
        let which = failing.doubts.len() - 1;
        self.obligations.push(Obligation {
            site: 0,
            goal: Goal::Ends(which),
            path: guards,
            term: ends,
            approximate: false,
            aside: false,
            called_with: None,
        });
    }

    /// `read` of a call or a loop at `site`: it ends well where everything
    /// in it does.
    pub(super) fn within<T>(
        &mut self,
        env: &Env<'_>,
        site: Option<usize>,
        place: usize,
        what: What,
        read: impl FnOnce(&mut Self) -> T,
    ) -> T {
        if self.failing.is_none() {
            return read(self);
        }
        if !self.follows_run(env) {
            return self.quietly(read);
        }
        let guards = self.guards.len();
        let failing = self.now_failing();
        failing.inside.push(Inside {
            guards,
            ends: Vec::new(),
            leaves: Vec::new(),
            places: BTreeSet::new(),
        });
        let out = read(self);
        let failing = self.now_failing();
        let mut inside = failing.inside.pop().expect("pushed above");
        // Where the same call was read before, what it needed is what this
        // one does.
        if let (What::Function(_), Some(call)) = (&what, failing.call.take()) {
            inside = (failing.remembered.entry(call)).or_insert(inside).clone();
        }
        if inside.ends.is_empty() {
            return out;
        }
        let ends = match inside.is_over() {
            true => "false".to_string(),
            false => {
                self.fresh += 1;
                let name = self.constant(&format!("ends well {}", self.fresh), "Bool", None);
                self.state(format!("(= {name} {})", all_of(&inside.ends)));
                name
            }
        };
        let at = self.place(env, site);
        let places = std::iter::once(place).chain(inside.places).collect();
        if !matches!(what, What::Loop | What::FirstRound) {
            for leaf in &mut inside.leaves {
                leaf.from = at.clone();
            }
        }
        self.doubt(at, what, inside.leaves, places, ends);
        out
    }

    /// The function called last is, or is from here on, the call numbered
    /// `call`.
    pub(super) fn is_call(&mut self, call: Option<usize>) {
        if let Some(failing) = &mut self.failing {
            failing.call = call;
        }
    }

    /// Whether what the call numbered `call` needs to end well is known,
    /// where it is asked.
    pub(super) fn is_remembered(&self, call: usize) -> bool {
        (self.failing.as_ref()).is_none_or(|f| f.quiet > 0 || f.remembered.contains_key(&call))
    }

    /// Whether the body of a command called here is read. A proof knows of a
    /// call only what the command promises.
    pub(super) fn reads_command(&self, env: &Env<'_>) -> bool {
        self.follows_run(env) && self.reads_through()
    }

    /// What `command` gives for `args`, its body read.
    pub(super) fn command(&mut self, command: &'p Function, args: Vec<Sym>) -> Sym {
        let trying = self.trying.take();
        let failing = self.now_failing();
        let (tried, caught) = (failing.tried, failing.caught);
        failing.tried |= trying.is_some();
        failing.depth += 1;
        let value = self.called(command, command.name.clone(), args, None);
        let failing = self.now_failing();
        failing.depth -= 1;
        failing.tried = tried;
        failing.caught = caught || tried && failing.caught;
        self.trying = trying;
        // One that promises something says with it whether it failed.
        match value {
            Some(Sym::Choice { mut cases, .. }) if Self::tells_failing(Some(command)) => {
                cases.remove(0)
            }
            Some(value) => value,
            // It gives nothing.
            None => {
                let ty = command.refined.result.as_ref().unwrap_or(&command.result);
                self.answer(ty)
            }
        }
    }

    /// The operation or command `call` ended, or the run is not here. Where
    /// a failure in it is caught, nothing after it is certain.
    pub(super) fn ended_well(&mut self, call: &FnStmt) {
        if let Some(failing) = &mut self.failing {
            failing.caught |= failing.tried && !matches!(call, FnStmt::Command { .. });
        }
    }

    /// `more` expressions are read now.
    pub(super) fn reading(&mut self, more: usize) {
        let Some(failing) = &mut self.failing else {
            return;
        };
        failing.expressions += more;
        if failing.through && failing.expressions > EXPRESSIONS {
            // What is known already stays; no more is looked for.
            failing.through = false;
            failing.quiet += 1;
        }
    }

    /// Whether calls and the known rounds of loops are read through here.
    pub(super) fn reads_through(&self) -> bool {
        self.failing.as_ref().is_none_or(|f| f.through)
    }

    /// Whether every run fails in the call or loop being read, before what is
    /// read next.
    pub(super) fn is_over(&self) -> bool {
        (self.failing.as_ref())
            .and_then(|f| f.inside.last())
            .is_some_and(Inside::is_over)
    }

    /// Whether the function `function`, which is being read, is read inside
    /// itself once more: where nothing left open whether it is called again
    /// (SPEC.md §7.62.3).
    pub(super) fn reads_in_itself(&self, function: usize) -> bool {
        let guards = self.guards.len();
        let open = self.bound > 0 || !self.position.is_empty();
        let Some(failing) = &self.failing else {
            return false;
        };
        let last = failing.entered.iter().rev().find(|(f, _)| *f == function);
        !open && failing.quiet == 0 && last.is_some_and(|(_, before)| *before == guards)
    }

    /// The function `function` is read now. `false` where the call is one too
    /// deep.
    pub(super) fn enters(&mut self, function: usize) -> bool {
        let guards = self.guards.len();
        let Some(failing) = &mut self.failing else {
            return true;
        };
        if failing.depth < DEEPEST {
            failing.depth += 1;
            failing.entered.push((function, guards));
            return true;
        }
        if failing.quiet == 0 {
            let env = Env {
                params: Vec::new(),
                lets: Vec::new(),
                function: None,
                runs: true,
            };
            self.may_fail(&env, Fault::TooDeep, None, 0, "false");
        }
        false
    }

    pub(super) fn is_done(&mut self) {
        if let Some(failing) = &mut self.failing {
            failing.depth -= 1;
            failing.entered.pop();
        }
    }

    /// `term`, what the operator `e` gives of `sides`: whether it can.
    pub(super) fn computed(
        &mut self,
        env: &Env<'_>,
        e: &Expr,
        sides: &[&Sym],
        term: String,
    ) -> String {
        let (Expr::Neg { dec, written, .. }
        | Expr::Arith { dec, written, .. }
        | Expr::Order { dec, written, .. }) = e
        else {
            unreachable!("an operator of numbers");
        };
        let dec = *dec;
        // Of known `Decimal`s the one it gives, with its digits (SPEC.md
        // §7.30.5).
        let term = match dec {
            true => {
                let sides: Option<Vec<Decimal>> = (sides.iter())
                    .map(|side| Decimal::read(self.decimal(side)))
                    .collect();
                (sides.and_then(|sides| Decimal::computed(e, &sides))).unwrap_or(term)
            }
            false => term,
        };
        if self.failing.is_none() {
            return term;
        }
        let term = match dec {
            true => term,
            false => simplified(&term).term(),
        };
        // What the compiler adds to a program has no place, and ends well.
        let Written(site @ Some(_)) = *written else {
            return term;
        };
        if !self.follows_run(env) {
            return term;
        }
        // What is read with it says it again: a long one has a name.
        let sym = match (e, dec) {
            (Expr::Order { .. }, _) => Sym::Bool(term),
            (_, true) => Sym::Dec(term),
            (_, false) => Sym::Int(term),
        };
        let (Sym::Bool(term) | Sym::Dec(term) | Sym::Int(term)) = self.joined(sym) else {
            unreachable!("a term stays one");
        };
        let ends = if dec {
            let sides: Vec<(&str, usize)> = (sides.iter())
                .map(|side| {
                    let side = self.decimal(side);
                    (side, self.scale(side))
                })
                .collect();
            let scale = sides.iter().map(|(_, s)| *s).max().unwrap_or(0);
            let brought = sides.iter().map(|(side, _)| has_room(side, scale));
            let ends = match e {
                Expr::Order { .. } => all_of(&brought.collect::<Vec<_>>()),
                Expr::Arith {
                    op: ArithOp::Mul, ..
                } => has_room(&term, sides.iter().map(|(_, s)| *s).sum()),
                _ => all_of(&brought.chain([has_room(&term, scale)]).collect::<Vec<_>>()),
            };
            let known = |(side, _): &(&str, usize)| Decimal::read(side);
            match sides.iter().map(known).collect::<Option<Vec<_>>>() {
                Some(sides) => Decimal::fits(e, &sides).to_string(),
                None => ends,
            }
        } else if let Expr::Order { .. } = e {
            return term;
        } else {
            in_range(&term)
        };
        self.may_fail(
            env,
            Fault::Overflow { dec },
            site,
            changes::site_of(e),
            &ends,
        );
        // No run goes on with it: the number is not worked on, or it could
        // grow without end.
        match (ends.as_str(), e) {
            ("false", Expr::Neg { .. } | Expr::Arith { .. }) => {
                self.fresh += 1;
                let sort = if dec { "Real" } else { "Int" };
                self.constant(&format!("no number {}", self.fresh), sort, None)
            }
            _ => term,
        }
    }

    fn decimal<'s>(&self, side: &'s Sym) -> &'s str {
        match side {
            Sym::Dec(term) => term,
            other => unreachable!("a `Decimal`, not {other:?}"),
        }
    }

    /// How many digits after the point the `Decimal` `term` has at least.
    fn scale(&self, term: &str) -> usize {
        let scales = &self
            .failing
            .as_ref()
            .expect("a reading of what fails")
            .scales;
        fn of(term: &str, scales: &HashMap<String, usize>, depth: usize) -> usize {
            if let Some(scale) = scales.get(term) {
                return *scale;
            }
            if depth > 100 {
                return 0;
            }
            let of = |term: &str| of(term, scales, depth + 1);
            match parts(term).as_deref() {
                Some(["-", a]) => of(a),
                Some(["+" | "-", a, b]) => of(a).max(of(b)),
                Some(["*", a, b]) => of(a) + of(b),
                Some(["ite", _, a, b]) => of(a).min(of(b)),
                _ => Decimal::read(term).map_or(0, |d| d.scale),
            }
        }
        of(term, scales, 0)
    }

    /// The `Decimal` `term` has the name `name` from here on.
    pub(super) fn named_decimal(&mut self, name: &str, term: &str) {
        if self.failing.is_some() {
            let scale = self.scale(term);
            self.now_failing().scales.insert(name.to_string(), scale);
        }
    }

    /// Every number a run has is one an `Int` or a `Decimal` can be.
    pub(super) fn number(&mut self, term: String, dec: bool) -> String {
        if self.failing.is_some() && self.bound == 0 && self.position.is_empty() {
            let range = match dec {
                true => has_room(&term, 0),
                false => in_range(&term),
            };
            self.learn(range);
        }
        term
    }

    /// The branch that a condition made of literals takes: no other is read.
    pub(super) fn decided(&self, cond: &str) -> Option<bool> {
        // What a proof reads for any values it asks; a long one is not decided.
        let known = self.unrolling > 0 && cond.len() <= SHORT_TEST;
        if self.failing.is_none() && !known {
            return None;
        }
        match simplified(cond) {
            Folded::Bool(holds) => Some(holds),
            _ => None,
        }
    }

    /// `read` where `cond` holds, of what a run does only there.
    pub(super) fn only_where<T>(&mut self, cond: String, read: impl FnOnce(&mut Self) -> T) -> T {
        if self.failing.is_none() {
            return read(self);
        }
        self.guards.push(cond);
        let out = read(self);
        self.guards.pop();
        out
    }

    /// Whether a loop is read here for a round of any number, whatever is
    /// known of its rounds, so that what always fails in it is found where
    /// it is.
    pub(super) fn reads_any_round(&self, env: &Env<'_>) -> bool {
        self.follows_run(env) && (self.failing.as_ref()).is_some_and(|f| f.inside.is_empty())
    }

    pub(super) fn is_any_round(&mut self) -> bool {
        (self.failing.as_mut()).is_some_and(|f| std::mem::take(&mut f.any_round))
    }

    /// Reads the loop `parts` for a round of any number, and leaves `env` as
    /// it is.
    pub(super) fn any_round(&mut self, env: &Env<'p>, parts: &Loop<'_>) {
        let mut scratch = env.copy();
        self.now_failing().any_round = true;
        let passed = self.passed.len();
        self.alone(|unit| unit.repeat(&mut scratch, parts, None));
        self.passed.truncate(passed);
    }

    /// Reads the first round of a loop whose rounds are not all known: what
    /// holds before the loop holds in it. `numbers`: the slot of its number
    /// and the first and the last one, where it has one. Leaves `env` as it
    /// is.
    pub(super) fn first_round(
        &mut self,
        env: &Env<'p>,
        numbers: Option<(usize, &str, &str)>,
        body: &[FnStmt],
    ) {
        if !self.follows_run(env) || !self.reads_through() {
            return;
        }
        let mut scratch = env.copy();
        let mut runs = Vec::new();
        if let Some((slot, from, to)) = numbers {
            scratch.lets[slot] = Some(Sym::Int(from.to_string()));
            let any = format!("(<= {from} {to})");
            match self.decided(&any) {
                Some(true) => {}
                Some(false) => return,
                None => runs.push(any),
            }
        }
        let guards = self.guards.len();
        self.guards.extend(runs);
        let place = changes::site_of(body);
        let passed = self.passed.len();
        self.within(env, None, place, What::FirstRound, |unit| {
            unit.alone(|unit| unit.block(&mut scratch, body, None))
        });
        self.passed.truncate(passed);
        self.guards.truncate(guards);
    }
}

/// Finds what always fails in the body of `subject`.
pub(super) fn find(program: &Proving<'_>, subject: &Subject<'_>, found: &AllFound) {
    // Where there is too much to read, the rest of the body is read alone.
    if !find_through(program, subject, found, true) {
        find_through(program, subject, found, false);
    }
}

/// [`find`], with the calls and the known rounds of loops read `through` or
/// not. `false` where there was too much to read.
fn find_through(
    program: &Proving<'_>,
    subject: &Subject<'_>,
    found: &AllFound,
    through: bool,
) -> bool {
    let mut unit = Unit::new(program, subject.refine_sites);
    unit.failing = Some(Box::new(Failing {
        doubts: Vec::new(),
        inside: Vec::new(),
        quiet: 1,
        depth: 0,
        entered: Vec::new(),
        expressions: 0,
        through,
        remembered: HashMap::new(),
        call: None,
        tried: false,
        caught: false,
        scales: HashMap::new(),
        any_round: false,
    }));
    let params: Vec<Sym> = (subject.params.iter())
        .map(|(name, ty)| unit.any(ty, name, false))
        .collect();
    let function = match subject.body {
        Body::Expr(_) | Body::Rule(_) => None,
        Body::Function(k) => Some(&program.functions[k]),
        Body::Command(k) => Some(&program.commands[k]),
        Body::Action(function) => Some(function),
        Body::Agrees { .. } => return true,
    };
    let mut assumed = Vec::new();
    for (k, (param, (_, ty))) in params.iter().zip(&subject.params).enumerate() {
        unit.when_valid(Vec::new(), |unit| match (&subject.body, function) {
            (Body::Rule(_), _) => unit.valid_parts(param, &mut assumed),
            (_, Some(function)) => unit.valid_param(function, k, param, &mut assumed),
            // A rule is read of values that may break it.
            _ if matches!(subject.body, Body::Expr(_)) => {}
            _ => unit.valid(ty, param, &mut assumed),
        });
    }
    let mut env = Env {
        params,
        lets: function.map_or(Vec::new(), |f| vec![None; f.let_types.len()]),
        function,
        runs: true,
    };
    for requires in subject.requires {
        let term = unit.boolean(&env, &requires.expr, None);
        assumed.push(term);
    }
    unit.rule_sites = Some((subject.path, subject.sites));
    unit.now_failing().quiet = 0;
    match subject.body {
        Body::Expr(body) | Body::Rule(body) => {
            unit.eval(&env, body, None);
        }
        Body::Function(k) => {
            unit.stack.push(super::Entered::whole(k));
            unit.enters(k);
            unit.block(&mut env, &program.functions[k].body, None);
        }
        Body::Command(_) | Body::Action(_) => {
            // A command is the first of the calls; an action is called.
            unit.now_failing().depth = 1;
            let body = &function.expect("a body").body;
            unit.block(&mut env, body, None);
        }
        Body::Agrees { .. } => {}
    }
    unit.judge(&assumed, found);
    unit.reads_through() == through
}

impl Unit<'_> {
    /// Which of the doubts are no failure of every run: with a run that comes
    /// there and that everything ends well for, nothing it meets always fails.
    /// One solver looks for such runs, and each run found settles all it
    /// comes to.
    fn settled(&self, assumed: &[String]) -> Vec<bool> {
        let count = self.obligations.len();
        // Behind one that no run gets past there is nothing.
        let end = (self.obligations.iter())
            .position(|o| o.path.is_empty() && o.term == "false")
            .map_or(count, |at| at + 1);
        let mut settled: Vec<bool> = (0..count).map(|index| index >= end).collect();
        let name = |index: usize| format!("comes to {index}");
        let mut declared = String::new();
        let mut path = Vec::new();
        for (index, obligation) in self.obligations[..end].iter().enumerate() {
            if obligation.term != "false" {
                let name = quoted(&name(index));
                let _ = writeln!(declared, "(declare-const {name} Bool)");
                path.push(format!("(= {name} {})", all_of(&obligation.path)));
            }
        }
        if path.is_empty() {
            return settled;
        }
        let every = Obligation {
            site: 0,
            goal: Goal::Ends(0),
            path,
            term: "false".to_string(),
            approximate: false,
            aside: false,
            called_with: None,
        };
        // What no run gets past is not among what is known here.
        let index = if end < count { end - 1 } else { count };
        let script = declared + &self.script(index, assumed, &every);
        let obligations = &self.obligations;
        // Those before this one are left when it has stopped too often.
        let left = z3::with_z3_config(&z3::Config::new(), || {
            // One of short lists is enough, and found far sooner. What needs longer ones is
            // asked again, for lists of any length, before anything is said of it.
            let script = short_lists(&script).unwrap_or(script);
            let script = grounded(&script).unwrap_or(script);
            // So few steps take a tenth of a second.
            let mut limits = looking(QUICK);
            limits.set_u32("timeout", TIMEOUT_MS / 20);
            let ready = || {
                let solver = z3::Solver::new();
                (solver.set_params(&limits).is_ok() && crate::load(&solver, script.clone()))
                    .then_some(solver)
            };
            let Some(mut solver) = ready() else {
                return 0;
            };
            let mut stops = 0;
            for index in (0..end).rev() {
                let obligation = &obligations[index];
                if settled[index] || obligation.term == "false" {
                    continue;
                }
                let comes = |index: usize| z3::ast::Bool::new_const(name(index));
                match solver.check_assumptions(&[comes(index)]) {
                    z3::SatResult::Unsat => continue,
                    z3::SatResult::Sat => {
                        let run = solver.get_model();
                        for (other, settled) in settled[..end].iter_mut().enumerate() {
                            *settled |= obligations[other].term != "false"
                                && (run.as_ref())
                                    .and_then(|run| run.eval(&comes(other), true))
                                    .is_some_and(|holds| holds.as_bool() == Some(true));
                        }
                    }
                    // Nothing says that no run comes here.
                    z3::SatResult::Unknown => {
                        for (other, settled) in obligations.iter().zip(&mut settled) {
                            *settled |= other.path.iter().all(|g| obligation.path.contains(g));
                        }
                        // One that was stopped while it looked at rules for all positions may
                        // crash when it is asked again (Z3 5.4.1): the next question gets a new
                        // one. Without such rules what it has learned is kept, which with many
                        // branches is worth a lot.
                        if script.contains("(forall ") {
                            stops += 1;
                            match ready() {
                                Some(new) if stops < STOPS => solver = new,
                                _ => {
                                    settled[index] = true;
                                    return index;
                                }
                            }
                        }
                    }
                }
                settled[index] = true;
            }
            0
        });
        // Of these only what fails by what is known where it stands is found, without a
        // look at how a run goes on.
        for (index, settled) in settled[..left].iter_mut().enumerate() {
            let obligation = &self.obligations[index];
            if *settled || obligation.term == "false" {
                continue;
            }
            let fails = format!("(not {})", obligation.term);
            let script = self.question(index, assumed, &[&obligation.path], &fails);
            let found = solved_directly(&script, QUICK / 10, Models::None);
            *settled = !matches!(found, Direct::Proved(_));
        }
        settled
    }

    /// The script that asks whether `term` holds of every run that comes to the doubt
    /// at `index` by `guards`.
    fn question(
        &self,
        index: usize,
        assumed: &[String],
        guards: &[&[String]],
        term: &str,
    ) -> String {
        let obligation = Obligation {
            site: 0,
            goal: Goal::Ends(0),
            path: vec![all_of(&guards.concat())],
            term: term.to_string(),
            approximate: false,
            aside: false,
            called_with: None,
        };
        self.script(index, assumed, &obligation)
    }

    /// Says which of the doubts are false of every run that comes to them.
    fn judge(&self, assumed: &[String], found: &AllFound) {
        let proves = |index: usize, guards: &[&[String]], term: &str| {
            follows(&self.question(index, assumed, guards, term))
        };
        // Said of nothing but what is about to be reported, so with all the
        // steps there are: a place no run comes to never fails.
        let no_run = |index: usize, guards: &[&[String]]| {
            let script = self.question(index, assumed, guards, "false");
            follows(&script)
                || matches!(
                    solved_directly(&script, BUDGET, Models::Any),
                    Direct::Proved(_)
                )
        };
        let not = |term: &str| format!("(not {term})");
        let settled = self.settled(assumed);
        for index in (0..self.obligations.len()).rev() {
            if settled[index] {
                continue;
            }
            let obligation = &self.obligations[index];
            let guards = &obligation.path;
            // It fails on all, and there may be one.
            if !(proves(index, &[guards], &not(&obligation.term)) && !no_run(index, &[guards])) {
                continue;
            }
            let Goal::Ends(which) = obligation.goal else {
                unreachable!("only doubts");
            };
            let failing = self.failing.as_ref().expect("a reading of what fails");
            let doubt = &failing.doubts[which];
            // The first with which no run is left is the one that fails.
            let until = |k: usize| {
                let ends: Vec<String> = (doubt.leaves[..=k].iter())
                    .map(|leaf| where_reached(&leaf.guards, &leaf.ends))
                    .collect();
                proves(index, &[guards], &not(&all_of(&ends)))
            };
            let (mut from, mut to) = (0, doubt.leaves.len());
            let sure = (doubt.leaves.iter()).position(|l| l.guards.is_empty() && l.ends == "false");
            if let Some(sure) = sure {
                to = sure + 1;
            } else if to > 1 && !until(to - 1) {
                from = to;
            }
            while from + 1 < to {
                let middle = (from + to) / 2;
                match until(middle - 1) {
                    true => to = middle,
                    false => from = middle,
                }
            }
            let leaf = doubt.leaves.get(from);
            if let Some(one) = doubt.found(leaf) {
                found.0.lock().expect("no reading panicked").push(one);
            }
        }
    }
}

/// The limits of one question with `budget` steps.
fn looking(budget: u32) -> z3::Params {
    let mut params = limits_of(budget);
    // Long products of numbers that are not known: these do not stop at the
    // budget.
    params.set_bool("arith.nl.grobner", false);
    params.set_bool("arith.nl.nra", false);
    params.set_bool("arith.nl.nra_check_assignment", false);
    params
}

/// Whether a proof of `script` is found.
fn follows(script: &str) -> bool {
    let proved = |script: String| {
        z3::with_z3_config(&z3::Config::new(), || {
            let solver = z3::Solver::new();
            solver.set_params(&looking(BUDGET / 10)).is_ok()
                && crate::load(&solver, script)
                && solver.check() == z3::SatResult::Unsat
        })
    };
    grounded(script).is_some_and(&proved) || proved(script.to_string())
}

impl Doubt {
    fn found(&self, leaf: Option<&Leaf>) -> Option<Found> {
        let fault = leaf.or(self.leaves.first())?.fault;
        let name = fault.name();
        let deeper = leaf.and_then(|l| l.at.clone());
        let because = fault.because();
        let ((file, span), message) = match &self.what {
            What::Function(called) | What::Body(called) => (
                self.at.clone()?,
                format!(
                    "{} always fails here with `{name}`: {because}",
                    function_text(called)
                ),
            ),
            What::Computation => (
                self.at.clone()?,
                format!("this always fails with `{name}`: {because}"),
            ),
            What::Loop => (
                leaf.and_then(|l| l.from.clone())?,
                format!(
                    "every run that comes to this loop fails here with `{name}`, in one of its \
                     rounds: {because}"
                ),
            ),
            What::FirstRound => (
                leaf.and_then(|l| l.from.clone())?,
                format!("the first round of this loop always fails here with `{name}`: {because}"),
            ),
        };
        let mut diagnostic =
            Diagnostic::new(Code::AlwaysFails, file.clone(), span, message).with_found(name);
        if let Some((path, at)) = deeper
            && (&path, at) != (&file, span)
        {
            diagnostic = diagnostic.with_related(path, at, "fails here");
        }
        let (place, inside) = self.places.split_first()?;
        Some(Found {
            diagnostic,
            place: *place,
            inside: inside.to_vec(),
        })
    }
}
