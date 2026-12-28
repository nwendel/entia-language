//! Which written parts of a value make a rule false (SPEC.md §10.4)? The
//! body in which the rule is checked is run on the values it is given, and
//! each value remembers what it was decided by: the places it was written at,
//! and what the tests that led to it read. The places of the false answer are
//! the ones an error points at.
//!
//! This decides only where an error points, never whether there is one: it is
//! asked after a rule was found false, and gives nothing when it does not find
//! the same (a computation it does not read, or one that takes too long).
//! So no function or type has a rule of its own here: what `all` or `countBy`
//! means for this is read from their bodies.

use crate::run::{ArithOp, Expr, FnStmt, Function, OrderOp, Places, Program, trim};
use entia_diagnostics::{Diagnostic, Rule, Span};
use std::rc::Rc;

/// How many expressions a run may work out, a few seconds and at most some
/// hundred megabytes. A run that needs more finds nothing.
const STEPS: usize = 50_000_000;
/// How deep expressions and calls may nest.
const DEPTH: usize = 10_000;
/// What a run may use of the stack; only what it needs is taken.
const STACK: usize = 512 << 20;

/// `diagnostic`, of `rule` that is false at the place `site` of `function`,
/// moved to the part of the value that makes it false, with the others in
/// `related`. As it was when they are not known.
pub fn pointed(
    program: &Program,
    function: &Function,
    site: usize,
    rule: &Rule,
    mut diagnostic: Diagnostic,
) -> Diagnostic {
    // A run nests as deep as the program's calls do.
    let found = std::thread::scope(|scope| {
        let run = || Run::new(program, site, rule).places(function);
        let thread = std::thread::Builder::new().stack_size(STACK);
        let run = thread.spawn_scoped(scope, run).ok()?;
        run.join().ok()
    });
    let mut places = found.unwrap_or_default().into_iter();
    if let Some(first) = places.next() {
        diagnostic.span = first;
        for other in places {
            diagnostic = diagnostic.with_related(&function.path, other, "together with this");
        }
    }
    diagnostic
}

/// What something was decided by: a place, two of these together, or
/// nothing (0). An index into [`Run::causes`].
type Cause = u32;
const NOTHING: Cause = 0;

enum Causes {
    Nothing,
    /// A part of what the body writes, an index into [`Run::parts`].
    Part(u32),
    Both(Cause, Cause),
}

/// Something written in the body: an expression, or a part of one.
struct Part {
    inside: Option<usize>,
    is: Is,
    span: Option<Span>,
}

/// What a part is of what it is in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    /// An item of a list of so many.
    Item(usize),
    /// A field of a value.
    Field,
    /// An argument, or something that is worked out for it.
    Used,
}

/// What something was decided by.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct By {
    /// What it was made from, and the tests that came out true on the way.
    sure: Cause,
    /// The tests that came out false: another answer would have led
    /// elsewhere.
    else_: Cause,
}

#[derive(Clone)]
struct Val {
    what: What,
    by: By,
    /// Of a list, an option and a choice: what decided how many items it
    /// has, or which case it is. Reading a part of it does not ask that.
    shape: Cause,
}

#[derive(Clone)]
enum What {
    Bool(bool),
    Int(i64),
    Text(Rc<str>),
    Dec(Dec),
    None,
    Some(Rc<Val>),
    List(Rc<Vec<Val>>),
    Record(Rc<Vec<Val>>),
    Case(usize, Rc<Val>),
}

/// A `Decimal`: `units` with `scale` digits after the point.
#[derive(Clone, Copy)]
struct Dec {
    units: i128,
    scale: u32,
}

impl Dec {
    fn read(text: &str) -> Option<Dec> {
        let scale = text.split_once('.').map_or(0, |(_, after)| after.len());
        let units = text.replace('.', "").parse().ok()?;
        Dec::within(units, u32::try_from(scale).ok()?)
    }

    /// Its units are an `Int`, as the run has them (SPEC.md §12.8).
    fn within(units: i128, scale: u32) -> Option<Dec> {
        i64::try_from(units).ok()?;
        Some(Dec { units, scale })
    }

    /// The units of both at the larger scale, and that scale.
    fn aligned(self, other: Dec) -> Option<(i128, i128, u32)> {
        let scale = self.scale.max(other.scale);
        let units = |d: Dec| {
            let units = (d.units).checked_mul(10i128.checked_pow(scale - d.scale)?)?;
            Dec::within(units, scale).map(|d| d.units)
        };
        Some((units(self)?, units(other)?, scale))
    }

    fn text(self) -> String {
        let scale = self.scale as usize;
        let digits = format!("{:0>1$}", self.units.unsigned_abs(), scale + 1);
        let (whole, after) = digits.split_at(digits.len() - scale);
        let sign = if self.units < 0 { "-" } else { "" };
        match scale {
            0 => format!("{sign}{whole}"),
            _ => format!("{sign}{whole}.{after}"),
        }
    }
}

/// Where the run is: what is written there counts as written at `part`.
#[derive(Clone, Copy)]
struct Here {
    /// `None` in the rule itself: what a rule says is not what breaks it.
    part: Option<usize>,
    /// In the body asked about, not in something it calls.
    own: bool,
}

/// The names a body reads.
struct Names {
    params: Vec<Val>,
    lets: Vec<Option<Val>>,
}

/// How a run ends before its end.
enum Stop {
    /// The rule was found false, decided by this.
    False(By),
    /// Nothing can be said.
    Unknown,
}

type Got<T> = Result<T, Stop>;

/// What decided that a block runs, and what is still to be asked at a
/// `return`: a test that came out false, with the one answer its other way
/// can only give.
#[derive(Clone, Default)]
struct Way<'p> {
    by: By,
    passed: Vec<(Option<&'p Expr>, Cause)>,
}

struct Run<'p> {
    program: &'p Program,
    /// The rule that is false, and where it is checked.
    site: usize,
    rule: &'p Rule,
    causes: Vec<Causes>,
    parts: Vec<Part>,
    /// The part whose rule it is.
    asked_of: Option<usize>,
    sites: &'p [Span],
    steps: usize,
    depth: usize,
}

impl<'p> Run<'p> {
    fn new(program: &'p Program, site: usize, rule: &'p Rule) -> Self {
        Run {
            program,
            site,
            rule,
            causes: vec![Causes::Nothing],
            parts: Vec::new(),
            asked_of: None,
            sites: &[],
            steps: 0,
            depth: 0,
        }
    }

    /// The places to show, the one to point at first; none when they are not
    /// known.
    fn places(mut self, function: &'p Function) -> Vec<Span> {
        self.sites = &function.sites;
        let whole = self.part(None, Is::Used, None);
        let mut names = Names {
            params: Vec::new(),
            lets: Vec::new(),
        };
        let here = Here {
            part: Some(whole),
            own: true,
        };
        let ended = self.block(&function.body, &mut names, here, &mut Way::default());
        let Err(Stop::False(by)) = ended else {
            return Vec::new();
        };
        let sure = self.all_parts(by.sure);
        let found = match sure.is_empty() {
            false => self.shown(&sure, true),
            true => self.shown(&self.all_parts(by.else_), false),
        };
        // The deepest in lists first; of two as deep the last written, as the
        // second of two doubles is the one too many.
        let mut found: Vec<(usize, Span)> = (found.into_iter())
            .filter_map(|part| Some((self.items_around(part), self.span(part)?)))
            .collect();
        found.sort_by_key(|(items, span)| std::cmp::Reverse((*items, *span)));
        let mut spans: Vec<Span> = found.into_iter().map(|(_, span)| span).collect();
        spans.dedup();
        spans
    }

    // What decided something.

    /// There are fewer than four for each step.
    fn cause(&mut self, cause: Causes) -> Cause {
        self.causes.push(cause);
        (self.causes.len() - 1) as Cause
    }

    fn both(&mut self, a: Cause, b: Cause) -> Cause {
        if a == NOTHING || a == b {
            return b;
        }
        if b == NOTHING {
            return a;
        }
        self.cause(Causes::Both(a, b))
    }

    fn by_both(&mut self, a: By, b: By) -> By {
        By {
            sure: self.both(a.sure, b.sure),
            else_: self.both(a.else_, b.else_),
        }
    }

    fn part(&mut self, inside: Option<usize>, is: Is, span: Option<Span>) -> usize {
        self.parts.push(Part { inside, is, span });
        self.parts.len() - 1
    }

    /// Being written here.
    fn written(&mut self, here: Here) -> Cause {
        let Some(part) = here.part else {
            return NOTHING;
        };
        self.cause(Causes::Part(part as u32))
    }

    /// Where the part `k` of what is written here is, at the place `places`
    /// has for it.
    fn inside(&mut self, here: Here, places: &Places, k: usize, is: Is) -> Here {
        if !here.own {
            return here;
        }
        let span = places.0.get(k).map(|site| self.sites[*site]);
        Here {
            part: Some(self.part(here.part, is, span)),
            own: true,
        }
    }

    fn all_parts(&self, cause: Cause) -> Vec<usize> {
        let mut seen = vec![false; self.causes.len()];
        let mut left = vec![cause];
        let mut out = Vec::new();
        while let Some(cause) = left.pop() {
            let cause = cause as usize;
            if std::mem::replace(&mut seen[cause], true) {
                continue;
            }
            match self.causes[cause] {
                Causes::Nothing => {}
                Causes::Part(part) => out.push(part as usize),
                Causes::Both(a, b) => left.extend([a, b]),
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// The parts from the whole body down to `part`.
    fn around(&self, part: usize) -> Vec<usize> {
        let mut path = vec![part];
        while let Some(outer) = self.parts[path[path.len() - 1]].inside {
            path.push(outer);
        }
        path.reverse();
        path
    }

    fn items_around(&self, part: usize) -> usize {
        let is_item = |part: &&usize| matches!(self.parts[**part].is, Is::Item(_));
        self.around(part).iter().filter(is_item).count()
    }

    /// Its place, or that of what it is in.
    fn span(&self, part: usize) -> Option<Span> {
        let mut around = self.around(part).into_iter().rev();
        around.find_map(|part| self.parts[part].span)
    }

    /// What to show of the parts that decided the answer: the way down from
    /// the whole as long as it is one, and then
    ///
    /// - several items of a list each, or the list where it is all of them
    ///   (but two that are `sure`, such as two doubles, each);
    /// - several fields of one value, as `from` and `to`: that value; but
    ///   each where they are further apart (one is in an item of a list, or a
    ///   field of a value in a field), or where it is the value whose rule it
    ///   is, as that is known.
    fn shown(&self, parts: &[usize], sure: bool) -> Vec<usize> {
        let mut tree = Tree::default();
        for part in parts {
            let mut at = &mut tree;
            for step in self.around(*part) {
                at = at.parts.entry(step).or_default();
            }
            at.itself = true;
        }
        let mut out = Vec::new();
        self.show(None, &tree, sure, false, &mut out);
        out
    }

    /// `apart`: these are the parts of one of several items.
    fn show(&self, at: Option<usize>, tree: &Tree, sure: bool, apart: bool, out: &mut Vec<usize>) {
        let (mut at, mut tree) = (at, tree);
        while tree.parts.len() == 1 {
            let (part, inner) = tree.parts.iter().next().expect("one");
            // It and what it was worked out from are more than one part.
            if tree.itself && self.parts[*part].is == Is::Used && !self.goes_on(inner) {
                break;
            }
            (at, tree) = (Some(*part), inner);
        }
        let mut each = |apart| {
            for (part, inner) in &tree.parts {
                self.show(Some(*part), inner, sure, apart, out);
            }
        };
        let first = tree.parts.keys().next().map(|part| self.parts[*part].is);
        let many = tree.parts.len();
        let shown_apart = match first {
            _ if apart => false,
            Some(Is::Item(all)) => many < all || (sure && many == 2),
            Some(_) => {
                let around_asked = (self.asked_of)
                    .is_some_and(|whole| at.is_none_or(|at| self.around(whole).contains(&at)));
                around_asked && !tree.itself || tree.parts.values().any(|inner| self.goes_on(inner))
            }
            None => false,
        };
        match shown_apart {
            true => each(matches!(first, Some(Is::Item(_)))),
            false => out.extend(at),
        }
    }

    /// Whether a value or a list in it has a part that decided.
    fn goes_on(&self, tree: &Tree) -> bool {
        (tree.parts.iter())
            .any(|(part, inner)| self.parts[*part].is != Is::Used || self.goes_on(inner))
    }

    // The run.

    fn block(
        &mut self,
        block: &'p [FnStmt],
        names: &mut Names,
        here: Here,
        way: &mut Way<'p>,
    ) -> Got<Option<Val>> {
        for statement in block {
            let given = match statement {
                FnStmt::Let { slot, value } if appends_to(value, *slot) => {
                    self.append(*slot, value, names, here, way.by)?;
                    None
                }
                FnStmt::Let { slot, value } => {
                    let value = self.operand(value, names, here)?;
                    self.set(names, *slot, value, way.by);
                    None
                }
                FnStmt::For {
                    slot,
                    from,
                    to,
                    body,
                    ..
                } => self.rounds((*slot, from, to, body), names, here, way)?,
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    let test = self.operand(cond, names, here)?;
                    let (taken, other) = match self.is_true(&test)? {
                        true => (then, otherwise),
                        false => (otherwise, then),
                    };
                    self.pass(&[other], test.by, names, way);
                    self.go(taken, test.by, names, here, way)?
                }
                FnStmt::Match { of, arms } => {
                    let of = self.operand(of, names, here)?;
                    let What::Case(case, _) = of.what else {
                        return Err(Stop::Unknown);
                    };
                    let by = self.shaped(&of);
                    let others: Vec<&'p Vec<FnStmt>> = (arms.iter().enumerate())
                        .filter(|(k, _)| *k != case)
                        .map(|(_, arm)| arm)
                        .collect();
                    self.pass(&others, by, names, way);
                    let taken = arms.get(case).ok_or(Stop::Unknown)?;
                    self.go(taken, by, names, here, way)?
                }
                FnStmt::Return(value) => {
                    let mut value = self.operand(value, names, here)?;
                    let mut by = way.by;
                    for (only, cause) in &way.passed {
                        if !only.is_some_and(|only| gives(only, &value.what)) {
                            by.else_ = self.both(by.else_, *cause);
                        }
                    }
                    value.by = self.by_both(value.by, by);
                    Some(value)
                }
                // Proved, and no run tests it.
                FnStmt::Check { .. } => None,
                _ => return Err(Stop::Unknown),
            };
            if given.is_some() {
                return Ok(given);
            }
        }
        Ok(None)
    }

    /// Runs the block that a test led to.
    fn go(
        &mut self,
        block: &'p [FnStmt],
        test: By,
        names: &mut Names,
        here: Here,
        way: &mut Way<'p>,
    ) -> Got<Option<Val>> {
        let before = way.by;
        way.by = self.by_both(way.by, test);
        let given = self.block(block, names, here, way)?;
        way.by = before;
        Ok(given)
    }

    /// The blocks that `test` did not lead to: what they would have set or
    /// given hangs on it.
    fn pass(&mut self, others: &[&'p Vec<FnStmt>], test: By, names: &mut Names, way: &mut Way<'p>) {
        let cause = self.both(test.sure, test.else_);
        for other in others {
            let (mut set, mut given) = (Vec::new(), Vec::new());
            leaves(other, &mut set, &mut given);
            for slot in set {
                self.perhaps(names, slot, cause);
            }
            if let Some((first, rest)) = given.split_first() {
                let only = rest.iter().all(|e| e == first).then_some(*first);
                way.passed.push((only, cause));
            }
        }
    }

    /// The name in `slot` could have been set to something else.
    fn perhaps(&mut self, names: &mut Names, slot: usize, cause: Cause) {
        if let Some(Some(value)) = names.lets.get_mut(slot) {
            value.by.else_ = self.both(value.by.else_, cause);
        }
    }

    fn rounds(
        &mut self,
        (slot, from, to, body): (usize, &'p Expr, &'p Expr, &'p [FnStmt]),
        names: &mut Names,
        here: Here,
        way: &mut Way<'p>,
    ) -> Got<Option<Val>> {
        let (from, to) = (
            self.operand(from, names, here)?,
            self.operand(to, names, here)?,
        );
        let (What::Int(first), What::Int(last)) = (&from.what, &to.what) else {
            return Err(Stop::Unknown);
        };
        for round in *first..=*last {
            self.step()?;
            let number = Val {
                what: What::Int(round),
                by: By::default(),
                shape: NOTHING,
            };
            self.put(names, slot, number);
            if let Some(given) = self.block(body, names, here, way)? {
                return Ok(Some(given));
            }
        }
        // With more rounds more would have been set or given.
        let ends = self.by_both(from.by, to.by);
        let cause = self.both(ends.sure, ends.else_);
        let (mut set, mut given) = (Vec::new(), Vec::new());
        leaves(body, &mut set, &mut given);
        for slot in set {
            self.perhaps(names, slot, cause);
        }
        if !given.is_empty() {
            way.passed.push((None, cause));
        }
        Ok(None)
    }

    fn put(&mut self, names: &mut Names, slot: usize, value: Val) {
        if names.lets.len() <= slot {
            names.lets.resize_with(slot + 1, || None);
        }
        names.lets[slot] = Some(value);
    }

    /// `items := items |> append(item)`: what [`Self::set`] makes of it, without a
    /// copy of the list, which nothing else may hold.
    fn append(
        &mut self,
        slot: usize,
        value: &'p Expr,
        names: &mut Names,
        here: Here,
        by: By,
    ) -> Got<()> {
        let Expr::ListAppend { item, written, .. } = value else {
            unreachable!("an `append`");
        };
        let here = self.inside(here, &Places::default(), 0, Is::Used);
        let here = self.inside(here, written, 0, Is::Used);
        let mut item = self.expr(item, names, here)?;
        item.by = self.by_both(item.by, by);
        let list = names.lets.get_mut(slot).and_then(Option::as_mut);
        let Some(Val {
            what: What::List(items),
            by: list_by,
            shape,
        }) = list
        else {
            return Err(Stop::Unknown);
        };
        if Rc::strong_count(items) > 1 {
            self.steps += items.len();
        }
        Rc::make_mut(items).push(item);
        *shape = self.both(*shape, by.sure);
        list_by.else_ = self.both(list_by.else_, by.else_);
        Ok(())
    }

    /// Sets a name where `by` decided that the run comes here. The items that
    /// a list had already are not decided by that.
    fn set(&mut self, names: &mut Names, slot: usize, mut value: Val, by: By) {
        if by != By::default() {
            let before = names.lets.get(slot).cloned().flatten();
            match (&mut value.what, before) {
                (
                    What::List(items),
                    Some(Val {
                        what: What::List(had),
                        ..
                    }),
                ) if had.len() <= items.len() && had.iter().zip(items.iter()).all(is_same) => {
                    for item in Rc::make_mut(items).iter_mut().skip(had.len()) {
                        item.by = self.by_both(item.by, by);
                    }
                    value.shape = self.both(value.shape, by.sure);
                    value.by.else_ = self.both(value.by.else_, by.else_);
                }
                _ => value.by = self.by_both(value.by, by),
            }
        }
        self.put(names, slot, value);
    }

    fn step(&mut self) -> Got<()> {
        self.steps += 1;
        match self.steps > STEPS {
            true => Err(Stop::Unknown),
            false => Ok(()),
        }
    }

    fn call(&mut self, function: usize, args: Vec<Val>, here: Here) -> Got<Val> {
        let program = self.program;
        let function = program.functions.get(function).ok_or(Stop::Unknown)?;
        let mut names = Names {
            params: args,
            lets: Vec::new(),
        };
        // What it makes is made by the call.
        let here = Here { own: false, ..here };
        let given = self.block(&function.body, &mut names, here, &mut Way::default())?;
        given.ok_or(Stop::Unknown)
    }

    fn is_true(&self, value: &Val) -> Got<bool> {
        match value.what {
            What::Bool(yes) => Ok(yes),
            _ => Err(Stop::Unknown),
        }
    }

    fn expr(&mut self, e: &'p Expr, names: &mut Names, here: Here) -> Got<Val> {
        self.step()?;
        self.depth += 1;
        if self.depth > DEPTH {
            return Err(Stop::Unknown);
        }
        let value = self.worked_out(e, names, here)?;
        self.depth -= 1;
        Ok(value)
    }

    /// Something that is worked out for what is written here: a part of it,
    /// with no place of its own but where it says one.
    fn operand(&mut self, e: &'p Expr, names: &mut Names, here: Here) -> Got<Val> {
        self.argument(e, (&Places::default(), 0), names, here)
    }

    /// The same, written at the place `k` of `written`.
    fn argument(
        &mut self,
        e: &'p Expr,
        (written, k): (&Places, usize),
        names: &mut Names,
        here: Here,
    ) -> Got<Val> {
        let here = self.inside(here, written, k, Is::Used);
        self.expr(e, names, here)
    }

    fn worked_out(&mut self, e: &'p Expr, names: &mut Names, here: Here) -> Got<Val> {
        let of = |what: What, by: By| Val {
            what,
            by,
            shape: NOTHING,
        };
        Ok(match e {
            Expr::Bool(_) | Expr::Int(_) | Expr::Text(_) | Expr::Dec(_) => {
                let what = match e {
                    Expr::Bool(yes) => What::Bool(*yes),
                    Expr::Int(number) => What::Int(*number),
                    Expr::Text(text) => What::Text(text.as_str().into()),
                    Expr::Dec(text) => What::Dec(Dec::read(text).ok_or(Stop::Unknown)?),
                    _ => unreachable!("a literal"),
                };
                let sure = self.written(here);
                of(
                    what,
                    By {
                        sure,
                        else_: NOTHING,
                    },
                )
            }
            Expr::None { .. } => self.shape(What::None, here),
            Expr::Some(inner) => {
                let inner = self.expr(inner, names, here)?;
                self.shape(What::Some(Rc::new(inner)), here)
            }
            Expr::Case { case, of, .. } => {
                let inner = self.expr(of, names, here)?;
                self.shape(What::Case(*case, Rc::new(inner)), here)
            }
            Expr::List { items, written, .. } => {
                let count = Is::Item(items.len());
                let items = (items.iter().enumerate())
                    .map(|(k, item)| {
                        let here = self.inside(here, written, k, count);
                        self.expr(item, names, here)
                    })
                    .collect::<Got<_>>()?;
                self.shape(What::List(Rc::new(items)), here)
            }
            Expr::Record {
                fields, written, ..
            } => {
                let fields = self.each(fields, written, Is::Field, names, here)?;
                of(What::Record(Rc::new(fields)), By::default())
            }
            Expr::With {
                base,
                fields,
                written,
                ..
            } => {
                let mut base = self.operand(base, names, here)?;
                let What::Record(has) = &mut base.what else {
                    return Err(Stop::Unknown);
                };
                for (k, (field, value)) in fields.iter().enumerate() {
                    let here = self.inside(here, written, k, Is::Field);
                    let value = self.expr(value, names, here)?;
                    *Rc::make_mut(has).get_mut(*field).ok_or(Stop::Unknown)? = value;
                }
                base
            }
            Expr::Shape {
                of: whole, fields, ..
            } => {
                let whole = self.operand(whole, names, here)?;
                let fields = (fields.iter())
                    .map(|field| self.field(&whole, *field))
                    .collect::<Got<_>>()?;
                of(What::Record(Rc::new(fields)), By::default())
            }
            Expr::At { site, of } => {
                if here.own && *site == self.site {
                    self.asked_of = here.part;
                    self.check(of, names, here)?;
                }
                if let Some(part) = here.part
                    && here.own
                    && self.parts[part].span.is_none()
                {
                    self.parts[part].span = Some(self.sites[*site]);
                }
                let value = self.expr(of, names, here)?;
                if here.own && *site == self.site {
                    self.made(&value)?;
                }
                value
            }
            Expr::Field { of, field, .. } => {
                let of = self.operand(of, names, here)?;
                self.field(&of, *field)?
            }
            Expr::Param(k) => names.params.get(*k).cloned().ok_or(Stop::Unknown)?,
            Expr::Let(k) => {
                let value = names.lets.get(*k).cloned().flatten();
                value.ok_or(Stop::Unknown)?
            }
            Expr::Call {
                function,
                args,
                written,
            } => {
                let args = self.each(args, written, Is::Used, names, here)?;
                self.call(*function, args, here)?
            }
            Expr::Neg { of: number, .. } => {
                let number = self.operand(number, names, here)?;
                let what = match number.what {
                    What::Int(n) => What::Int(n.checked_neg().ok_or(Stop::Unknown)?),
                    What::Dec(d) => What::Dec(Dec::within(-d.units, d.scale).ok_or(Stop::Unknown)?),
                    _ => return Err(Stop::Unknown),
                };
                of(what, number.by)
            }
            Expr::Arith {
                op, left, right, ..
            } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let what = arith(*op, &a.what, &b.what).ok_or(Stop::Unknown)?;
                of(what, self.by_both(a.by, b.by))
            }
            Expr::Order {
                op, left, right, ..
            } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let (x, y) = match (&a.what, &b.what) {
                    (What::Int(x), What::Int(y)) => (i128::from(*x), i128::from(*y)),
                    (What::Dec(x), What::Dec(y)) => {
                        let (x, y, _) = x.aligned(*y).ok_or(Stop::Unknown)?;
                        (x, y)
                    }
                    _ => return Err(Stop::Unknown),
                };
                let holds = match op {
                    OrderOp::Lt => x < y,
                    OrderOp::Le => x <= y,
                    OrderOp::Gt => x > y,
                    OrderOp::Ge => x >= y,
                };
                of(What::Bool(holds), self.by_both(a.by, b.by))
            }
            Expr::TextBefore {
                of: ty,
                left,
                right,
            } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let (What::Text(x), What::Text(y)) = (&a.what, &b.what) else {
                    return Err(Stop::Unknown);
                };
                // Instants are compared without the `Z` at their ends; UTF-8
                // keeps the order of the characters (SPEC.md §7.17.7).
                let end = match ty {
                    crate::core::Ty::Instant => "Z",
                    _ => "",
                };
                let read = |text: &Rc<str>| text.strip_suffix(end).unwrap_or(text).to_string();
                let holds = read(x) < read(y);
                of(What::Bool(holds), self.by_both(a.by, b.by))
            }
            Expr::Equal { left, right, .. } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let (equal, by) = self.equal(&a, &b)?;
                of(What::Bool(equal), by)
            }
            Expr::Not(inner) => {
                let inner = self.operand(inner, names, here)?;
                of(What::Bool(!self.is_true(&inner)?), inner.by)
            }
            // One side that settles it did so alone.
            Expr::And(left, right) => self.settled((left, right), (false, false), names, here)?,
            Expr::Or(left, right) => self.settled((left, right), (true, true), names, here)?,
            Expr::Implies(left, right) => {
                self.settled((left, right), (false, true), names, here)?
            }
            Expr::Length(text) | Expr::Trim(text) | Expr::IsInt(text) | Expr::ToInt(text, _) => {
                let nowhere = Places::default();
                let written = match e {
                    Expr::ToInt(_, written) => written,
                    _ => &nowhere,
                };
                let text = self.argument(text, (written, 0), names, here)?;
                let What::Text(said) = &text.what else {
                    return Err(Stop::Unknown);
                };
                let number = || crate::run::to_int(said);
                let what = match e {
                    Expr::Length(_) => {
                        What::Int(i64::try_from(said.chars().count()).map_err(|_| Stop::Unknown)?)
                    }
                    Expr::Trim(_) => What::Text(trim(said).into()),
                    Expr::IsInt(_) => What::Bool(number().is_some()),
                    _ => What::Int(number().ok_or(Stop::Unknown)?),
                };
                of(what, text.by)
            }
            Expr::ListCount(list) => {
                let list = self.operand(list, names, here)?;
                let count = self.items(&list)?.len();
                let by = self.shaped(&list);
                of(What::Int(count as i64), by)
            }
            Expr::ListAt {
                of: list,
                position,
                written,
                ..
            } => {
                let list = self.argument(list, (written, 0), names, here)?;
                let position = self.argument(position, (written, 1), names, here)?;
                let What::Int(at) = position.what else {
                    return Err(Stop::Unknown);
                };
                let at = usize::try_from(at).map_err(|_| Stop::Unknown)?;
                let mut item = self.items(&list)?.get(at).cloned().ok_or(Stop::Unknown)?;
                let by = self.by_both(list.by, position.by);
                item.by = self.by_both(item.by, by);
                item
            }
            Expr::ListAppend {
                of: list,
                item,
                written,
                ..
            } => {
                let mut list = self.operand(list, names, here)?;
                let here = self.inside(here, written, 0, Is::Used);
                let item = self.expr(item, names, here)?;
                let What::List(items) = &mut list.what else {
                    return Err(Stop::Unknown);
                };
                if Rc::strong_count(items) > 1 {
                    self.steps += items.len();
                }
                Rc::make_mut(items).push(item);
                list
            }
            Expr::Remainder(left, right, written) => {
                let (a, b) = (
                    self.argument(left, (written, 0), names, here)?,
                    self.argument(right, (written, 1), names, here)?,
                );
                let (What::Int(x), What::Int(y)) = (&a.what, &b.what) else {
                    return Err(Stop::Unknown);
                };
                let what = What::Int(x.checked_rem_euclid(*y).ok_or(Stop::Unknown)?);
                of(what, self.by_both(a.by, b.by))
            }
            Expr::Join(parts) => {
                let (mut text, mut by) = (String::new(), By::default());
                for part in parts {
                    let part = self.operand(part, names, here)?;
                    match &part.what {
                        What::Text(said) => text.push_str(said),
                        What::Int(number) => text.push_str(&number.to_string()),
                        What::Bool(yes) => text.push_str(&yes.to_string()),
                        What::Dec(number) => text.push_str(&number.text()),
                        _ => return Err(Stop::Unknown),
                    }
                    by = self.by_both(by, part.by);
                }
                of(What::Text(text.into()), by)
            }
            Expr::IsNone(option) => {
                let option = self.operand(option, names, here)?;
                let none = matches!(option.what, What::None);
                let by = self.shaped(&option);
                of(What::Bool(none), by)
            }
            Expr::IsCase {
                case, of: whole, ..
            } => {
                let whole = self.operand(whole, names, here)?;
                let What::Case(is, _) = whole.what else {
                    return Err(Stop::Unknown);
                };
                let by = self.shaped(&whole);
                of(What::Bool(is == *case), by)
            }
            Expr::Held(whole) | Expr::CaseOf { of: whole, .. } => {
                let whole = self.operand(whole, names, here)?;
                let (What::Some(inner) | What::Case(_, inner)) = &whole.what else {
                    return Err(Stop::Unknown);
                };
                let mut inner = (**inner).clone();
                inner.by = self.by_both(inner.by, whole.by);
                inner
            }
            Expr::Else {
                of: option,
                otherwise,
                keep,
            } => {
                let option = self.operand(option, names, here)?;
                match &option.what {
                    What::Some(_) if *keep => option,
                    What::Some(inner) => {
                        let mut inner = (**inner).clone();
                        inner.by = self.by_both(inner.by, option.by);
                        inner
                    }
                    _ => {
                        let by = self.shaped(&option);
                        let mut value = self.operand(otherwise, names, here)?;
                        value.by = self.by_both(value.by, by);
                        value
                    }
                }
            }
            Expr::Once { of, item, .. } => {
                let of = self.operand(of, names, here)?;
                names.params.insert(0, of);
                let value = self.operand(item, names, here)?;
                names.params.remove(0);
                value
            }
            Expr::ListMap { of: list, item, .. } => {
                let mut list = self.operand(list, names, here)?;
                let mut made = Vec::new();
                for part in self.items(&list)?.iter() {
                    names.params.insert(0, part.clone());
                    made.push(self.operand(item, names, here)?);
                    names.params.remove(0);
                }
                list.what = What::List(Rc::new(made));
                list
            }
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => {
                let test = self.operand(cond, names, here)?;
                let taken = match self.is_true(&test)? {
                    true => then,
                    false => otherwise,
                };
                let mut value = self.operand(taken, names, here)?;
                value.by = self.by_both(value.by, test.by);
                value
            }
            _ => return Err(Stop::Unknown),
        })
    }

    /// `left` and `right`, where `left` being `ends` gives `with` whatever
    /// `right` is.
    fn settled(
        &mut self,
        (left, right): (&'p Expr, &'p Expr),
        (ends, with): (bool, bool),
        names: &mut Names,
        here: Here,
    ) -> Got<Val> {
        let mut left = self.operand(left, names, here)?;
        if self.is_true(&left)? == ends {
            left.what = What::Bool(with);
            return Ok(left);
        }
        let mut right = self.operand(right, names, here)?;
        // What `right` alone settles as well is settled by it.
        if self.is_true(&right)? != with {
            right.by = self.by_both(left.by, right.by);
        }
        Ok(right)
    }

    /// The parts of a value, or the arguments of a call.
    fn each(
        &mut self,
        parts: &'p [Expr],
        written: &'p Places,
        is: Is,
        names: &mut Names,
        here: Here,
    ) -> Got<Vec<Val>> {
        (parts.iter().enumerate())
            .map(|(k, part)| {
                let here = self.inside(here, written, k, is);
                self.expr(part, names, here)
            })
            .collect()
    }

    /// A list, an option or a choice that is written here.
    fn shape(&mut self, what: What, here: Here) -> Val {
        Val {
            what,
            by: By::default(),
            shape: self.written(here),
        }
    }

    /// What decided how many items it has, or which case it is.
    fn shaped(&mut self, value: &Val) -> By {
        By {
            sure: self.both(value.by.sure, value.shape),
            else_: value.by.else_,
        }
    }

    fn field(&mut self, of: &Val, field: usize) -> Got<Val> {
        let What::Record(fields) = &of.what else {
            return Err(Stop::Unknown);
        };
        let mut value = fields.get(field).cloned().ok_or(Stop::Unknown)?;
        value.by = self.by_both(value.by, of.by);
        Ok(value)
    }

    fn items<'v>(&self, list: &'v Val) -> Got<&'v Rc<Vec<Val>>> {
        match &list.what {
            What::List(items) => Ok(items),
            _ => Err(Stop::Unknown),
        }
    }

    /// Whether two values are equal, and what decided it: two that differ do so
    /// by the first part that does.
    fn equal(&mut self, a: &Val, b: &Val) -> Got<(bool, By)> {
        self.step()?;
        let own = self.by_both(a.by, b.by);
        let (a_shaped, b_shaped) = (self.shaped(a), self.shaped(b));
        let shaped = self.by_both(a_shaped, b_shaped);
        let (pairs, whole) = match (&a.what, &b.what) {
            (What::Bool(x), What::Bool(y)) => return Ok((x == y, own)),
            (What::Int(x), What::Int(y)) => return Ok((x == y, own)),
            (What::Text(x), What::Text(y)) => return Ok((x == y, own)),
            (What::Dec(x), What::Dec(y)) => {
                let (x, y, _) = x.aligned(*y).ok_or(Stop::Unknown)?;
                return Ok((x == y, own));
            }
            (What::None, What::None) => return Ok((true, shaped)),
            (What::None, What::Some(_)) | (What::Some(_), What::None) => {
                return Ok((false, shaped));
            }
            (What::Case(x, _), What::Case(y, _)) if x != y => return Ok((false, shaped)),
            (What::List(x), What::List(y)) if x.len() != y.len() => return Ok((false, shaped)),
            (What::Some(x), What::Some(y)) | (What::Case(_, x), What::Case(_, y)) => {
                (vec![(&**x, &**y)], shaped)
            }
            (What::List(x), What::List(y)) => (x.iter().zip(y.iter()).collect(), shaped),
            (What::Record(x), What::Record(y)) => (x.iter().zip(y.iter()).collect(), own),
            _ => return Err(Stop::Unknown),
        };
        let mut all = whole;
        for (x, y) in pairs {
            let (equal, by) = self.equal(x, y)?;
            if !equal {
                return Ok((false, self.by_both(own, by)));
            }
            all = self.by_both(all, by);
        }
        Ok((true, all))
    }

    // The rule.

    /// The run ends where `holds`, of the rule asked about, is false.
    fn holds(&self, name: &str, holds: &Val) -> Got<()> {
        match name == self.rule.name && !self.is_true(holds)? {
            true => Err(Stop::False(holds.by)),
            false => Ok(()),
        }
    }

    /// `rule`, an expression of its own, on these values.
    fn asked(&mut self, name: &str, rule: &'p Expr, values: Vec<Val>) -> Got<()> {
        if name != self.rule.name {
            return Ok(());
        }
        let mut names = Names {
            params: values,
            lets: Vec::new(),
        };
        let here = Here {
            part: None,
            own: false,
        };
        let holds = self.expr(rule, &mut names, here)?;
        self.holds(name, &holds)
    }

    /// What is asked before `of` is worked out: what a call `requires`.
    fn check(&mut self, of: &'p Expr, names: &mut Names, here: Here) -> Got<()> {
        if self.rule.kind != "requires" {
            return self.required_rules(of, names, here);
        }
        match of {
            Expr::ToInt(text, written) => {
                let text = self.argument(text, (written, 0), names, here)?;
                let What::Text(said) = &text.what else {
                    return Err(Stop::Unknown);
                };
                let number = crate::run::to_int(said).is_some();
                self.holds(
                    crate::standard::IS_NUMBER,
                    &Val {
                        what: What::Bool(number),
                        ..text
                    },
                )
            }
            Expr::ListAt {
                of: list,
                position,
                written,
                ..
            } => {
                let list = self.argument(list, (written, 0), names, here)?;
                let position = self.argument(position, (written, 1), names, here)?;
                let What::Int(at) = position.what else {
                    return Err(Stop::Unknown);
                };
                let count = self.items(&list)?.len();
                let shaped = self.shaped(&list);
                // One below 0 is in no list.
                let by = match at < 0 {
                    true => position.by,
                    false => self.by_both(position.by, shaped),
                };
                let inside = usize::try_from(at).is_ok_and(|at| at < count);
                self.holds(
                    crate::standard::IN_RANGE,
                    &Val {
                        what: What::Bool(inside),
                        by,
                        shape: NOTHING,
                    },
                )
            }
            Expr::Remainder(_, divisor, written) => {
                let divisor = self.argument(divisor, (written, 1), names, here)?;
                let What::Int(number) = divisor.what else {
                    return Err(Stop::Unknown);
                };
                self.holds(
                    crate::standard::POSITIVE_DIVISOR,
                    &Val {
                        what: What::Bool(number > 0),
                        ..divisor
                    },
                )
            }
            _ => self.required_rules(of, names, here),
        }
    }

    /// The `requires` of the function that `of` calls, of its arguments: its
    /// own rules, and those of a refinement (SPEC.md §7.63.7).
    fn required_rules(&mut self, of: &'p Expr, names: &mut Names, here: Here) -> Got<()> {
        let program = self.program;
        let Expr::Call {
            function,
            args,
            written,
        } = of
        else {
            return Ok(());
        };
        let called = program.functions.get(*function).ok_or(Stop::Unknown)?;
        if called.requires.is_empty() {
            return Ok(());
        }
        let args = self.each(args, written, Is::Used, names, here)?;
        for rule in &called.requires {
            let kind = match rule.of {
                Some(_) => "invariant",
                None => "requires",
            };
            if kind == self.rule.kind {
                self.asked(&rule.name, &rule.expr, args.clone())?;
            }
        }
        Ok(())
    }

    /// What is asked of the value that the place gives: the
    /// invariants of its value or of the refinement it becomes there.
    fn made(&mut self, value: &Val) -> Got<()> {
        let program = self.program;
        if self.rule.kind != "invariant" {
            return Ok(());
        }
        let is =
            |name: &str| entia_diagnostics::unmarked(name) == self.rule.of || name == self.rule.of;
        for rule in &program.invariants {
            if rule.name != self.rule.name {
                continue;
            }
            let values = match (rule.refinement, &value.what) {
                (true, _) if is(&program.refinements[rule.value].name) => vec![value.clone()],
                (false, What::Record(fields)) if is(&program.values[rule.value].name) => {
                    fields.to_vec()
                }
                _ => continue,
            };
            self.asked(&rule.name, &rule.expr, values)?;
        }
        Ok(())
    }
}

/// The parts that decided, by the way to each from the whole.
#[derive(Default)]
struct Tree {
    /// It decided itself, and not only by what is in it.
    itself: bool,
    parts: std::collections::BTreeMap<usize, Tree>,
}

/// Whether it is the same value, not only an equal one.
fn is_same((a, b): (&Val, &Val)) -> bool {
    let what = match (&a.what, &b.what) {
        (What::Bool(x), What::Bool(y)) => x == y,
        (What::Int(x), What::Int(y)) => x == y,
        (What::Text(x), What::Text(y)) => Rc::ptr_eq(x, y),
        (What::Dec(x), What::Dec(y)) => x.units == y.units && x.scale == y.scale,
        (What::None, What::None) => true,
        (What::Some(x), What::Some(y)) => Rc::ptr_eq(x, y),
        (What::List(x), What::List(y)) | (What::Record(x), What::Record(y)) => Rc::ptr_eq(x, y),
        (What::Case(x, inner), What::Case(y, other)) => x == y && Rc::ptr_eq(inner, other),
        _ => false,
    };
    what && a.by == b.by && a.shape == b.shape
}

/// Whether `e` is the list in `slot` with one more item.
fn appends_to(e: &Expr, slot: usize) -> bool {
    matches!(e, Expr::ListAppend { of, .. } if **of == Expr::Let(slot))
}

/// The names a block may set, and what it may return.
fn leaves<'p>(block: &'p [FnStmt], set: &mut Vec<usize>, given: &mut Vec<&'p Expr>) {
    for statement in block {
        match statement {
            FnStmt::Let { slot, .. } => set.push(*slot),
            FnStmt::Return(value) => given.push(value),
            _ => {}
        }
        for inner in statement.blocks() {
            leaves(inner, set, given);
        }
    }
}

/// Whether the literal `e` gives just this value.
fn gives(e: &Expr, what: &What) -> bool {
    match (e, what) {
        (Expr::At { of, .. }, _) => gives(of, what),
        (Expr::Bool(x), What::Bool(y)) => x == y,
        (Expr::Int(x), What::Int(y)) => x == y,
        (Expr::Text(x), What::Text(y)) => **x == **y,
        (Expr::None { .. }, What::None) => true,
        _ => false,
    }
}

fn arith(op: ArithOp, a: &What, b: &What) -> Option<What> {
    match (a, b) {
        (What::Int(a), What::Int(b)) => Some(What::Int(match op {
            ArithOp::Add => a.checked_add(*b)?,
            ArithOp::Sub => a.checked_sub(*b)?,
            ArithOp::Mul => a.checked_mul(*b)?,
        })),
        (What::Dec(a), What::Dec(b)) => Some(What::Dec(match op {
            ArithOp::Mul => Dec::within(a.units * b.units, a.scale + b.scale)?,
            _ => {
                let (x, y, scale) = a.aligned(*b)?;
                let units = if op == ArithOp::Add { x + y } else { x - y };
                Dec::within(units, scale)?
            }
        })),
        _ => None,
    }
}
