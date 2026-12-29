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

use crate::core::Ty;
use crate::run::{
    ArithOp, Ensures, Expr, FnStmt, Function, OrderOp, Pasted, Places, Program, trim,
};
use entia_diagnostics::{Diagnostic, Rule, Span};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub mod tried;

/// What is said of a part that breaks a rule with the one the error is at.
pub const TOGETHER: &str = "together with this";
/// How many expressions the runs for the errors of one body may work out, a few
/// seconds and at most some hundred megabytes. A run that needs more finds
/// nothing.
pub const STEPS: usize = 50_000_000;
/// How many items the lists have together of which it is known whether all their
/// items decided. What is past that shows its items.
const LISTED: usize = 200_000;
/// How deep expressions and calls may nest.
const DEPTH: usize = 10_000;
/// What a run may use of the stack: about twice what one of that depth takes in a build that is not
/// optimized. Only what it needs is taken.
const STACK: usize = 1 << 30;

/// A body in which rules are checked.
#[derive(Clone, Copy)]
pub enum Body<'p> {
    Function(&'p Function),
    /// The expression of a rule, in the file `path`.
    Rule {
        expr: &'p Expr,
        path: &'p str,
        sites: &'p [Span],
    },
}

impl<'p> Body<'p> {
    fn sites(self) -> &'p [Span] {
        match self {
            Body::Function(function) => &function.sites,
            Body::Rule { sites, .. } => sites,
        }
    }

    /// The file and the place of `site`.
    fn place(self, site: usize) -> (String, Span) {
        let path = match self {
            Body::Function(function) => function.file(site),
            Body::Rule { path, .. } => path,
        };
        (path.to_string(), self.sites()[site])
    }
}

/// `diagnostic`, of `rule` that is false at the place `site` of `body`,
/// moved to the part of the value that makes it false, with the others in
/// `related`. As it was when they are not known. `steps` is what is left of
/// [`STEPS`] for this body.
pub fn pointed(
    program: &Program,
    body: Body<'_>,
    given: &[Given],
    asked: Asked<'_>,
    mut diagnostic: Diagnostic,
    steps: &mut usize,
) -> Diagnostic {
    // A run nests as deep as the program's calls do.
    let found = std::thread::scope(|scope| {
        let run = || {
            let mut run = Run::new(program, asked);
            run.steps = *steps;
            let found = run.places(body, given);
            *steps = run.steps;
            found
        };
        let thread = std::thread::Builder::new().stack_size(STACK);
        let run = thread.spawn_scoped(scope, run).ok()?;
        run.join().ok()
    });
    let Found { places, elsewhere } = found.unwrap_or_default();
    let mut places = places.into_iter().map(|site| body.place(site));
    if let Some((file, first)) = places.next() {
        let checked = std::mem::replace(&mut diagnostic.span, first);
        let checked_in = std::mem::replace(&mut diagnostic.file, file);
        for (file, other) in places {
            diagnostic = diagnostic.with_related(&file, other, TOGETHER);
        }
        let said = match asked.rule.kind {
            "ensures" => Some("promised here"),
            // The message says after what it is asked.
            _ if asked.kept.is_some() => None,
            _ => elsewhere.then_some("the rule is asked here"),
        };
        if let Some(said) = said {
            diagnostic = diagnostic.with_related(&checked_in, checked, said);
        }
        diagnostic.asked_at = Some((checked_in, checked));
    }
    diagnostic
}

/// What is asked: the rule that is false.
#[derive(Clone, Copy)]
pub struct Asked<'p> {
    /// Where it is checked.
    pub site: usize,
    /// What is asked there is needed where the action it is in is called: what the
    /// call is given is to be shown.
    pub of_call: bool,
    pub rule: &'p Rule,
    /// The same, where it is asked of what the whole body gives.
    pub kept: Option<Kept<'p>>,
}

/// The invariant that a step, a constructor or an action, breaks.
#[derive(Clone, Copy)]
pub struct Kept<'p> {
    pub holds: &'p Expr,
    /// The fields of the lists to the entities whose it is; none for what the
    /// step is of itself.
    pub path: &'p [usize],
}

/// What something was decided by: a place, two of these together, or
/// nothing (0). An index into [`Run::causes`].
type Cause = u32;
const NOTHING: Cause = 0;

enum Causes {
    Nothing,
    /// A part of what the body writes, an index into [`Run::parts`].
    Part(u32),
    /// The same of a call: what is called wrote it.
    Made(u32),
    Both(Cause, Cause),
    /// What a name holds, read at this part: the part, or what is written
    /// inside what the name was set to ([`Run::parts_of`]).
    Read(u32, Cause),
}

/// Something written in the body: an expression, or a part of one.
struct Part {
    inside: Option<usize>,
    is: Is,
    /// Its place, among the `sites` of the body.
    site: Option<usize>,
}

/// What a part is of what it is in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    /// An item of a list.
    Item,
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
    /// Of an answer: such tests of what it hangs on beside something that decided surely
    /// ([`Run::by_each`]). They count as much as that.
    beside: Cause,
    /// The same of the tests in the body that is asked about, which say what it does
    /// and not what the rule asks: shown only where nothing else is.
    led: Cause,
}

impl By {
    /// What decided it on its own: where nothing did surely, every test that came out
    /// false, as an answer that is given after the last round of a loop needs them all.
    fn alone(self) -> By {
        match self.sure {
            NOTHING => By {
                else_: NOTHING,
                beside: self.else_,
                ..self
            },
            _ => self,
        }
    }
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
    /// [`Given::Unwritten`].
    Unwritten(i64),
    Dec(Dec),
    None,
    Some(Rc<Val>),
    List(Rc<Vec<Val>>),
    Record(Rc<Vec<Val>>),
    Case(usize, Rc<Val>),
    /// Not known: what a store gives, or what this does not read.
    Unknown,
}

impl Val {
    fn of(what: What, by: By) -> Val {
        let shape = NOTHING;
        Val { what, by, shape }
    }
}

/// A value that a body is given: of an example, which may leave some of it open.
#[derive(Clone, Debug)]
pub enum Given {
    Unknown,
    Bool(bool),
    Int(i64),
    Text(String),
    /// A text that the program does not write, by a number: which it is
    /// is not said.
    Unwritten(i64),
    /// Its digits, as a program writes them.
    Dec(String),
    None,
    Some(Box<Given>),
    List(Vec<Given>),
    Record(Vec<Given>),
    Case(usize, Box<Given>),
}

impl Given {
    fn known(&self) -> Val {
        let all = |parts: &[Given]| Rc::new(parts.iter().map(Given::known).collect());
        let what = match self {
            Given::Unknown => What::Unknown,
            Given::Bool(yes) => What::Bool(*yes),
            Given::Int(number) => What::Int(*number),
            Given::Text(text) => What::Text(text.as_str().into()),
            Given::Unwritten(number) => What::Unwritten(*number),
            Given::Dec(text) => Dec::read(text).map_or(What::Unknown, What::Dec),
            Given::None => What::None,
            Given::Some(inner) => What::Some(Rc::new(inner.known())),
            Given::List(items) => What::List(all(items)),
            Given::Record(fields) => What::Record(all(fields)),
            Given::Case(case, inner) => What::Case(*case, Rc::new(inner.known())),
        };
        Val {
            what,
            by: By::default(),
            shape: NOTHING,
        }
    }
}

impl What {
    fn answer(yes: Option<bool>) -> What {
        yes.map_or(What::Unknown, What::Bool)
    }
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
    /// In an action or a deletion that it calls, which is pasted in it.
    pasted: bool,
}

/// The names a body reads.
struct Names {
    params: Vec<Val>,
    lets: Vec<Option<Val>>,
}

impl Names {
    /// The list that a name holds, where it is known: its items, and what
    /// decided the value and its shape.
    fn list(&mut self, slot: usize) -> Option<(&mut Rc<Vec<Val>>, &mut By, &mut Cause)> {
        match self.lets.get_mut(slot)?.as_mut()? {
            Val {
                what: What::List(items),
                by,
                shape,
            } => Some((items, by, shape)),
            _ => None,
        }
    }
}

/// How a run ends before its end.
enum Stop {
    /// The rule was found false, decided by this.
    False(By),
    /// The value that is worked out is not known.
    Unknown,
    /// The run takes too long.
    TooLong,
    /// Something is required that does not hold here, or the run ends: what comes after
    /// it is no run of the program.
    Over,
}

type Got<T> = Result<T, Stop>;

/// What decided that a block runs, and what is still to be asked at a
/// `return`: a test that came out false, with the one answer its other way
/// can only give.
#[derive(Clone, Default)]
struct Way<'p> {
    by: By,
    passed: Vec<(Option<&'p Expr>, By)>,
}

/// Where to point.
#[derive(Default)]
struct Found {
    /// The one to point at first; none when they are not known.
    places: Vec<usize>,
    /// None of them is in the value whose rule it is: they are in what names that
    /// it reads were set to.
    elsewhere: bool,
}

struct Run<'p> {
    program: &'p Program,
    /// The rule that is false, and where it is checked.
    site: usize,
    rule: &'p Rule,
    causes: Vec<Causes>,
    parts: Vec<Part>,
    /// The lists that the body makes or reads, each as it is there, and the part that
    /// does; and how many items they have together.
    lists: Vec<(usize, Rc<Vec<Val>>)>,
    listed: usize,
    /// What the body is given, and what it promises of what it gives.
    arguments: Vec<Val>,
    ensures: &'p [Ensures],
    /// The part whose rule it is.
    asked_of: Option<usize>,
    /// The first place where it is not known whether the rule holds: what it
    /// hangs on, and `asked_of` there.
    perhaps: Option<(By, Option<usize>)>,
    /// What the body of a constructor or an action that is called needs is asked.
    asks_needs: bool,
    /// What is to hold of what the body gives, where that is what is asked.
    kept: Option<Kept<'p>>,
    /// The function whose body it is, and the parts that are what it calls and
    /// that is pasted in it, by the place of the call.
    function: Option<&'p Function>,
    pasted: HashMap<usize, usize>,
    /// The outermost of those around a statement, which is looked for once.
    around: HashMap<*const FnStmt, Option<&'p Pasted>>,
    /// Which of those the let slot is an argument of, and the place of that.
    given: HashMap<usize, (&'p Pasted, usize)>,
    of_call: bool,
    sites: &'p [Span],
    /// How many more it may take.
    steps: usize,
    depth: usize,
    /// What is looked at in the loops of the body itself.
    watched: Option<tried::Watched<'p>>,
}

impl<'p> Run<'p> {
    fn new(program: &'p Program, asked: Asked<'p>) -> Self {
        let Asked {
            site,
            of_call,
            rule,
            kept,
        } = asked;
        Run {
            program,
            site,
            rule,
            causes: vec![Causes::Nothing],
            parts: Vec::new(),
            lists: Vec::new(),
            listed: 0,
            arguments: Vec::new(),
            ensures: &[],
            asked_of: None,
            perhaps: None,
            asks_needs: false,
            kept,
            function: None,
            pasted: HashMap::new(),
            around: HashMap::new(),
            given: HashMap::new(),
            of_call,
            sites: &[],
            steps: 0,
            depth: 0,
            watched: None,
        }
    }

    /// The places to show, the one to point at first; none when they are not
    /// known.
    fn places(&mut self, body: Body<'p>, given: &[Given]) -> Found {
        self.sites = body.sites();
        let whole = self.part(None, Is::Used, None);
        let mut names = Names {
            params: given.iter().map(Given::known).collect(),
            lets: Vec::new(),
        };
        self.arguments = names.params.clone();
        let here = Here {
            part: Some(whole),
            own: true,
            pasted: false,
        };
        let ended = match body {
            Body::Function(function) => {
                self.ensures = &function.refined.ensures;
                self.function = Some(function);
                self.given = (function.pasted.iter())
                    .flat_map(|p| p.arguments.iter().map(move |(slot, at)| (*slot, (p, *at))))
                    .collect();
                if self.kept.is_some() {
                    self.asked_of = Some(whole);
                }
                self.block(&function.body, &mut names, here, &mut Way::default())
            }
            Body::Rule { expr, .. } => self.operand(expr, &mut names, here).map(Some),
        };
        let by = match (ended, self.perhaps) {
            (Err(Stop::False(by)), _) => by,
            // The rule is false somewhere, so it is there.
            (Ok(_) | Err(Stop::Unknown), Some((by, asked_of))) => {
                self.asked_of = asked_of;
                by
            }
            _ => {
                return Found::default();
            }
        };
        let sure = self.both(by.sure, by.beside);
        let sure = self.all_parts(sure);
        let found = match sure.is_empty() {
            false => self.shown(sure, true),
            true => {
                let mut parts = self.all_parts(by.else_);
                if parts.is_empty() {
                    parts = self.all_parts(by.led);
                }
                self.shown(parts, false)
            }
        };
        // The deepest in lists first; of two as deep the one in the value that is
        // asked about, and then the last written, as the second of two doubles is
        // the one too many.
        let mut found: Vec<((usize, bool, Span), usize)> = (found.into_iter())
            .filter_map(|part| {
                let site = self.site_of(part)?;
                let order = (self.items_around(part), self.is_asked(part));
                Some(((order.0, order.1, self.sites[site]), site))
            })
            .collect();
        // One around another, set in a statement of its own, says no more than that.
        let file = |site: usize| self.function.map(|function| function.file(site));
        let places: Vec<(Span, usize)> = found.iter().map(|((.., at), k)| (*at, *k)).collect();
        found.retain(|((.., at), k)| {
            !places.iter().any(|(inner, other)| {
                let is_in = at.start <= inner.start && inner.end <= at.end;
                is_in && inner != at && file(*k) == file(*other)
            })
        });
        found.sort_by_key(|found| std::cmp::Reverse(*found));
        found.dedup_by_key(|((.., span), _)| *span);
        let elsewhere = !found.iter().any(|((_, asked, _), _)| *asked);
        let places = found.into_iter().map(|(_, site)| site).collect();
        Found { places, elsewhere }
    }

    /// Whether `part` is in the value whose rule it is, or that value.
    fn is_asked(&self, part: usize) -> bool {
        self.asked_of
            .is_some_and(|of| self.around(part).contains(&of))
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
            beside: self.both(a.beside, b.beside),
            led: self.both(a.led, b.led),
        }
    }

    /// The same of two that an answer hangs on: what decided the one alone did so no
    /// less because more is known of the other.
    fn by_each(&mut self, a: By, b: By) -> By {
        match (a.sure, b.sure) {
            (NOTHING, NOTHING) => self.by_both(a, b),
            _ => self.by_both(a.alone(), b.alone()),
        }
    }

    /// `by`, which led to `what`. Of an answer it is what that hangs on; of any other
    /// value only which one it is, as an item has its place in an ordered list because
    /// each before it is less.
    fn picked(&mut self, what: &What, by: By) -> By {
        match what {
            What::Bool(_) => by,
            _ => By {
                else_: self.both(by.else_, by.beside),
                beside: NOTHING,
                ..by
            },
        }
    }

    /// `by` decided an answer, and `test` that it is not another one. That something
    /// called wrote it out is no more of a cause than that.
    fn by_other(&mut self, by: By, test: By) -> By {
        match self.causes[by.sure as usize] {
            Causes::Made(_) => self.by_both(by, test),
            _ => self.by_each(by, test),
        }
    }

    fn part(&mut self, inside: Option<usize>, is: Is, site: Option<usize>) -> usize {
        self.parts.push(Part { inside, is, site });
        self.parts.len() - 1
    }

    /// Being written here.
    fn written(&mut self, here: Here) -> Cause {
        let Some(part) = here.part else {
            return NOTHING;
        };
        self.cause(match here.own {
            true => Causes::Part(part as u32),
            false => Causes::Made(part as u32),
        })
    }

    /// Where the part `k` of what is written here is, at the place `places`
    /// has for it.
    fn inside(&mut self, here: Here, places: &Places, k: usize, is: Is) -> Here {
        if !here.own {
            return here;
        }
        let site = places.0.get(k).copied();
        Here {
            part: Some(self.part(here.part, is, site)),
            ..here
        }
    }

    /// The parts that `cause` is of. What is read from a name counts as written
    /// where the name is read, but for an item or a field inside what is
    /// written for the name: that is a place of its own.
    fn all_parts(&self, cause: Cause) -> Vec<usize> {
        self.parts_of(cause, &mut HashMap::new()).to_vec()
    }

    fn parts_of(&self, cause: Cause, known: &mut HashMap<Cause, Rc<[usize]>>) -> Rc<[usize]> {
        if let Some(parts) = known.get(&cause) {
            return parts.clone();
        }
        let mut seen = HashSet::new();
        let mut left = vec![cause];
        let mut out = BTreeSet::new();
        while let Some(cause) = left.pop() {
            if !seen.insert(cause) {
                continue;
            }
            match self.causes[cause as usize] {
                Causes::Nothing => {}
                Causes::Part(part) | Causes::Made(part) => {
                    out.insert(part as usize);
                }
                Causes::Both(a, b) => left.extend([a, b]),
                Causes::Read(part, inner) => {
                    let inner = self.parts_of(inner, known);
                    let is_apart = |part: &usize| self.is_inside(*part);
                    let apart: Vec<usize> = inner.iter().copied().filter(is_apart).collect();
                    // What an item is in decided nothing beside the item.
                    let around: HashSet<usize> =
                        apart.iter().flat_map(|part| self.around(*part)).collect();
                    if apart.is_empty() || !inner.iter().all(|part| around.contains(part)) {
                        out.insert(part as usize);
                    }
                    out.extend(apart);
                }
            }
        }
        let parts: Rc<[usize]> = out.into_iter().collect();
        known.insert(cause, parts.clone());
        parts
    }

    /// Whether `part` is an item or a field, or in one, of what a statement works
    /// out: the whole body and what it works out are the first two around it.
    fn is_inside(&self, part: usize) -> bool {
        let around = self.around(part);
        (around.iter().skip(2)).any(|part| self.parts[*part].is != Is::Used)
    }

    /// `value`, held by a name that is read here.
    fn read(&mut self, value: Val, here: Here) -> Got<Val> {
        let (Some(part), true) = (here.part, here.own) else {
            return Ok(value);
        };
        self.placed(&value, part as u32)
    }

    fn placed(&mut self, value: &Val, part: u32) -> Got<Val> {
        self.step()?;
        let mut all = |parts: &[Val]| -> Got<Rc<Vec<Val>>> {
            let parts = parts.iter().map(|value| self.placed(value, part));
            Ok(Rc::new(parts.collect::<Got<_>>()?))
        };
        let what = match &value.what {
            What::List(items) => What::List(all(items)?),
            What::Record(fields) => What::Record(all(fields)?),
            What::Some(inner) => What::Some(Rc::new(self.placed(inner, part)?)),
            What::Case(case, inner) => What::Case(*case, Rc::new(self.placed(inner, part)?)),
            what => what.clone(),
        };
        let mut read = |cause: Cause, of_nothing: bool| match cause {
            NOTHING if !of_nothing => NOTHING,
            cause => self.cause(Causes::Read(part, cause)),
        };
        // What has parts is made from those.
        let has_shape = matches!(
            what,
            What::List(_) | What::None | What::Some(_) | What::Case(..)
        );
        let has_parts = has_shape || matches!(what, What::Record(_));
        Ok(Val {
            what,
            by: By {
                sure: read(value.by.sure, !has_parts),
                else_: read(value.by.else_, false),
                beside: read(value.by.beside, false),
                led: read(value.by.led, false),
            },
            shape: read(value.shape, has_shape),
        })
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
        let is_item = |part: &&usize| self.parts[**part].is == Is::Item;
        self.around(part).iter().filter(is_item).count()
    }

    /// Its place, or that of what it is in.
    fn site_of(&self, part: usize) -> Option<usize> {
        let mut around = self.around(part).into_iter().rev();
        around.find_map(|part| self.parts[part].site)
    }

    /// What to show of the parts that decided the answer: the way down from
    /// the whole as long as it is one, and then
    ///
    /// - several items of a list each, or the list where it is all of them
    ///   ([`Self::whole_lists`]);
    /// - several fields of one value, as `from` and `to`: that value; but
    ///   each where they are further apart (one is in an item of a list, or a
    ///   field of a value in a field), or where it is the value whose rule it
    ///   is, as that is known.
    fn shown(&mut self, parts: Vec<usize>, sure: bool) -> Vec<usize> {
        let mut tree = Tree::default();
        for part in self.whole_lists(parts, sure) {
            let mut at = &mut tree;
            for step in self.around(part) {
                at = at.parts.entry(step).or_default();
            }
            at.itself = true;
        }
        let mut out = Vec::new();
        self.show(None, &tree, false, &mut out);
        out
    }

    /// `parts`, with the list for its items where all that it has in the run are among
    /// them, however it was made: no item is then more at fault than the others. But two
    /// that are `sure`, such as two doubles, are each, where each is written.
    fn whole_lists(&mut self, parts: Vec<usize>, sure: bool) -> Vec<usize> {
        let mut parts: BTreeSet<usize> = parts.into_iter().collect();
        // What one of them is in says nothing of the others there.
        let around: HashSet<usize> = (parts.iter())
            .flat_map(|part| self.around(*part).into_iter().filter(move |a| a != part))
            .collect();
        let mut known = HashMap::new();
        // What the items of each such list are, as far as that is among `parts`.
        let mut whole = Vec::new();
        for (list, items) in std::mem::take(&mut self.lists) {
            if items.len() < 2 || self.site_of(list).is_none() {
                continue;
            }
            let mut of_items = BTreeSet::new();
            let all = items.iter().all(|item| {
                let mut by = By::default();
                self.whole(item, &mut by);
                let cause = match sure {
                    true => by.sure,
                    false => self.both(by.sure, by.else_),
                };
                let cause = self.both(cause, by.beside);
                let item = self.parts_of(cause, &mut known);
                let mut found = item
                    .iter()
                    .filter(|part| parts.contains(part) && !around.contains(part))
                    .peekable();
                let is_one = found.peek().is_some();
                of_items.extend(found.copied());
                is_one
            });
            let inside = self.items_around(list);
            let is_own = |part: &usize| self.items_around(*part) > inside;
            let places: HashSet<Option<usize>> =
                of_items.iter().map(|part| self.site_of(*part)).collect();
            let written_each = places.len() > 1 && of_items.iter().all(is_own);
            let each = sure && items.len() == 2 && written_each;
            if all && !each {
                whole.push((list, of_items));
            }
        }
        // The one that has the most first; of those one in the value that is asked about,
        // and then the one that was made first.
        whole.sort_by_key(|(list, items)| (std::cmp::Reverse(items.len()), !self.is_asked(*list)));
        let mut lists = BTreeSet::new();
        for (list, items) in whole {
            if items.is_subset(&parts) {
                parts.retain(|part| !items.contains(part));
                lists.insert(list);
            }
        }
        // What names were set to counts where they are read.
        let read = |list: &usize| !self.is_asked(*list) && !self.is_inside(*list);
        if lists.iter().any(read) && (parts.iter().chain(&lists)).any(|part| self.is_asked(*part)) {
            lists.retain(|list| !read(list));
        }
        parts.union(&lists).copied().collect()
    }

    /// `apart`: these are the parts of one of several items.
    fn show(&self, at: Option<usize>, tree: &Tree, apart: bool, out: &mut Vec<usize>) {
        let (mut at, mut tree) = (at, tree);
        while tree.parts.len() == 1 {
            let (part, inner) = tree.parts.iter().next().expect("one");
            // It and what it was worked out from are more than one part.
            if self.did_itself(at, tree) && self.parts[*part].is == Is::Used && !self.goes_on(inner)
            {
                break;
            }
            (at, tree) = (Some(*part), inner);
        }
        let mut each = |apart| {
            for (part, inner) in &tree.parts {
                self.show(Some(*part), inner, apart, out);
            }
        };
        // An appended item stands beside the list it is appended to.
        let mut kinds = tree.parts.keys().map(|part| self.parts[*part].is);
        let first = (kinds.clone().find(|is| *is == Is::Item)).or_else(|| kinds.next());
        let shown_apart = match first {
            _ if apart => false,
            Some(Is::Item) => true,
            Some(_) => {
                // One without a place is what a statement works out.
                let nowhere = at.is_none_or(|at| self.site_of(at).is_none());
                let around_asked = (self.asked_of)
                    .is_some_and(|whole| at.is_none_or(|at| self.around(whole).contains(&at)));
                nowhere
                    || around_asked && !self.did_itself(at, tree)
                    || tree.parts.values().any(|inner| self.goes_on(inner))
            }
            None => false,
        };
        match shown_apart {
            true => each(first == Some(Is::Item)),
            false => out.extend(at),
        }
    }

    /// Whether the part `at` decided itself, and not only by what is in it. What a
    /// call needs is asked of its arguments, so it is never the call itself.
    fn did_itself(&self, at: Option<usize>, tree: &Tree) -> bool {
        let of_a_value = matches!(self.rule.kind, "invariant" | "ensures");
        tree.itself && (of_a_value || at != self.asked_of)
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
            let here = self.called_there(statement, here);
            let given = match statement {
                FnStmt::Let { slot, value }
                    if appends_to(value, *slot) && names.list(*slot).is_some() =>
                {
                    self.append(*slot, value, names, here, way.by)?;
                    None
                }
                FnStmt::Let { slot, value } => {
                    let value = match self.given.get(slot).filter(|_| here.own) {
                        // What an action that is called is given is a part of the call.
                        Some(&(pasted, at)) => {
                            let call = Here {
                                part: Some(self.call_of(pasted)),
                                ..here
                            };
                            self.argument(value, (&Places(vec![at]), 0), names, call)?
                        }
                        // A name for something is no part that is written.
                        None => self.as_it_is(value, names, here)?,
                    };
                    self.set(names, *slot, value, way.by, here);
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
                    match self.is_true(&test) {
                        Ok(yes) => {
                            let (taken, other) = match yes {
                                true => (then, otherwise),
                                false => (otherwise, then),
                            };
                            self.pass(&[other], test.by, names, here, way);
                            self.go(taken, test.by, names, here, way)?
                        }
                        Err(_) => self.one_of(&[then, otherwise], names, here, way)?,
                    }
                }
                FnStmt::Match { of, arms } => {
                    let of = self.operand(of, names, here)?;
                    match of.what {
                        What::Case(case, _) => {
                            let by = self.shaped(&of);
                            let others: Vec<&'p [FnStmt]> = (arms.iter().enumerate())
                                .filter(|(k, _)| *k != case)
                                .map(|(_, arm)| arm.as_slice())
                                .collect();
                            self.pass(&others, by, names, here, way);
                            let taken = arms.get(case).ok_or(Stop::Unknown)?;
                            self.go(taken, by, names, here, way)?
                        }
                        _ => {
                            let arms: Vec<&'p [FnStmt]> = arms.iter().map(Vec::as_slice).collect();
                            self.one_of(&arms, names, here, way)?
                        }
                    }
                }
                FnStmt::Return(value) => {
                    let part = self.parts.len();
                    let mut value = match self.kept.filter(|_| here.own) {
                        // What it changed is the aggregate itself.
                        Some(_) => self.as_it_is(value, names, here)?,
                        None => self.operand(value, names, here)?,
                    };
                    let hangs = value.by == By::default() || matches!(value.what, What::Bool(_));
                    if let Some(kept) = self.kept.filter(|_| here.own) {
                        self.keeps(kept.path, kept.holds, &value)?;
                    }
                    let led = self.picked(&value.what, way.by);
                    value.by = self.by_each(value.by, led);
                    let (mut settled, mut by) = (By::default(), By::default());
                    for (only, passed) in &way.passed {
                        match only.and_then(|only| gives(only, &value.what)) {
                            Some(true) => {}
                            // An answer hangs on what would have given another one, as
                            // `if a { return true }` before `return b` is `a or b`.
                            Some(false) if hangs => {
                                settled = self.by_both(settled, *passed);
                            }
                            _ => by = self.by_both(by, *passed),
                        }
                    }
                    value.by = self.by_other(value.by, settled);
                    value.by = self.by_both(value.by, by);
                    if here.own {
                        self.promised(part, &value)?;
                    }
                    Some(value)
                }
                // Proved, and no run tests it.
                FnStmt::Check { cond, need } => {
                    let rule = (self.rule.kind, self.rule.name.as_str());
                    let of_call = self.of_call && here.pasted && need.site == self.site;
                    if of_call {
                        self.asked_of = here.part;
                    }
                    if of_call || self.asks_needs && need.what.rule() == Some(rule) {
                        // What the rule itself writes is no part of the call.
                        let of_rule = Here {
                            part: None,
                            own: false,
                            pasted: false,
                        };
                        let holds = self.operand(cond, names, of_rule)?;
                        self.holds(&self.rule.name, &holds)?;
                    } else if here.own && need.site == self.site {
                        self.asked_of = here.part;
                        self.kept_after(cond, names, here)?;
                    }
                    if self.watched.is_some() {
                        let holds = self.operand(cond, names, tried::NOWHERE)?;
                        if !matches!(holds.what, What::Bool(true)) {
                            return Err(Stop::Over);
                        }
                    }
                    None
                }
                FnStmt::Stop | FnStmt::Fail { .. } if self.watched.is_some() => {
                    return Err(Stop::Over);
                }
                FnStmt::Act {
                    slot,
                    aggregate,
                    action,
                    args,
                    site,
                    written,
                    ..
                } => {
                    let call = self.inside(here, &Places(vec![*site]), 0, Is::Used);
                    let mut values = vec![names.lets.get(*slot).cloned().flatten()];
                    let args = self.each(args, written, Is::Used, names, call)?;
                    values.extend(args.into_iter().map(Some));
                    if here.own && *site == self.site {
                        self.asked_of = call.part;
                        let program = self.program;
                        let bodies = program.bodies.iter().find(|b| b.owner == *aggregate);
                        let called = (bodies.into_iter())
                            .flat_map(|b| b.actions.iter().chain(&b.deletions))
                            .find(|f| f.name == *action);
                        let params = values.into_iter().map(|value| {
                            value.unwrap_or_else(|| Val::of(What::Unknown, By::default()))
                        });
                        if let Some(called) = called {
                            self.needs(called, params.collect(), call)?;
                        }
                    }
                    self.put(names, *slot, Val::of(What::Unknown, By::default()));
                    None
                }
                _ => {
                    let mut given = None;
                    for value in statement.exprs() {
                        self.operand(value, names, here)?;
                    }
                    for inner in statement.blocks() {
                        given = given.or(self.one_of(&[inner], names, here, way)?);
                    }
                    self.forget(std::slice::from_ref(statement), names);
                    given
                }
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
        let test = self.of_step(test, here);
        way.by = self.by_each(way.by, test);
        let given = self.block(block, names, here, way)?;
        way.by = before;
        Ok(given)
    }

    /// One of these blocks runs, or none, and it is not known which. The rule is
    /// false in a run that comes to the place that is asked about, so that is the
    /// way it went.
    fn one_of(
        &mut self,
        blocks: &[&'p [FnStmt]],
        names: &mut Names,
        here: Here,
        way: &mut Way<'p>,
    ) -> Got<Option<Val>> {
        if !here.own {
            return Err(Stop::Unknown);
        }
        let there = blocks.iter().find(|block| has_site(block, self.site));
        let given = match there {
            Some(block) => self.block(block, names, here, way)?,
            None => None,
        };
        for block in blocks {
            self.forget(block, names);
        }
        Ok(given)
    }

    /// What `block` may have set is not known.
    fn forget(&mut self, block: &'p [FnStmt], names: &mut Names) {
        let (mut set, mut given) = (Vec::new(), Vec::new());
        leaves(block, &mut set, &mut given);
        for (slot, _) in set {
            self.put(names, slot, Given::Unknown.known());
        }
    }

    /// The blocks that `test` did not lead to: what they would have set or
    /// given hangs on it.
    fn pass(
        &mut self,
        others: &[&'p [FnStmt]],
        test: By,
        names: &mut Names,
        here: Here,
        way: &mut Way<'p>,
    ) {
        let by = self.otherwise(test, here);
        for other in others {
            let (mut set, mut given) = (Vec::new(), Vec::new());
            leaves(other, &mut set, &mut given);
            for (slot, value) in set {
                self.perhaps(names, slot, value, by);
            }
            if let Some((first, rest)) = given.split_first() {
                let only = rest.iter().all(|e| e == first).then_some(*first);
                way.passed.push((only, by));
            }
        }
    }

    /// The name in `slot` could have been set to something else: `to`, where that is
    /// known.
    fn perhaps(&mut self, names: &mut Names, slot: usize, to: Option<&'p Expr>, by: By) {
        if let Some(Some(value)) = names.lets.get_mut(slot) {
            value.by = match to.and_then(|to| gives(to, &value.what)) {
                Some(false) => self.by_other(value.by, by),
                _ => self.by_both(value.by, by),
            };
        }
    }

    /// `test` led elsewhere than where another answer would have led.
    fn otherwise(&mut self, test: By, here: Here) -> By {
        let known = self.both(test.sure, test.beside);
        let test = By {
            sure: NOTHING,
            beside: NOTHING,
            else_: self.both(known, test.else_),
            ..test
        };
        self.of_step(test, here)
    }

    /// `test`, of what a statement that is `here` tests: that of the body that is asked
    /// about says what it does, as far as something else would have been done.
    fn of_step(&mut self, test: By, here: Here) -> By {
        match here.own || here.pasted {
            true => By {
                else_: NOTHING,
                led: self.both(test.else_, test.led),
                ..test
            },
            false => test,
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
            // Some round; what was set in others is not known.
            self.forget(body, names);
            self.put(names, slot, Given::Unknown.known());
            return self.one_of(&[body], names, here, way);
        };
        let (mut set, mut given) = (Vec::new(), Vec::new());
        leaves(body, &mut set, &mut given);
        // Each round takes a step, and only a `return` or the rule itself ends them
        // before the last.
        let to_the_end = given.is_empty() && !self.asks_needs && !may_ask(body, self.site);
        if to_the_end && i128::from(*last) - i128::from(*first) >= self.steps as i128 {
            return Err(Stop::TooLong);
        }
        // What is guessed of its rounds is looked at before the first and after each.
        let watched = here.own && self.watched.is_some();
        if watched && let Some(before) = first.checked_sub(1) {
            self.put(names, slot, Given::Int(before).known());
            self.watch(slot, names)?;
        }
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
            if watched {
                self.watch(slot, names)?;
            }
        }
        // With more rounds more would have been set or given.
        let ends = self.by_both(from.by, to.by);
        let by = self.otherwise(ends, here);
        for (slot, _) in set {
            self.perhaps(names, slot, None, by);
        }
        if !given.is_empty() {
            way.passed.push((None, by));
        }
        Ok(None)
    }

    /// Whether `b` is the value `a`, maybe read from a name, and not only an equal
    /// one.
    fn is_same(&self, a: &Val, b: &Val) -> bool {
        let read = |a: Cause, b: Cause| {
            a == b || matches!(self.causes[b as usize], Causes::Read(_, held) if held == a)
        };
        let all = |x: &[Val], y: &[Val]| {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.is_same(x, y))
        };
        let what = match (&a.what, &b.what) {
            (What::Bool(x), What::Bool(y)) => x == y,
            (What::Int(x), What::Int(y)) => x == y,
            (What::Text(x), What::Text(y)) => Rc::ptr_eq(x, y),
            (What::Dec(x), What::Dec(y)) => x.units == y.units && x.scale == y.scale,
            (What::None, What::None) => true,
            (What::Some(x), What::Some(y)) => Rc::ptr_eq(x, y) || self.is_same(x, y),
            (What::List(x), What::List(y)) | (What::Record(x), What::Record(y)) => {
                Rc::ptr_eq(x, y) || all(x, y)
            }
            (What::Case(x, inner), What::Case(y, other)) => {
                x == y && (Rc::ptr_eq(inner, other) || self.is_same(inner, other))
            }
            _ => false,
        };
        what && read(a.by.sure, b.by.sure)
            && read(a.by.else_, b.by.else_)
            && read(a.by.beside, b.by.beside)
            && read(a.by.led, b.by.led)
            && read(a.shape, b.shape)
    }

    /// `here`, or where a statement of what is called and pasted in this body is:
    /// at the call, as what a function does.
    fn called_there(&mut self, statement: &'p FnStmt, here: Here) -> Here {
        let Some(function) = self.function.filter(|_| here.own) else {
            return here;
        };
        let around = (self.around.entry(std::ptr::from_ref(statement)))
            .or_insert_with(|| Some(&function.pasted[function.pasted_around(statement)?]));
        let Some(pasted) = *around else {
            return here;
        };
        if !self.of_call && pasted.sites.contains(&self.site) {
            return here;
        }
        Here {
            part: Some(self.call_of(pasted)),
            own: false,
            pasted: true,
        }
    }

    /// The part that is the call of what is pasted.
    fn call_of(&mut self, pasted: &Pasted) -> usize {
        if let Some(part) = self.pasted.get(&pasted.at) {
            return *part;
        }
        let part = self.part(Some(0), Is::Used, Some(pasted.at));
        self.pasted.insert(pasted.at, part);
        part
    }

    /// `holds`, of the entities down the lists `path` of `whole`, or of `whole`.
    fn keeps(&mut self, path: &[usize], holds: &'p Expr, whole: &Val) -> Got<()> {
        let Some((list, path)) = path.split_first() else {
            return self.asked(&self.rule.name, holds, vec![whole.clone()]);
        };
        let list = self.field(whole, *list)?;
        for item in self.items(&list)?.clone().iter() {
            self.keeps(path, holds, item)?;
        }
        Ok(())
    }

    /// What a step asks of the aggregate where it is: an invariant after a call of an
    /// action (SPEC.md §7.13.5), or what the step itself needs.
    fn kept_after(&mut self, holds: &'p Expr, names: &mut Names, here: Here) -> Got<()> {
        let Expr::Once { of, item, .. } = holds else {
            let holds = self.operand(holds, names, here)?;
            return self.holds(&self.rule.name, &holds);
        };
        let whole = self.as_it_is(of, names, here)?;
        self.asked(&self.rule.name, item, vec![whole])
    }

    /// `e`, with what it reads of a name not made something that is written here:
    /// what a change leaves as it was.
    fn as_it_is(&mut self, e: &'p Expr, names: &mut Names, here: Here) -> Got<Val> {
        Ok(match e {
            Expr::Param(k) => names.params.get(*k).cloned().ok_or(Stop::Unknown)?,
            Expr::Let(k) => {
                let value = names.lets.get(*k).cloned().flatten();
                value.ok_or(Stop::Unknown)?
            }
            Expr::At { of, .. } if is_read(of) => self.as_it_is(of, names, here)?,
            Expr::AggregateField { of, field, .. } | Expr::EntityField { of, field, .. } => {
                let of = self.as_it_is(of, names, here)?;
                self.field(&of, *field)?
            }
            Expr::ListAt { of, position, .. } => {
                let of = self.as_it_is(of, names, here)?;
                let position = self.as_it_is(position, names, here)?;
                self.items(&of)?[self.position(&position, &of)?].clone()
            }
            e => self.operand(e, names, here)?,
        })
    }

    /// The position of an item of `list`.
    fn position(&self, position: &Val, list: &Val) -> Got<usize> {
        let What::Int(at) = position.what else {
            return Err(Stop::Unknown);
        };
        let at = usize::try_from(at).map_err(|_| Stop::Unknown)?;
        (at < self.items(list)?.len())
            .then_some(at)
            .ok_or(Stop::Unknown)
    }

    /// What a field of an aggregate or an entity is set to, where that may be its
    /// list with a change: the rest of it is as it was.
    fn changed(&mut self, e: &'p Expr, names: &mut Names, here: Here) -> Got<Val> {
        let of_owner =
            |e: &Expr| matches!(e, Expr::AggregateField { .. } | Expr::EntityField { .. });
        let (list, k) = match e {
            Expr::ListAppend { of, .. } if of_owner(of) => (of, None),
            Expr::ListUpdate { of, position, .. } | Expr::ListRemoveAt { of, position, .. } => {
                (of, Some(position))
            }
            _ => return self.expr(e, names, here),
        };
        let mut list = self.as_it_is(list, names, here)?;
        let k = match k {
            Some(position) => {
                let position = self.as_it_is(position, names, here)?;
                Some(self.position(&position, &list)?)
            }
            None => None,
        };
        self.steps = self.steps.saturating_sub(self.items(&list)?.len());
        let mut items = self.items(&list)?.to_vec();
        let resized = match (e, k) {
            (Expr::ListAppend { item, written, .. }, _) => {
                let here = self.inside(here, written, 0, Is::Used);
                items.push(self.expr(item, names, here)?);
                self.written(here)
            }
            (Expr::ListRemoveAt { written, .. }, Some(k)) => {
                items.remove(k);
                let here = self.inside(here, written, 0, Is::Used);
                self.written(here)
            }
            (Expr::ListUpdate { item, .. }, Some(k)) => {
                names.params.insert(0, items[k].clone());
                items[k] = self.expr(item, names, here)?;
                names.params.remove(0);
                NOTHING
            }
            _ => unreachable!("a change of a list"),
        };
        list.shape = self.both(list.shape, resized);
        list.what = What::List(Rc::new(items));
        Ok(list)
    }

    /// How many fields the aggregate or entity `name` has: its states come after
    /// them.
    fn fields_of(&self, name: &str) -> Got<usize> {
        let program = self.program;
        let aggregate = program.aggregates.iter().find(|a| a.name == name);
        let entity = program.entities.iter().find(|e| e.name == name);
        (aggregate.map(|a| a.fields.len()))
            .or(entity.map(|e| e.fields.len()))
            .ok_or(Stop::Unknown)
    }

    /// The entities in the owned lists of `whole`, an `owner`, at any depth: which entity
    /// each is, and its identity.
    fn identities(&mut self, owner: &str, whole: &Val, out: &mut Vec<(&'p str, Val)>) -> Got<()> {
        let program = self.program;
        let aggregate = program.aggregates.iter().find(|a| a.name == owner);
        let entity = |name: &str| program.entities.iter().find(|e| e.name == name);
        let fields = (aggregate.map(|a| &a.fields))
            .or(entity(owner).map(|e| &e.fields))
            .ok_or(Stop::Unknown)?;
        for (k, field) in fields.iter().enumerate() {
            let Ty::List(element) = &field.ty else {
                continue;
            };
            let Ty::EntityRef(name) = &**element else {
                continue;
            };
            let Some(entity) = entity(name) else {
                continue;
            };
            let list = self.field(whole, k)?;
            for item in self.items(&list)?.clone().iter() {
                out.push((&entity.name, self.field(item, entity.key)?));
                self.identities(name, item, out)?;
            }
        }
        Ok(())
    }

    /// The state of the dimension `dim` of `of`, an `entity`.
    fn state(&self, of: &Val, entity: &str, dim: usize) -> Got<Val> {
        let What::Record(parts) = &of.what else {
            return Err(Stop::Unknown);
        };
        let state = parts.get(self.fields_of(entity)? + dim);
        state.cloned().ok_or(Stop::Unknown)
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
        let here = self.inside(here, written, 0, Is::Item);
        let mut item = self.expr(item, names, here)?;
        let led = self.picked(&item.what, by);
        item.by = self.by_both(item.by, led);
        let by = self.picked(&What::Unknown, by);
        let Some((items, list_by, shape)) = names.list(slot) else {
            return Err(Stop::Unknown);
        };
        if Rc::strong_count(items) > 1 {
            self.steps = self.steps.saturating_sub(items.len());
        }
        Rc::make_mut(items).push(item);
        *shape = self.both(*shape, by.sure);
        list_by.else_ = self.both(list_by.else_, by.else_);
        list_by.led = self.both(list_by.led, by.led);
        Ok(())
    }

    /// Sets a name where `by` decided that the run comes here.
    fn set(&mut self, names: &mut Names, slot: usize, mut value: Val, by: By, here: Here) {
        if by != By::default() {
            let before = names.lets.get(slot).cloned().flatten();
            self.set_by(&mut value, before.as_ref(), by, here);
        }
        self.put(names, slot, value);
    }

    /// `by`, which led to where something is set to `value`. In a step the change is
    /// what breaks a rule, and what led to it only where the change says nothing.
    fn led(&mut self, value: &Val, by: By, here: Here) -> By {
        let mut own = By::default();
        self.whole(value, &mut own);
        let by = self.picked(&value.what, by);
        let all = self.both(by.sure, by.else_);
        let all = self.both(all, by.beside);
        match self.kept.is_some() && here.own && own.sure != NOTHING {
            true => By {
                led: self.both(all, by.led),
                ..By::default()
            },
            false => by,
        }
    }

    /// `by` decided that it is `value` and no longer `before`: only the fields and
    /// the items that are others.
    fn set_by(&mut self, value: &mut Val, before: Option<&Val>, by: By, here: Here) {
        match (&mut value.what, before.map(|before| &before.what)) {
            (What::Record(fields), Some(What::Record(had))) if fields.len() == had.len() => {
                for (field, had) in Rc::make_mut(fields).iter_mut().zip(had.iter()) {
                    if !self.is_same(field, had) {
                        self.set_by(field, Some(had), by, here);
                    }
                }
            }
            (What::List(items), Some(What::List(had)))
                if had.len() <= items.len()
                    && had
                        .iter()
                        .zip(items.iter())
                        .all(|(a, b)| self.is_same(a, b)) =>
            {
                for item in Rc::make_mut(items).iter_mut().skip(had.len()) {
                    let by = self.led(item, by, here);
                    item.by = self.by_both(item.by, by);
                }
                let by = match value.shape {
                    NOTHING => by,
                    _ => self.led(value, by, here),
                };
                value.shape = self.both(value.shape, by.sure);
                value.by.else_ = self.both(value.by.else_, by.else_);
                value.by.led = self.both(value.by.led, by.led);
            }
            (What::List(items), Some(What::List(had))) if items.len() == had.len() => {
                for (item, had) in Rc::make_mut(items).iter_mut().zip(had.iter()) {
                    if !self.is_same(item, had) {
                        self.set_by(item, Some(had), by, here);
                    }
                }
            }
            _ => {
                let by = self.led(value, by, here);
                value.by = self.by_both(value.by, by);
            }
        }
    }

    fn step(&mut self) -> Got<()> {
        self.takes(1)
    }

    /// Takes as many steps as something is large that is made or read whole: what grows
    /// from round to round grows no further than the steps last.
    fn takes(&mut self, size: usize) -> Got<()> {
        self.steps = self.steps.checked_sub(size).ok_or(Stop::TooLong)?;
        Ok(())
    }

    fn call(&mut self, function: usize, args: Vec<Val>, here: Here) -> Got<Val> {
        let program = self.program;
        let function = program.functions.get(function).ok_or(Stop::Unknown)?;
        let mut names = Names {
            params: args,
            lets: Vec::new(),
        };
        // What it makes is made by the call.
        let here = Here {
            own: false,
            pasted: false,
            ..here
        };
        self.gives(function, &mut names, here)
    }

    /// What `function` gives on these parameters. Where that is not known it hangs
    /// on all that it is given.
    fn gives(&mut self, function: &'p Function, names: &mut Names, here: Here) -> Got<Val> {
        let depth = self.depth;
        let args = names.params.clone();
        match self.block(&function.body, names, here, &mut Way::default()) {
            Ok(Some(value)) => Ok(value),
            Ok(None) | Err(Stop::Unknown) => {
                self.depth = depth;
                let mut by = By::default();
                args.iter().for_each(|value| self.whole(value, &mut by));
                Ok(Val::of(What::Unknown, by))
            }
            Err(ended) => Err(ended),
        }
    }

    /// Adds what every part of `value` was made from.
    fn whole(&mut self, value: &Val, by: &mut By) {
        // The next step finds that none are left.
        if self.step().is_err() {
            return;
        }
        by.sure = self.both(by.sure, value.by.sure);
        by.sure = self.both(by.sure, value.by.beside);
        by.sure = self.both(by.sure, value.shape);
        match &value.what {
            What::Some(inner) | What::Case(_, inner) => self.whole(inner, by),
            What::List(parts) | What::Record(parts) => {
                parts.iter().for_each(|part| self.whole(part, by));
            }
            _ => {}
        }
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
            return Err(Stop::TooLong);
        }
        let around = (self.depth, names.params.len());
        let value = match self.worked_out(e, names, here) {
            // Only what asks for it is not known either.
            Err(Stop::Unknown) => {
                self.depth = around.0;
                let more = names.params.len() - around.1;
                names.params.drain(..more);
                Val::of(What::Unknown, By::default())
            }
            value => value?,
        };
        self.depth -= 1;
        if let (true, Some(part), What::List(items)) = (here.own, here.part, &value.what)
            && self.listed + items.len() <= LISTED
        {
            self.listed += items.len();
            self.lists.push((part, items.clone()));
        }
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
        let of = Val::of;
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
                        ..By::default()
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
                let items = (items.iter().enumerate())
                    .map(|(k, item)| {
                        let here = self.inside(here, written, k, Is::Item);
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
                let mut base = self.argument(base, (written, fields.len()), names, here)?;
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
                    && self.parts[part].site.is_none()
                {
                    self.parts[part].site = Some(*site);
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
            Expr::AggregateField { .. } | Expr::EntityField { .. } => {
                let value = self.as_it_is(e, names, here)?;
                self.read(value, here)?
            }
            Expr::EntityState {
                of: whole,
                entity,
                dim,
            } => {
                let whole = self.as_it_is(whole, names, here)?;
                let state = self.state(&whole, entity, *dim)?;
                let What::Case(case, _) = state.what else {
                    return Err(Stop::Unknown);
                };
                let by = self.shaped(&state);
                let case = i64::try_from(case).map_err(|_| Stop::Unknown)?;
                self.read(of(What::Int(case), by), here)?
            }
            Expr::StateField {
                of: whole,
                entity,
                dim,
                index,
                ..
            } => {
                let whole = self.as_it_is(whole, names, here)?;
                let state = self.state(&whole, entity, *dim)?;
                let What::Case(_, fields) = &state.what else {
                    return Err(Stop::Unknown);
                };
                let value = self.field(fields, *index)?;
                self.read(value, here)?
            }
            Expr::Entity {
                fields,
                start,
                written,
                ..
            } => {
                let mut parts = self.each(fields, written, Is::Field, names, here)?;
                for (dim, state) in start.iter().enumerate() {
                    let here = self.inside(here, written, fields.len() + dim, Is::Field);
                    parts.push(self.expr(state, names, here)?);
                }
                of(What::Record(Rc::new(parts)), By::default())
            }
            Expr::State {
                state,
                fields,
                written,
                ..
            } => {
                let fields = self.each(fields, written, Is::Field, names, here)?;
                let fields = of(What::Record(Rc::new(fields)), By::default());
                self.shape(What::Case(*state, Rc::new(fields)), here)
            }
            Expr::Distinct { entity, of: whole } => {
                let whole = self.as_it_is(whole, names, here)?;
                let mut held = Vec::new();
                self.identities(entity, &whole, &mut held)?;
                let mut all = of(What::Bool(true), By::default());
                for (k, (entity, key)) in held.iter().enumerate() {
                    for (other, same) in &held[..k] {
                        if entity != other {
                            continue;
                        }
                        let (same, by) = self.equal(key, same)?;
                        match same {
                            Some(true) => return Ok(of(What::Bool(false), by)),
                            Some(false) => all.by = self.by_both(all.by, by),
                            None => all.what = What::Unknown,
                        }
                    }
                }
                all
            }
            Expr::EntityWith {
                of: whole,
                fields,
                written,
                ..
            } => {
                let mut whole = self.as_it_is(whole, names, here)?;
                for (k, (field, value)) in fields.iter().enumerate() {
                    let here = self.inside(here, written, k, Is::Field);
                    let value = self.changed(value, names, here)?;
                    let What::Record(parts) = &mut whole.what else {
                        return Err(Stop::Unknown);
                    };
                    *Rc::make_mut(parts).get_mut(*field).ok_or(Stop::Unknown)? = value;
                }
                whole
            }
            Expr::EntityMove {
                of: whole,
                entity,
                dim,
                target,
                fields,
                written,
            } => {
                let mut whole = self.as_it_is(whole, names, here)?;
                let here = self.inside(here, written, 0, Is::Field);
                let mut held = Vec::new();
                for (k, field) in fields.iter().enumerate() {
                    let here = self.inside(here, written, k + 1, Is::Field);
                    held.push(self.expr(field, names, here)?);
                }
                let held = of(What::Record(Rc::new(held)), By::default());
                let state = self.shape(What::Case(*target, Rc::new(held)), here);
                let place = self.fields_of(entity)? + dim;
                let What::Record(parts) = &mut whole.what else {
                    return Err(Stop::Unknown);
                };
                *Rc::make_mut(parts).get_mut(place).ok_or(Stop::Unknown)? = state;
                whole
            }
            Expr::ListUpdate { .. } | Expr::ListRemoveAt { .. } => self.changed(e, names, here)?,
            Expr::ListAll { of: list, item, .. } => {
                let list = self.operand(list, names, here)?;
                let mut all = of(What::Bool(true), By::default());
                all.by = self.shaped(&list);
                for part in self.items(&list)?.clone().iter() {
                    names.params.insert(0, part.clone());
                    let holds = self.operand(item, names, here)?;
                    names.params.remove(0);
                    match holds.what {
                        What::Bool(true) => all.by = self.by_each(all.by, holds.by),
                        What::Bool(false) => return Ok(holds),
                        _ => all.what = What::Unknown,
                    }
                }
                all
            }
            Expr::Param(k) => {
                let value = names.params.get(*k).cloned().ok_or(Stop::Unknown)?;
                self.read(value, here)?
            }
            Expr::Let(k) => {
                let value = names.lets.get(*k).cloned().flatten();
                self.read(value.ok_or(Stop::Unknown)?, here)?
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
                    What::Int(n) => n.checked_neg().map(What::Int),
                    What::Dec(d) => Dec::within(-d.units, d.scale).map(What::Dec),
                    _ => None,
                };
                let what = what.unwrap_or(What::Unknown);
                of(what, number.by)
            }
            Expr::Arith {
                op, left, right, ..
            } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let what = arith(*op, &a.what, &b.what).unwrap_or(What::Unknown);
                of(what, self.by_both(a.by, b.by))
            }
            Expr::Order {
                op, left, right, ..
            } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let both = match (&a.what, &b.what) {
                    (What::Int(x), What::Int(y)) => Some((i128::from(*x), i128::from(*y))),
                    (What::Dec(x), What::Dec(y)) => x.aligned(*y).map(|(x, y, _)| (x, y)),
                    _ => None,
                };
                let holds = both.map(|(x, y)| match op {
                    OrderOp::Lt => x < y,
                    OrderOp::Le => x <= y,
                    OrderOp::Gt => x > y,
                    OrderOp::Ge => x >= y,
                });
                of(What::answer(holds), self.by_each(a.by, b.by))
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
                // Instants are compared without the `Z` at their ends; UTF-8
                // keeps the order of the characters (SPEC.md §7.17.7).
                let end = match ty {
                    crate::core::Ty::Instant => "Z",
                    _ => "",
                };
                let read = |text: &Rc<str>| text.strip_suffix(end).unwrap_or(text).to_string();
                let holds = match (&a.what, &b.what) {
                    (What::Text(x), What::Text(y)) => Some(read(x) < read(y)),
                    _ => None,
                };
                of(What::answer(holds), self.by_each(a.by, b.by))
            }
            Expr::Equal { left, right, .. } => {
                let (a, b) = (
                    self.operand(left, names, here)?,
                    self.operand(right, names, here)?,
                );
                let (equal, by) = self.equal(&a, &b)?;
                of(What::answer(equal), by)
            }
            Expr::Not(inner) => {
                let inner = self.operand(inner, names, here)?;
                of(
                    What::answer(self.is_true(&inner).ok().map(|yes| !yes)),
                    inner.by,
                )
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
                    return Ok(of(What::Unknown, text.by));
                };
                self.takes(said.len())?;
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
                let count = match &list.what {
                    What::List(items) => What::Int(items.len() as i64),
                    _ => What::Unknown,
                };
                let by = self.shaped(&list);
                of(count, by)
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
                let here = self.inside(here, written, 0, Is::Item);
                let item = self.expr(item, names, here)?;
                let What::List(items) = &mut list.what else {
                    return Err(Stop::Unknown);
                };
                if Rc::strong_count(items) > 1 {
                    self.takes(items.len())?;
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
                        What::Text(said) => {
                            self.takes(said.len())?;
                            text.push_str(said);
                        }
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
                let none = match option.what {
                    What::Unknown => None,
                    What::None => Some(true),
                    _ => Some(false),
                };
                let by = self.shaped(&option);
                of(What::answer(none), by)
            }
            Expr::IsCase {
                case, of: whole, ..
            } => {
                let whole = self.operand(whole, names, here)?;
                let is = match whole.what {
                    What::Case(is, _) => Some(is == *case),
                    _ => None,
                };
                let by = self.shaped(&whole);
                of(What::answer(is), by)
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
                let taken = match self.is_true(&test) {
                    Ok(true) => then,
                    Ok(false) => otherwise,
                    Err(_) => return Ok(of(What::Unknown, test.by)),
                };
                let mut value = self.operand(taken, names, here)?;
                let led = self.picked(&value.what, test.by);
                value.by = self.by_each(value.by, led);
                value
            }
            // Which it is hangs on what is looked for.
            Expr::ListFind {
                of: list,
                field,
                key,
                ..
            } => {
                let key = self.operand(key, names, here)?;
                let list = self.as_it_is(list, names, here)?;
                let mut found = Some(-1);
                if let What::List(items) = &list.what {
                    for (at, item) in items.iter().enumerate() {
                        let is = match field {
                            Some(field) => self.field(item, *field)?,
                            None => item.clone(),
                        };
                        match self.equal(&is, &key)?.0 {
                            Some(false) => {}
                            Some(true) => {
                                found = i64::try_from(at).ok();
                                break;
                            }
                            None => {
                                found = None;
                                break;
                            }
                        }
                    }
                } else {
                    found = None;
                }
                of(found.map_or(What::Unknown, What::Int), key.by)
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
        let left_is = self.is_true(&left).ok();
        if left_is == Some(ends) {
            left.what = What::Bool(with);
            return Ok(left);
        }
        let mut right = self.operand(right, names, here)?;
        // What `right` alone settles as well is settled by it.
        let right_is = self.is_true(&right).ok();
        if right_is != Some(with) {
            right.by = self.by_each(left.by, right.by);
            if left_is.is_none() {
                right.what = What::Unknown;
            }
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
            ..value.by
        }
    }

    fn field(&mut self, of: &Val, field: usize) -> Got<Val> {
        let What::Record(fields) = &of.what else {
            return Ok(Val::of(What::Unknown, of.by));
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
    /// by the first part that does. `None` where that is not known.
    fn equal(&mut self, a: &Val, b: &Val) -> Got<(Option<bool>, By)> {
        self.step()?;
        let each = self.by_each(a.by, b.by);
        let (a_shaped, b_shaped) = (self.shaped(a), self.shaped(b));
        let each_shaped = self.by_each(a_shaped, b_shaped);
        // What has parts hangs on those.
        let own = self.by_both(a.by, b.by);
        let shaped = self.by_both(a_shaped, b_shaped);
        let (pairs, whole) = match (&a.what, &b.what) {
            (What::Bool(x), What::Bool(y)) => return Ok((Some(x == y), each)),
            (What::Int(x), What::Int(y)) => return Ok((Some(x == y), each)),
            (What::Text(x), What::Text(y)) => return Ok((Some(x == y), each)),
            (What::Unwritten(x), What::Unwritten(y)) => return Ok((Some(x == y), each)),
            // The program writes the one and not the other.
            (What::Text(_), What::Unwritten(_)) | (What::Unwritten(_), What::Text(_)) => {
                return Ok((Some(false), each));
            }
            (What::Dec(x), What::Dec(y)) => {
                return Ok((x.aligned(*y).map(|(x, y, _)| x == y), each));
            }
            (What::None, What::None) => return Ok((Some(true), each_shaped)),
            (What::None, What::Some(_)) | (What::Some(_), What::None) => {
                return Ok((Some(false), each_shaped));
            }
            (What::Case(x, _), What::Case(y, _)) if x != y => {
                return Ok((Some(false), each_shaped));
            }
            (What::List(x), What::List(y)) if x.len() != y.len() => {
                return Ok((Some(false), each_shaped));
            }
            (What::Some(x), What::Some(y)) | (What::Case(_, x), What::Case(_, y)) => {
                (vec![(&**x, &**y)], shaped)
            }
            (What::List(x), What::List(y)) => (x.iter().zip(y.iter()).collect(), shaped),
            (What::Record(x), What::Record(y)) => (x.iter().zip(y.iter()).collect(), own),
            _ => return Ok((None, shaped)),
        };
        let (mut all, mut same) = (whole, Some(true));
        for (x, y) in pairs {
            let (equal, by) = self.equal(x, y)?;
            if equal == Some(false) {
                return Ok((equal, self.by_both(own, by)));
            }
            same = same.and(equal);
            all = self.by_both(all, by);
        }
        Ok((same, all))
    }

    // The rule.

    /// The run ends where `holds`, of the rule asked about, is false.
    fn holds(&mut self, name: &str, holds: &Val) -> Got<()> {
        if name != self.rule.name {
            return Ok(());
        }
        match holds.what {
            What::Bool(false) => Err(Stop::False(holds.by)),
            What::Bool(true) => Ok(()),
            // It may be this one that is false.
            _ => {
                self.perhaps.get_or_insert((holds.by, self.asked_of));
                Ok(())
            }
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
            pasted: false,
        };
        let holds = self.expr(rule, &mut names, here)?;
        self.holds(name, &holds)
    }

    /// What the body promises of what it gives.
    fn promised(&mut self, part: usize, value: &Val) -> Got<()> {
        if self.rule.kind != "ensures" {
            return Ok(());
        }
        self.asked_of = Some(part);
        for ensures in self.ensures {
            let mut values = self.arguments.clone();
            values.push(value.clone());
            self.asked(&ensures.name, &ensures.expr, values)?;
        }
        Ok(())
    }

    /// What is asked before `of` is worked out: what a call `requires`.
    fn check(&mut self, of: &'p Expr, names: &mut Names, here: Here) -> Got<()> {
        if self.rule.kind != "requires" {
            return self.required_rules(of, names, here);
        }
        match of {
            Expr::ToInt(text, written) => {
                let text = self.argument(text, (written, 0), names, here)?;
                let number = match &text.what {
                    What::Text(said) => Some(crate::run::to_int(said).is_some()),
                    _ => None,
                };
                let holds = Val::of(What::answer(number), text.by);
                self.holds(crate::standard::IS_NUMBER, &holds)
            }
            Expr::ListAt {
                of: list,
                position,
                written,
                ..
            } => {
                let list = self.argument(list, (written, 0), names, here)?;
                let position = self.argument(position, (written, 1), names, here)?;
                let shaped = self.shaped(&list);
                let by = self.by_both(position.by, shaped);
                let holds = match (&position.what, &list.what) {
                    // One below 0 is in no list.
                    (What::Int(at), _) if *at < 0 => Val::of(What::Bool(false), position.by),
                    (What::Int(at), What::List(items)) => {
                        let inside = usize::try_from(*at).is_ok_and(|at| at < items.len());
                        Val::of(What::Bool(inside), by)
                    }
                    _ => Val::of(What::Unknown, by),
                };
                self.holds(crate::standard::IN_RANGE, &holds)
            }
            Expr::Remainder(_, divisor, written) => {
                let divisor = self.argument(divisor, (written, 1), names, here)?;
                let above = match divisor.what {
                    What::Int(number) => Some(number > 0),
                    _ => None,
                };
                let holds = Val::of(What::answer(above), divisor.by);
                self.holds(crate::standard::POSITIVE_DIVISOR, &holds)
            }
            _ => self.required_rules(of, names, here),
        }
    }

    /// What the body of `called`, a constructor or an action, needs of what it is
    /// given.
    fn needs(&mut self, called: &'p Function, params: Vec<Val>, here: Here) -> Got<()> {
        let mut names = Names {
            params,
            lets: Vec::new(),
        };
        self.asks_needs = true;
        self.gives(called, &mut names, Here { own: false, ..here })?;
        self.asks_needs = false;
        Ok(())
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
        if called.requires.is_empty() && called.makes().is_none() {
            return Ok(());
        }
        let args = self.each(args, written, Is::Used, names, here)?;
        if called.makes().is_some() {
            self.needs(called, args.clone(), here)?;
        }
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

/// Whether `e` is the list in `slot` with one more item.
fn appends_to(e: &Expr, slot: usize) -> bool {
    matches!(e, Expr::ListAppend { of, .. } if **of == Expr::Let(slot))
}

/// Whether `e` reads a name, or a part of what it holds.
fn is_read(e: &Expr) -> bool {
    use Expr::{AggregateField, EntityField, Let, ListAt, Param};
    matches!(
        e,
        Param(_) | Let(_) | AggregateField { .. } | EntityField { .. } | ListAt { .. }
    )
}

/// The names a block may set, and what it may return.
fn leaves<'p>(
    block: &'p [FnStmt],
    set: &mut Vec<(usize, Option<&'p Expr>)>,
    given: &mut Vec<&'p Expr>,
) {
    for statement in block {
        match statement {
            FnStmt::Return(value) => given.push(value),
            FnStmt::Let { slot, value } => set.push((*slot, Some(value))),
            _ => set.extend(statement.sets().into_iter().map(|slot| (slot, None))),
        }
        for inner in statement.blocks() {
            leaves(inner, set, given);
        }
    }
}

/// Whether the rule may be asked in `block`, at the place `site` or of what it calls.
fn may_ask(block: &[FnStmt], site: usize) -> bool {
    has_site(block, site)
        || block.iter().any(|statement| {
            let asks = matches!(
                statement,
                FnStmt::Check { .. } | FnStmt::Act { .. } | FnStmt::Make { .. }
            );
            asks || (statement.blocks().into_iter()).any(|block| may_ask(block, site))
        })
}

/// Whether the place `site` is in `block`.
fn has_site(block: &[FnStmt], site: usize) -> bool {
    fn has(e: &Expr, site: usize) -> bool {
        matches!(e, Expr::At { site: at, .. } if *at == site)
            || e.children().into_iter().any(|e| has(e, site))
    }
    block.iter().any(|statement| {
        statement.exprs().into_iter().any(|e| has(e, site))
            || (statement.blocks().into_iter()).any(|block| has_site(block, site))
    })
}

/// Whether the literal `e` gives just this value.
fn gives(e: &Expr, what: &What) -> Option<bool> {
    match (e, what) {
        (Expr::At { of, .. }, _) => gives(of, what),
        (Expr::Bool(x), What::Bool(y)) => Some(x == y),
        (Expr::Int(x), What::Int(y)) => Some(x == y),
        (Expr::Text(x), What::Text(y)) => Some(**x == **y),
        (Expr::None { .. }, What::None) => Some(true),
        (Expr::None { .. }, What::Some(_)) | (Expr::Some(_), What::None) => Some(false),
        _ => None,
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
