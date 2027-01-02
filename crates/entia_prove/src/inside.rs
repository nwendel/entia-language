//! What a lambda needs, proved where it is written (SPEC.md §7.46.25). A lambda is a
//! function of the run form, and is first proved as one: for whatever it may be given.
//! What is not proved so is asked in the body it is written in, with what is known
//! there: [`Unit::asks_given`] reads the function that the lambda is given to, and
//! where that one calls it, the lambda's body, with what it is called with. One that is
//! kept may be called with anything of its types, at any time; what is known around it
//! stays so, since no value changes.
//!
//! What a function calls with what, and when, is read from its body, at this one
//! place ([`Unit::read_calls_of`]).

use super::*;

/// The functions made where they are written: lambdas, and those that stand for a call
/// of a function given by its name or for another type.
#[derive(Debug, Default, Clone)]
pub(super) struct Lambdas {
    /// Those that are not proved for all that they may be given, with what is reported
    /// of them.
    open: HashMap<usize, Vec<Diagnostic>>,
    /// What each function is given, also by what it is given (`Refined::given`).
    given: Vec<BTreeSet<usize>>,
    /// The function that each case of a function type is, by the value that holds what
    /// it reads.
    kept: HashMap<usize, usize>,
    /// The number of the first place of each function, among the places of all.
    first: Vec<usize>,
    /// Which of `Program::named_at` each expression gives: by where it is in memory,
    /// and the function.
    named: HashMap<(usize, usize), usize>,
}

/// The numbers of places in other functions than the one that is proved begin here,
/// and then those of names of functions.
const ELSEWHERE: usize = 1 << 40;
const NAMED: usize = 1 << 41;

/// Which functions are asked for where they are called or kept.
#[derive(Debug, Clone)]
pub(super) enum Asking {
    /// Those written in the body that is read: not what it was given itself, which is
    /// asked for where that was written.
    Written(BTreeSet<usize>),
    /// These, in the body of a function that they are given to.
    Given(BTreeSet<usize>),
}

/// An expression by its place in memory.
pub(super) fn place_of(e: &Expr) -> usize {
    std::ptr::from_ref(e) as usize
}

/// Every expression in `body`, the inner ones first, as they are worked out.
fn all_of_body<'e>(body: &'e [FnStmt], out: &mut Vec<&'e Expr>) {
    for s in body {
        for e in s.exprs() {
            inside_of(e, out);
        }
        if let FnStmt::For { invariants, .. } = s {
            invariants.iter().for_each(|i| inside_of(&i.expr, out));
        }
        s.blocks().into_iter().for_each(|b| all_of_body(b, out));
    }
}

fn inside_of<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    e.children().into_iter().for_each(|e| inside_of(e, out));
    out.push(e);
}

fn all_of_function(f: &Function) -> Vec<&Expr> {
    let mut all = Vec::new();
    f.requires.iter().for_each(|r| inside_of(&r.expr, &mut all));
    all_of_body(&f.body, &mut all);
    (f.refined.ensures.iter()).for_each(|r| inside_of(&r.expr, &mut all));
    all
}

static NOTHING: BTreeSet<usize> = BTreeSet::new();

/// Everything that may give a function to another or keep it: its file, its expressions and
/// which function it is.
fn bodies_of(program: &Program) -> Vec<(&str, Vec<&Expr>, Option<usize>)> {
    let mut out: Vec<(&str, Vec<&Expr>, Option<usize>)> = (program.functions.iter().enumerate())
        .map(|(k, f)| (f.path.as_str(), all_of_function(f), Some(k)))
        .collect();
    let actions = (program.bodies.iter()).flat_map(|b| b.actions.iter().chain(&b.deletions));
    for f in program.commands.iter().chain(actions) {
        out.push((&f.path, all_of_function(f), None));
    }
    let rules = (program.invariants.iter()).map(|i| (i.path.as_str(), &i.expr));
    let owned = program.bodies.iter().flat_map(|b| &b.invariants);
    let owned = owned.map(|r| (r.path.as_str(), &r.expr));
    let agree = (program.agreements.iter()).map(|a| (a.path.as_str(), &a.expr));
    for (path, e) in rules.chain(owned).chain(agree) {
        let mut all = Vec::new();
        inside_of(e, &mut all);
        out.push((path, all, None));
    }
    out
}

/// `program` with its constants as they are written, also those that are worked out: a run
/// says what a constant is, and not that what its lambdas need is so wherever it is read.
pub(super) fn as_written(program: &Program) -> Program {
    let mut program = program.clone();
    for function in &mut program.functions {
        if let Some(written) = function.refined.as_written.take() {
            *function = *written;
        }
    }
    program
}

/// The functions made where they are written that `part` is about, each group after those
/// that are written in it.
pub(super) fn made(program: &Proving<'_>, part: Part<'_>) -> Vec<BTreeSet<usize>> {
    let lambdas = &program.lambdas;
    let writes = |k: usize| -> BTreeSet<usize> {
        (all_of_function(&program.functions[k]).into_iter())
            .flat_map(|e| lambdas.made_in(e, &lambdas.given[k]))
            .collect()
    };
    let all: BTreeSet<usize> = match part {
        Part::All | Part::Except(_) => (0..program.functions.len())
            .filter(|k| is_made(&program.functions[*k]))
            .collect(),
        Part::Only(only) => {
            let mut all = BTreeSet::new();
            let mut left = only.to_vec();
            while let Some(k) = left.pop() {
                let written = writes(k);
                left.extend(written.into_iter().filter(|f| all.insert(*f)));
            }
            all.retain(|k| is_made(&program.functions[*k]));
            all
        }
    };
    let mut left: BTreeMap<usize, BTreeSet<usize>> = all.iter().map(|k| (*k, writes(*k))).collect();
    let mut groups = Vec::new();
    while !left.is_empty() {
        let mut ready: BTreeSet<usize> = (left.iter())
            .filter(|(_, written)| !written.iter().any(|f| left.contains_key(f)))
            .map(|(k, _)| *k)
            .collect();
        // None is written in itself.
        if ready.is_empty() {
            ready = left.keys().copied().collect();
        }
        left.retain(|k, _| !ready.contains(k));
        groups.push(ready);
    }
    groups
}

/// Whether the function is made where it is written, and so has nothing of its own to
/// be proved for all it may be given.
fn is_made(f: &Function) -> bool {
    f.role == Role::Plain && f.declared.is_none()
}

impl Lambdas {
    pub(super) fn of(program: &Program) -> Self {
        let mut given: Vec<BTreeSet<usize>> = (program.functions.iter())
            .map(|f| f.refined.given.iter().map(|(g, _)| *g).collect())
            .collect();
        loop {
            let more: Vec<BTreeSet<usize>> = (given.iter())
                .map(|all| all.iter().flat_map(|g| given[*g].iter().copied()).collect())
                .collect();
            let mut grew = false;
            for (all, more) in given.iter_mut().zip(more) {
                let before = all.len();
                all.extend(more);
                grew |= all.len() > before;
            }
            if !grew {
                break;
            }
        }
        let by_name: HashMap<&str, usize> = (program.functions.iter().enumerate())
            .filter(|(_, f)| f.role == Role::Plain)
            .map(|(k, f)| (f.name.as_str(), k))
            .collect();
        let kept_types: HashSet<&str> = (program.choices.iter())
            .filter(|c| c.name.starts_with("function("))
            .flat_map(|c| &c.cases)
            .filter_map(|case| match case {
                Ty::ValueRef(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let kept = (program.values.iter().enumerate())
            .filter(|(_, v)| kept_types.contains(v.name.as_str()))
            .filter_map(|(k, v)| Some((k, *by_name.get(v.name.as_str())?)))
            .collect();
        let mut next = ELSEWHERE;
        let first = (program.functions.iter())
            .map(|f| {
                let first = next;
                next += f.sites.len();
                first
            })
            .collect();
        let mut lambdas = Lambdas {
            open: HashMap::new(),
            given,
            kept,
            first,
            named: HashMap::new(),
        };
        if !program.named_at.is_empty() {
            lambdas.names(program);
        }
        lambdas
    }

    /// Finds the place of each function that is given by a name: in each file, the one
    /// that is given first is the first that is written.
    fn names(&mut self, program: &Program) {
        let named: HashSet<usize> = program.named_at.iter().map(|(f, ..)| *f).collect();
        let mut so_far: HashMap<(&str, usize), usize> = HashMap::new();
        for (path, body, _) in bodies_of(program) {
            // Each use of a generic function is the same text.
            so_far.retain(|(at, _), _| *at != path);
            for e in body {
                for f in self.made_in(e, &BTreeSet::new()) {
                    if !named.contains(&f) {
                        continue;
                    }
                    let mut places: Vec<(usize, Span)> = (program.named_at.iter().enumerate())
                        .filter(|(_, (of, at, _))| *of == f && at == path)
                        .map(|(k, (.., span))| (k, *span))
                        .collect();
                    places.sort_by_key(|(_, span)| span.start);
                    let k = so_far.entry((path, f)).or_default();
                    if let Some((at, _)) = places.get(*k).or(places.last()) {
                        self.named.insert((place_of(e), f), *at);
                    }
                    *k += 1;
                }
            }
        }
    }

    /// The functions that `e` gives to one that it calls, or keeps, but for
    /// those `around` was given itself.
    fn made_in(&self, e: &Expr, around: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut all = match e {
            Expr::Call { function, .. } => self.given[*function].clone(),
            Expr::Case { of, .. } => match self.kept_in(of) {
                Some(f) => {
                    let mut all = self.given[f].clone();
                    all.insert(f);
                    all
                }
                None => return BTreeSet::new(),
            },
            _ => return BTreeSet::new(),
        };
        all.retain(|f| !around.contains(f));
        all
    }

    /// Those of `to` that `e` calls, gives to a function that it calls, or keeps.
    fn used_in(&self, e: &Expr, to: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut all = self.made_in(e, &NOTHING);
        if let Expr::Call { function, .. } = e {
            all.insert(*function);
        }
        all.intersection(to).copied().collect()
    }

    fn kept_in(&self, held: &Expr) -> Option<usize> {
        match held {
            Expr::Record { value, .. } => self.kept.get(value).copied(),
            _ => None,
        }
    }

    /// Those of `all` that give or keep one that has to be proved there, in a body that was
    /// `given` what it did not write, with those.
    fn creations(&self, all: Vec<&Expr>, given: &BTreeSet<usize>) -> Vec<(usize, BTreeSet<usize>)> {
        (all.into_iter())
            .map(|e| {
                let mut made = self.made_in(e, given);
                made.retain(|f| self.is_open(*f));
                (place_of(e), made)
            })
            .filter(|(_, made)| !made.is_empty())
            .collect()
    }

    /// These, where those of `proved` that say that something is not proved are open: what
    /// they say of that is not reported yet.
    pub(super) fn with_open<'o>(
        &self,
        proved: impl Iterator<Item = (usize, &'o mut Outcome)>,
    ) -> Self {
        let mut open = self.open.clone();
        for (function, outcome) in proved {
            let all = std::mem::take(&mut outcome.diagnostics);
            let (asked, other): (Vec<_>, Vec<_>) =
                all.into_iter().partition(|d| reported_key(d).is_some());
            outcome.diagnostics = other;
            match asked.is_empty() {
                true => open.remove(&function),
                false => open.insert(function, asked),
            };
        }
        Lambdas {
            open,
            ..self.clone()
        }
    }

    /// These, of the same program with the same functions, which is at another place in
    /// memory.
    pub(super) fn moved_to(&self, program: &Program) -> Self {
        Lambdas {
            open: self.open.clone(),
            ..Self::of(program)
        }
    }

    /// Whether all of them are proved for whatever they may be given.
    pub(super) fn all_proved(&self) -> bool {
        self.open.is_empty()
    }

    /// Those of `constants` that give or keep one that has to be proved there.
    pub(super) fn written_by(&self, program: &Program, constants: &[usize]) -> BTreeSet<usize> {
        let writes = |k: &usize| {
            let all = all_of_function(&program.functions[*k]);
            !self.creations(all, &self.given[*k]).is_empty()
        };
        constants.iter().copied().filter(writes).collect()
    }

    /// `open`, with those of these that are written in them.
    pub(super) fn with_written(
        &self,
        program: &Program,
        mut open: BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let mut left: Vec<usize> = open.iter().copied().collect();
        while let Some(k) = left.pop() {
            let all = all_of_function(&program.functions[k]);
            let written = self.creations(all, &self.given[k]);
            let written = written.into_iter().flat_map(|(_, made)| made);
            left.extend(written.filter(|f| open.insert(*f)));
        }
        open
    }

    /// Those that nothing in `program` gives or keeps in a way that is known here: there
    /// is none.
    pub(super) fn written_nowhere(&self, program: &Program) -> BTreeSet<usize> {
        let mut left: BTreeSet<usize> = self.open.keys().copied().collect();
        for (_, all, which) in bodies_of(program) {
            let given = which.map_or(&NOTHING, |k| &self.given[k]);
            for (_, made) in self.creations(all, given) {
                left.retain(|f| !made.contains(f));
            }
        }
        left
    }

    /// Leaves in `outcomes` only those to prove again that go by a lambda of which something
    /// else is proved than `before`, when they were proved. The others stay as they are, and
    /// say of what is not asked there what is now reported of it.
    pub(super) fn keep_same(
        &self,
        before: &Lambdas,
        program: &Program,
        outcomes: &mut [Vec<Outcome>],
    ) {
        let keys = |lambdas: &Lambdas, f: usize| -> Vec<Key> {
            lambdas.reported([f]).filter_map(reported_key).collect()
        };
        let same = |f: &usize| {
            let (now, was) = (keys(self, *f), keys(before, *f));
            now.iter().all(|key| was.contains(key)) && was.iter().all(|key| now.contains(key))
        };
        for outcome in outcomes.iter_mut().flatten() {
            let goes_by = before.with_written(program, outcome.lambdas.clone());
            if !goes_by.iter().all(same) {
                continue;
            }
            outcome.lambdas.clear();
            for f in goes_by {
                let all = outcome.diagnostics.len();
                (outcome.diagnostics).retain(|d| !before.reported([f]).any(|was| was == d));
                if outcome.diagnostics.len() < all {
                    outcome.diagnostics.extend(self.reported([f]).cloned());
                }
            }
        }
    }

    fn is_open(&self, function: usize) -> bool {
        self.open.contains_key(&function)
    }

    /// What was reported of `functions`.
    pub(super) fn reported(
        &self,
        functions: impl IntoIterator<Item = usize>,
    ) -> impl Iterator<Item = &Diagnostic> {
        (functions.into_iter())
            .filter_map(|f| self.open.get(&f))
            .flatten()
    }
}

/// What was reported of one thing: its place, and the rule.
type Key = (String, Span, String, String);

fn key_of(file: &str, span: Span, rule: &Rule) -> Key {
    (file.to_string(), span, rule.name.clone(), rule.of.clone())
}

/// What an error that is reported is about; of one that says something else, `None`.
fn reported_key(d: &Diagnostic) -> Option<Key> {
    let codes = [Code::RuleBroken.id(), Code::CannotProve.id()];
    let rule = d.rule.as_ref().filter(|_| codes.contains(&d.code))?;
    let (file, span) = match &d.asked_at {
        Some((file, span)) => (file, *span),
        None => (&d.file, d.span),
    };
    Some(key_of(file, span, rule))
}

/// What a body asks of the functions that are written in it.
#[derive(Debug, Clone)]
pub(super) struct Written {
    asking: Asking,
    /// The expression that gives or keeps those that are asked, by its place.
    from: usize,
    /// The functions whose bodies are read for what they call, outermost first.
    through: Vec<usize>,
    /// The expressions for which something was asked, and those for which not all was.
    asked: HashSet<usize>,
    not_all: HashSet<usize>,
    /// Each that was asked, with what it was called with.
    calls: Vec<(usize, Vec<Sym>)>,
}

impl Written {
    fn is_asked(&self, at: usize) -> bool {
        self.asked.contains(&at) && !self.not_all.contains(&at)
    }

    /// Those that were asked of what is written in `subject`, and those that were not.
    pub(super) fn all_asked(
        &self,
        program: &Proving<'_>,
        subject: &Subject<'_>,
    ) -> BTreeSet<usize> {
        let (all, given) = of_subject(program, subject);
        let written = program.lambdas.creations(all, given);
        (written.into_iter().flat_map(|(_, made)| made))
            .chain(self.calls.iter().map(|(function, _)| *function))
            .collect()
    }

    /// What was reported of those written in `subject` that are not asked there.
    pub(super) fn left_out<'l>(
        &'l self,
        program: &'l Proving<'_>,
        subject: &Subject<'l>,
    ) -> impl Iterator<Item = Diagnostic> + 'l {
        let lambdas = &program.lambdas;
        let (all, given) = of_subject(program, subject);
        let left: BTreeSet<usize> = (lambdas.creations(all, given).into_iter())
            .filter(|(at, _)| !self.is_asked(*at))
            .flat_map(|(_, made)| made)
            .collect();
        lambdas.reported(left).cloned()
    }
}

/// Every expression of `subject`, and what it is given.
fn of_subject<'p>(
    program: &'p Proving<'_>,
    subject: &Subject<'p>,
) -> (Vec<&'p Expr>, &'p BTreeSet<usize>) {
    let mut all = Vec::new();
    let function = match subject.body {
        Body::Expr(e) | Body::Rule(e) | Body::Agrees { expr: e, .. } => {
            inside_of(e, &mut all);
            return (all, &NOTHING);
        }
        Body::Function(k) => {
            return (
                all_of_function(&program.functions[k]),
                &program.lambdas.given[k],
            );
        }
        Body::Command(k) => &program.commands[k],
        Body::Action(function) => function,
    };
    (all_of_function(function), &NOTHING)
}

/// How deep the calls are that are read for what they call of what they are given.
const DEEPEST_THROUGH: usize = 12;

impl<'p> Unit<'p> {
    /// From here on what the functions written in the body of `subject` need is asked too.
    pub(super) fn asks_written(&mut self, subject: &Subject<'_>) {
        let lambdas = &self.program.lambdas;
        if lambdas.open.is_empty() {
            return;
        }
        let given = match subject.body {
            Body::Function(k) => lambdas.given[k].clone(),
            _ => BTreeSet::new(),
        };
        self.written = Some(Written {
            asking: Asking::Written(given),
            from: 0,
            through: Vec::new(),
            asked: HashSet::new(),
            not_all: HashSet::new(),
            calls: Vec::new(),
        });
    }

    /// Asks what is needed of those that `e` gives to a function or keeps, with
    /// `args`, what it gives with them, where `facts` hold.
    pub(super) fn asks_given(&mut self, e: &Expr, args: &[Sym], facts: Option<&[String]>) {
        let (Some(asks), Some(facts), None) = (&self.written, facts, &self.failing) else {
            return;
        };
        let lambdas = self.program.lambdas.clone();
        let open = |f: &usize| lambdas.is_open(*f);
        let (to, written): (BTreeSet<usize>, bool) = match &asks.asking {
            Asking::Written(around) => {
                let made = lambdas.made_in(e, around);
                (made.into_iter().filter(open).collect(), true)
            }
            Asking::Given(to) => (lambdas.used_in(e, to), false),
        };
        if to.is_empty() {
            return;
        }
        // Nothing is asked for every position at once.
        if self.bound > 0 || !self.position.is_empty() {
            return self.not_asked();
        }
        let asks = self.written.as_mut().expect("it asks");
        asks.asked.insert(place_of(e));
        if written {
            asks.from = place_of(e);
        }
        match e {
            Expr::Call { function, .. } => self.ask_through(*function, args.to_vec(), &to, facts),
            Expr::Case { of, .. } => {
                let kept = lambdas.kept_in(of).expect("one that is kept");
                self.ask_any(kept, args.to_vec(), &to, facts);
            }
            _ => unreachable!("neither given nor kept"),
        }
    }

    /// Whether a body is read for what it calls.
    pub(super) fn reads_calls(&self) -> bool {
        (self.written.as_ref()).is_some_and(|w| matches!(w.asking, Asking::Given(_)))
    }

    /// What is asked of the body itself is proved elsewhere.
    pub(super) fn leave_own_out(&mut self) {
        for obligation in &mut self.obligations {
            obligation.aside |= obligation.site < ELSEWHERE;
        }
    }

    /// What the expression that is asked about needs is not all asked.
    fn not_asked(&mut self) {
        let asks = self.written.as_mut().expect("it asks");
        asks.not_all.insert(asks.from);
    }

    /// Asks `to` of a call of `function`, one of them or one that is given them.
    fn ask_through(
        &mut self,
        function: usize,
        args: Vec<Sym>,
        to: &BTreeSet<usize>,
        facts: &[String],
    ) {
        if to.contains(&function) {
            self.ask_body(function, args.clone(), facts);
        }
        let rest: BTreeSet<usize> = to.iter().copied().filter(|f| *f != function).collect();
        if rest.is_empty() {
            return;
        }
        let asks = self.written.as_ref().expect("it asks");
        if asks.through.len() >= DEEPEST_THROUGH {
            return self.not_asked();
        }
        if !asks.through.contains(&function) {
            return self.read_calls_of(function, args, rest, facts);
        }
        // It calls itself: what it is given is called with something of its types, which no
        // run may have.
        let approximate = std::mem::replace(&mut self.approximate, true);
        let given = self.function(function).refined.given.clone();
        for (one, places) in given {
            let mut of_it = self.program.lambdas.given[one].clone();
            of_it.insert(one);
            let of_it: BTreeSet<usize> = of_it.intersection(&rest).copied().collect();
            if !of_it.is_empty() {
                let held = places.iter().map(|p| args[*p].clone()).collect();
                self.ask_any(one, held, &of_it, facts);
            }
        }
        self.approximate = approximate;
    }

    /// Asks `to` of calls of `function` with anything of its types, where it has `held` of
    /// the place it was written in.
    fn ask_any(&mut self, function: usize, held: Vec<Sym>, to: &BTreeSet<usize>, facts: &[String]) {
        let callee = self.function(function);
        let names = callee.params.len() - held.len();
        // There may be no value of its types: what is said of these is so only where it is
        // called, of which nothing else knows.
        self.fresh += 1;
        let called = self.constant(&format!("called {}", self.fresh), "Bool", None);
        self.guards.push(called.clone());
        let facts = &[facts, &[called]].concat();
        let mut args: Vec<Sym> = Vec::new();
        for (param, ty) in callee.params.iter().zip(&callee.refined.params).take(names) {
            self.fresh += 1;
            let name = format!("{} {}", param.name, self.fresh);
            // An example says it where it is asked about ([`Inside::shown`]).
            let any = self.any(ty, &name, false);
            self.known_valid(ty, &any);
            args.push(any);
        }
        args.extend(held);
        self.ask_through(function, args, to, facts);
        self.guards.pop();
    }

    /// Reads the body of `function` as it is when it is proved, for where it calls `to` and
    /// with what. What it needs itself is proved of it, and not asked again.
    fn read_calls_of(
        &mut self,
        function: usize,
        args: Vec<Sym>,
        to: BTreeSet<usize>,
        facts: &[String],
    ) {
        let uses: Vec<usize> = (all_of_function(&self.program.functions[function]).into_iter())
            .filter(|e| !self.program.lambdas.used_in(e, &to).is_empty())
            .map(place_of)
            .collect();
        let asks = self.written.as_mut().expect("it asks");
        asks.through.push(function);
        let asking = std::mem::replace(&mut asks.asking, Asking::Given(to));
        let asked = std::mem::take(&mut asks.asked);
        let first = self.obligations.len();
        self.read_apart(function, args, facts);
        let asks = self.written.as_mut().expect("it asks");
        asks.asking = asking;
        let here = std::mem::replace(&mut asks.asked, asked);
        asks.through.pop();
        // A place that was not read where something is asked is one that says nothing.
        if !uses.iter().all(|at| here.contains(at)) {
            self.not_asked();
        }
        for obligation in &mut self.obligations[first..] {
            if obligation.site < ELSEWHERE {
                obligation.site += self.program.lambdas.first[function];
                obligation.aside = true;
            }
        }
    }

    /// Asks what the body of `function`, one that is not proved for everything, needs when
    /// it is called with `args`.
    fn ask_body(&mut self, function: usize, args: Vec<Sym>, facts: &[String]) {
        let lambdas = self.program.lambdas.clone();
        let given = lambdas.given[function].clone();
        let asks = self.written.as_mut().expect("it asks");
        let from = asks.from;
        let asking = std::mem::replace(&mut asks.asking, Asking::Written(given));
        let through = std::mem::take(&mut asks.through);
        let asked = std::mem::take(&mut asks.asked);
        let call = asks.calls.len();
        asks.calls.push((function, args.clone()));
        let first = self.obligations.len();
        self.read_apart(function, args, facts);
        let asks = self.written.as_mut().expect("it asks");
        // One written in it is part of it.
        let inner = all_of_function(&self.program.functions[function]);
        let inner = lambdas.creations(inner, &lambdas.given[function]);
        let inner = inner.iter().all(|(at, _)| asks.is_asked(*at));
        asks.asked = asked;
        asks.from = from;
        asks.asking = asking;
        asks.through = through;
        if !inner {
            self.not_asked();
        }
        let open: Vec<Key> = (lambdas.reported([function]))
            .filter_map(reported_key)
            .collect();
        // Where one is given by its name, that is the place.
        let name = lambdas.named.get(&(from, function)).copied();
        for obligation in &mut self.obligations[first..] {
            if obligation.site < ELSEWHERE {
                obligation.site += lambdas.first[function];
                obligation.called_with = Some(call);
            }
            if obligation.aside {
                continue;
            }
            let (file, span) = elsewhere(self.program, obligation.site).expect("elsewhere");
            let rule = rule_of(&obligation.goal);
            obligation.aside = !rule.is_some_and(|rule| open.contains(&key_of(file, span, &rule)));
            if let Some(name) = name {
                obligation.site = NAMED + name;
            }
        }
    }

    /// Reads `function`, which is not the one that is proved, as that is read: what it
    /// requires, its body, and what it promises.
    fn read_apart(&mut self, function: usize, args: Vec<Sym>, facts: &[String]) {
        let callee = self.function(function);
        let mut env = Env {
            params: args.clone(),
            lets: vec![None; callee.let_types.len()],
            function: Some(callee),
            runs: false,
        };
        let before = (self.approximate, self.loose);
        let refine_sites = std::mem::replace(&mut self.refine_sites, &callee.refined.sites);
        let tries = std::mem::take(&mut self.tries);
        let changes_owner = std::mem::take(&mut self.changes_owner);
        let keeping = self.keeping.take();
        let (passed, self_calls) = (self.passed.len(), self.self_calls.len());
        // An error in the lambda says nothing of how the rules are read that call it.
        let in_rules = self.in_rules.len();
        self.stack.push(Entered { function, args });
        let mut known = facts.to_vec();
        for requires in &callee.requires {
            known.push(self.rule(&env, &requires.expr, Some(facts)));
        }
        self.alone(|unit| {
            if let Some(returned) = unit.block(&mut env, &callee.body, Some(&known)) {
                unit.promises(&env, returned, &known, false);
            }
        });
        self.stack.pop();
        self.in_rules.truncate(in_rules);
        self.passed.truncate(passed);
        self.self_calls.truncate(self_calls);
        self.keeping = keeping;
        self.changes_owner = changes_owner;
        self.tries = tries;
        self.refine_sites = refine_sites;
        (self.approximate, self.loose) = before;
    }
}

/// A function that is written in the body, called in an example that breaks what it needs.
pub(super) struct Inside {
    function: usize,
    /// Whether it stands for one that is given by its name: that is what is written.
    named: bool,
    given: Vec<Given>,
}

impl Unit<'_> {
    /// What `obligation`, where it is one of a function written in the body, is asked of, in
    /// the example `model` that breaks `script`.
    pub(super) fn inside(
        &self,
        obligation: &Obligation,
        (script, model): (&str, &str),
    ) -> Option<Inside> {
        let (function, args) = &self.written.as_ref()?.calls[obligation.called_with?];
        let types = &self.function(*function).refined.params;
        Some(Inside {
            function: *function,
            named: obligation.site >= NAMED,
            given: self.values((script, model), types, args),
        })
    }
}

impl Inside {
    /// This, where the place that breaks the rule is written in the function.
    pub(super) fn is_written(&self) -> bool {
        !self.named
    }

    /// What its parameters are called where they are written.
    fn names<'p>(&self, program: &'p Program) -> &'p [entia_check::core::Field] {
        let function = &program.functions[self.function];
        let mut all = Vec::new();
        if self.named {
            all_of_body(&function.body, &mut all);
        }
        let called = all.into_iter().find_map(|e| match e {
            Expr::Call { function, .. } => Some(&program.functions[*function]),
            _ => None,
        });
        &called.unwrap_or(function).params
    }

    /// [`Subject::pointed`], in that function.
    pub(super) fn pointed(
        &self,
        program: &Proving<'_>,
        mut asked: Asked<'_>,
        diagnostic: Diagnostic,
        steps: &mut usize,
    ) -> Diagnostic {
        asked.site -= program.lambdas.first[self.function];
        let body = decided::Body::Function(&program.functions[self.function]);
        decided::pointed(program, body, &self.given, asked, diagnostic, steps)
    }

    /// Adds to `values`, an example, what the function is called with and what it reads, where
    /// the example does not show it.
    pub(super) fn shown(&self, program: &Program, values: &mut Vec<ExampleValue>) {
        let function = &program.functions[self.function];
        let mut more = Vec::new();
        for ((param, ty), given) in
            (self.names(program).iter().zip(&function.refined.params)).zip(&self.given)
        {
            written_as(program, &param.name, ty, given, &mut more);
        }
        more.retain(|v| !values.iter().any(|shown| shown.name == v.name));
        // What the lambda is called with says most: it comes first.
        more.truncate(MOST_SHOWN);
        values.splice(0..0, more);
        values.truncate(MOST_SHOWN);
    }
}

/// The parts of `given`, of type `ty`, as an example says them of `name`.
fn written_as(program: &Program, name: &str, ty: &Ty, given: &Given, out: &mut Vec<ExampleValue>) {
    let mut add = |name: String, value: String| out.push(ExampleValue { name, value });
    match (ty, given) {
        (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => {
            written_as(program, name, base, given, out);
        }
        (_, Given::Bool(yes)) => add(name.to_string(), yes.to_string()),
        (_, Given::Int(number)) => add(name.to_string(), number.to_string()),
        (_, Given::Dec(digits)) => add(name.to_string(), digits.clone()),
        (_, Given::Text(text)) => add(name.to_string(), format!("{text:?}")),
        (_, Given::List(items)) => add(format!("count({name})"), items.len().to_string()),
        (Ty::Option(of), Given::Some(held)) => written_as(program, name, of, held, out),
        (Ty::ValueRef(value), Given::Record(parts)) => {
            let Some(value) = program.values.iter().find(|v| v.name == *value) else {
                return;
            };
            for (field, part) in value.fields.iter().zip(parts) {
                let name = format!("{name}.{}", field.name);
                written_as(program, &name, &field.ty, part, out);
            }
        }
        _ => {}
    }
}

/// The file and the place of `site`, where that is not in the body that is proved.
pub(super) fn elsewhere<'p>(program: &'p Proving<'_>, site: usize) -> Option<(&'p str, Span)> {
    if let Some(name) = site.checked_sub(NAMED) {
        let (_, path, span) = &program.named_at[name];
        return Some((path, *span));
    }
    if site < ELSEWHERE {
        return None;
    }
    let first = &program.lambdas.first;
    let function = first.partition_point(|first| *first <= site) - 1;
    let of = &program.functions[function];
    Some((&of.path, of.sites[site - first[function]]))
}
