//! Rules that contradict each other (SPEC.md §7.64): the rules of one
//! declaration, with what the types they read say, that no value can keep
//! all of. Such a value can never be made, and such a function never called.
//!
//! What is asked is one proof per declaration, that nothing keeps its rules.
//! Where it is not found the rules stay as they are: whether they can be kept
//! is not known then, which is no mistake.

use super::example::{Inputs, SHORT};
use super::*;

/// One rule of the program, or of the body that is asked about.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum RuleId {
    /// Of a value or a refinement, by its place in `Program::invariants`.
    Invariant(usize),
    /// Of an entity or an aggregate, by its place among the owners, and
    /// which of its own.
    Owner(usize, usize),
    /// Which rule of the `requires` that is asked about.
    Requires(usize),
}

/// What a reading for this knows more than one for a proof.
#[derive(Clone, Default)]
pub(super) struct Rules {
    /// Those that are taken not to be written.
    pub(super) left_out: BTreeSet<RuleId>,
    /// The invariants need not hold as the body begins.
    pub(super) not_begun: bool,
    /// Those that were stated of something.
    pub(super) stated: BTreeSet<RuleId>,
    /// The promises of functions (SPEC.md §7.43) that were taken to be kept.
    pub(super) promised: Vec<Rule>,
    /// The functions given to the one that is asked about: nothing is known of
    /// them, as its rules are for whatever it is given.
    given: Vec<usize>,
}

impl Rules {
    /// Whether the rule `id` is stated; it is noted that it was.
    pub(super) fn says(&mut self, id: RuleId) -> bool {
        let says = !self.left_out.contains(&id);
        if says {
            self.stated.insert(id);
        }
        says
    }

    /// Whether `function` was given to the one that is asked about.
    pub(super) fn is_given(&self, function: usize) -> bool {
        self.given.contains(&function)
    }
}

/// What has rules.
#[derive(Clone, Copy)]
enum Of<'p> {
    Value(usize),
    Refinement(usize),
    /// An entity or an aggregate.
    Owner(usize),
    /// A function or an operator.
    Function(usize),
    /// A constructor, an action or a deletion, and of what.
    Body(&'p Function, &'p str),
}

/// How a message and a tool name a rule.
struct Named<'p> {
    rule: Rule,
    path: &'p str,
    at: Span,
}

impl Named<'_> {
    /// `` the rule `big` of `fee` ``
    fn text(&self) -> String {
        format!("{} {}", self.kind(false), self.named())
    }

    fn kind(&self, several: bool) -> &'static str {
        match (self.rule.kind, several) {
            ("invariant", false) => "the invariant",
            ("invariant", true) => "the invariants",
            (_, false) => "the rule",
            (_, true) => "the rules",
        }
    }

    fn named(&self) -> String {
        format!("`{}` of {}", self.rule.name, function_text(&self.rule.of))
    }
}

/// What one reading of a declaration says.
enum Answered<'p> {
    /// Its rules can be kept, or nobody knows.
    Fine,
    /// The types it reads have no value: that is a mistake of theirs.
    Elsewhere,
    Contradicts {
        own: Vec<Named<'p>>,
        others: Vec<Named<'p>>,
        promised: Vec<Rule>,
    },
}

/// What bodies that change an aggregate or an entity call, and what that
/// calls: it may be given one in the middle of a change, which need not keep
/// its invariants then (SPEC.md §7.13.5).
struct AmidChanges<'p> {
    functions: HashSet<usize>,
    /// Actions and deletions, by their files.
    bodies: HashSet<&'p str>,
}

impl<'p> AmidChanges<'p> {
    fn of(program: &'p Proving<'p>) -> Self {
        let mut functions: HashSet<usize> = HashSet::new();
        let mut bodies = HashSet::new();
        let mut read = Vec::new();
        for (k, function) in program.functions.iter().enumerate() {
            if function.makes().is_some() {
                read.extend(
                    owners::calls(&function.body)
                        .into_iter()
                        .filter(|c| *c != k),
                );
            }
        }
        for b in &program.bodies {
            for function in b.actions.iter().chain(&b.deletions) {
                read.extend(owners::calls(&function.body));
                bodies.extend(function.pasted.iter().map(|p| p.path.as_str()));
            }
        }
        while let Some(k) = read.pop() {
            if functions.insert(k) {
                read.extend(owners::calls(&program.functions[k].body));
            }
        }
        AmidChanges { functions, bodies }
    }

    fn has(&self, program: &Proving<'_>, of: Of<'_>) -> bool {
        match of {
            Of::Function(k) => self.functions.contains(&k),
            Of::Body(function, _) => self.has_body(program, function),
            Of::Value(_) | Of::Refinement(_) | Of::Owner(_) => false,
        }
    }

    fn has_body(&self, program: &Proving<'_>, function: &Function) -> bool {
        match function.makes() {
            Some(_) => {
                (self.functions.iter()).any(|k| std::ptr::eq(&program.functions[*k], function))
            }
            None => self.bodies.contains(function.path.as_str()),
        }
    }
}

/// What is found of all rules of a program.
#[derive(Default)]
pub struct Contradictions {
    found: Vec<Contradiction>,
}

struct Contradiction {
    diagnostic: Diagnostic,
    /// The rules that contradict each other.
    rules: Vec<Rule>,
}

impl Contradictions {
    pub fn is_empty(&self) -> bool {
        self.found.is_empty()
    }

    /// `all` with these, and without what follows from them: that one of the
    /// rules does not hold somewhere is no mistake of its own, as they never all
    /// do, nor is that an action or a deletion with such rules never runs, or one with
    /// a line that never has what it needs. What rests on a rule that is
    /// reported not to hold is no mistake either (`Diagnostic::rests_on`).
    pub fn with(self, mut all: Vec<Diagnostic>) -> Vec<Diagnostic> {
        let broken: Vec<Rule> = all.iter().filter_map(|d| d.rule.clone()).collect();
        let stands =
            |d: &Diagnostic| !(d.rests_on.iter()).any(|rule| broken.iter().any(|b| same(b, rule)));
        all.retain(stands);
        let mut found = self.found;
        found.retain(|c| stands(&c.diagnostic));
        let never: BTreeSet<String> = (all.iter())
            .filter(|d| d.code == Code::RuleBroken.id() && d.example.is_empty())
            .chain(found.iter().map(|c| &c.diagnostic))
            .map(|d| d.file.clone())
            .collect();
        all.retain(|d| {
            let is_dead = d.code == Code::DeadAction.id() && never.contains(&d.file);
            !is_dead
                && !(d.rule.as_ref()).is_some_and(|rule| {
                    (found.iter().flat_map(|c| &c.rules)).any(|r| same(r, rule))
                })
        });
        all.extend(found.into_iter().map(|c| c.diagnostic));
        all
    }
}

/// Whether `a` and `b` are one rule, whatever types it was read for.
fn same(a: &Rule, b: &Rule) -> bool {
    (a.kind, &a.name) == (b.kind, &b.name) && declared_name(&a.of) == declared_name(&b.of)
}

/// The rules of `program` that contradict each other (SPEC.md §7.64).
pub fn contradictions(program: &Program) -> Contradictions {
    let program = &*boxed::boxed(program);
    let program = &Proving::of(program);
    let mut all: Vec<Of<'_>> = (0..program.values.len()).map(Of::Value).collect();
    all.extend((0..program.refinements.len()).map(Of::Refinement));
    all.extend((0..program.entities.len() + program.aggregates.len()).map(Of::Owner));
    all.extend(
        (program.functions.iter().enumerate()).filter_map(|(k, function)| match &function.role {
            Role::Plain => Some(Of::Function(k)),
            Role::Makes(owner) => Some(Of::Body(function, owner)),
            Role::Asks { .. } | Role::Reads { .. } | Role::Tests(_) => None,
        }),
    );
    for b in &program.bodies {
        let changed = b.actions.iter().chain(&b.deletions);
        all.extend(changed.map(|function| Of::Body(function, &b.owner)));
    }
    // Of a declaration with type parameters or with functions as parameters
    // only what stands for every use of it says that nothing can keep its rules.
    all.retain(|of| {
        let name = match of {
            Of::Value(k) => &program.values[*k].name,
            Of::Function(k) => &program.functions[*k].name,
            Of::Refinement(_) | Of::Owner(_) | Of::Body(..) => return true,
        };
        !program.one_use.contains(name)
    });
    // It may be there several times, all in one file, which declares one thing.
    let mut declared: BTreeMap<&str, Vec<Of<'_>>> = BTreeMap::new();
    for of in all {
        if let Some((_, rule)) = own_rules(program, of).first() {
            declared.entry(rule.path).or_default().push(of);
        }
    }
    let uses: Vec<Of<'_>> = declared.values().flatten().copied().collect();
    let answers: Vec<_> = uses.iter().map(|_| std::sync::Mutex::new(None)).collect();
    let amid = std::sync::OnceLock::new();
    let jobs: Vec<Run<'_>> = (uses.iter().zip(&answers))
        .map(|(&of, answer)| -> Run<'_> {
            let amid = &amid;
            Box::new(move |_| {
                let amid = || (amid.get_or_init(|| AmidChanges::of(program))).has(program, of);
                *answer.lock().expect("no proof panicked") = Some(answered(program, of, &amid));
            })
        })
        .collect();
    in_parallel(&jobs.iter().collect::<Vec<_>>(), &|| {});
    drop(jobs);
    let mut answers = (answers.into_iter())
        .map(|answer| answer.into_inner().expect("no proof panicked"))
        .map(|answer| answer.expect("every proof ran"));
    let mut found = Contradictions::default();
    for uses in declared.values() {
        let mut contradicts = None;
        let mut fine = false;
        for answer in answers.by_ref().take(uses.len()) {
            match answer {
                Answered::Fine => fine = true,
                Answered::Elsewhere => {}
                Answered::Contradicts {
                    own,
                    others,
                    promised,
                } => {
                    contradicts.get_or_insert((own, others, promised));
                }
            }
        }
        if let (Some((own, others, promised)), false) = (contradicts, fine) {
            let mut diagnostic = diagnostic(uses[0], &own, &others);
            diagnostic.rests_on = promised;
            found.found.push(Contradiction {
                diagnostic,
                rules: own.into_iter().map(|named| named.rule).collect(),
            });
        }
    }
    found
}

fn diagnostic(of: Of<'_>, own: &[Named<'_>], others: &[Named<'_>]) -> Diagnostic {
    let last = own.last().expect("a rule of its own");
    let so = match of {
        Of::Value(_) | Of::Refinement(_) | Of::Owner(_) => {
            format!("there can be no {}", function_text(&last.rule.of))
        }
        Of::Function(_) | Of::Body(..) => {
            format!("{} can never be called", function_text(&last.rule.of))
        }
    };
    let listed = |all: Vec<String>| match all.as_slice() {
        [rest @ .., last] if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => all.concat(),
    };
    let own_text = match own {
        [one] => one.text(),
        [before @ .., last] => {
            let mut names: Vec<String> = (before.iter())
                .map(|named| format!("`{}`", named.rule.name))
                .collect();
            names.push(last.named());
            format!("{} {}", last.kind(true), listed(names))
        }
        [] => unreachable!("a rule of its own"),
    };
    let never = match (own.len(), others.is_empty()) {
        (1, true) => "can never be true".to_string(),
        (_, true) => "can never all be true".to_string(),
        (_, false) => format!(
            "can never be true together with {}",
            listed(others.iter().map(Named::text).collect())
        ),
    };
    let message = format!("{own_text} {never}, so {so}");
    let mut diagnostic = Diagnostic::new(Code::RulesContradict, last.path, last.at, message);
    for named in own[..own.len() - 1].iter().chain(others) {
        diagnostic = diagnostic.with_related(named.path, named.at, named.text());
    }
    diagnostic.with_rule(last.rule.clone(), Vec::new())
}

/// The rules `of` states itself, in the order they are written.
fn own_rules<'p>(program: &'p Proving<'p>, of: Of<'p>) -> Vec<(RuleId, Named<'p>)> {
    let ids: Vec<RuleId> = match of {
        Of::Value(_) | Of::Refinement(_) => (program.invariants.iter().enumerate())
            .filter(|(_, i)| !i.from_side && is_of(i, of))
            .map(|(k, _)| RuleId::Invariant(k))
            .collect(),
        Of::Owner(owner) => (0..Owner::of(program, owner).rules().len())
            .map(|k| RuleId::Owner(owner, k))
            .collect(),
        Of::Function(_) | Of::Body(..) => {
            return (required(program, of).into_iter().enumerate())
                .map(|(k, (_, named))| (RuleId::Requires(k), named))
                .collect();
        }
    };
    (ids.into_iter())
        .map(|id| (id, named(program, id)))
        .collect()
}

/// Whether the invariant `i` is one of `of`, a value or a refinement.
fn is_of(i: &Invariant, of: Of<'_>) -> bool {
    match of {
        Of::Value(k) => !i.refinement && i.value == k,
        Of::Refinement(k) => i.refinement && i.value == k,
        _ => false,
    }
}

fn named<'p>(program: &'p Proving<'p>, id: RuleId) -> Named<'p> {
    let invariant = |name: &str, of: &str| Rule {
        kind: "invariant",
        name: name.to_string(),
        of: declared_name(of).to_string(),
    };
    match id {
        RuleId::Invariant(k) => {
            let i = &program.invariants[k];
            let of = match i.refinement {
                true => &program.refinements[i.value].name,
                false => &program.values[i.value].name,
            };
            Named {
                rule: invariant(&i.name, of),
                path: &i.path,
                at: i.at,
            }
        }
        RuleId::Owner(owner, k) => {
            let owner = Owner::of(program, owner);
            let rule = &owner.rules()[k];
            Named {
                rule: invariant(&rule.name, owner.name),
                path: &rule.path,
                at: rule.at,
            }
        }
        RuleId::Requires(_) => unreachable!("only of what is asked about"),
    }
}

/// The rules of the `requires` of `of`, a function or a body.
fn required<'p>(program: &'p Proving<'p>, of: Of<'p>) -> Vec<(&'p Expr, Named<'p>)> {
    let named = |function: &'p Function, of: String, name: &str, at: Span| Named {
        rule: Rule {
            kind: "requires",
            name: name.to_string(),
            of,
        },
        path: &function.path,
        at,
    };
    match of {
        Of::Function(k) => {
            let function = &program.functions[k];
            let of = declared_name(&function.name);
            (function.requires.iter())
                .filter_map(|r| Some((&r.expr, named(function, of.to_string(), &r.name, r.at?))))
                .collect()
        }
        Of::Body(function, owner) => (function.body.iter())
            .filter_map(|s| {
                let (cond, need) = own_rule(s)?;
                let Needed::Rule(name) = &need.what else {
                    return None;
                };
                let of = match function.makes() {
                    Some(_) => function.name.clone(),
                    None => format!("{owner}.{}", function.name),
                };
                let at = function.sites[need.site];
                Some((cond, named(function, of, name, at)))
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The rule of the `requires` of a body itself that `s` is: the first things
/// it asks (SPEC.md §7.15.1).
pub(super) fn own_rule(s: &FnStmt) -> Option<(&Expr, &Need)> {
    match s {
        FnStmt::Check { cond, need }
            if matches!(need.what, Needed::Rule(_))
                && need.of.is_none()
                && need.within.is_none() =>
        {
            Some((cond, need))
        }
        _ => None,
    }
}

/// What the rules of `of` say. `amid`: whether it may be given what is in the
/// middle of a change.
fn answered<'p>(program: &'p Proving<'p>, of: Of<'p>, amid: &dyn Fn() -> bool) -> Answered<'p> {
    let own = own_rules(program, of);
    let mut left_out = BTreeSet::new();
    let Some(mut found) = contradict(program, of, &left_out) else {
        return Answered::Fine;
    };
    let kept = |id: &RuleId| matches!(id, RuleId::Owner(..));
    if found.stated.iter().any(kept) && amid() {
        left_out.extend(found.stated.iter().copied().filter(kept));
        found = match contradict(program, of, &left_out) {
            Some(found) => found,
            None => return Answered::Fine,
        };
    }
    let ids: BTreeSet<RuleId> = own.iter().map(|(id, _)| *id).collect();
    if contradict(program, of, &left_out.union(&ids).copied().collect()).is_some() {
        return Answered::Elsewhere;
    }
    // Those that are left are needed for it, each of them: those of its types
    // are left out first, so that no more of them are named than need be.
    let others: BTreeSet<RuleId> = found.stated.difference(&ids).copied().collect();
    let each = |set: &BTreeSet<RuleId>| -> Vec<BTreeSet<RuleId>> {
        set.iter().map(|id| BTreeSet::from([*id])).collect()
    };
    for some in ([others.clone()].into_iter())
        .chain(each(&others))
        .chain(each(&ids))
    {
        let more: BTreeSet<RuleId> = left_out.union(&some).copied().collect();
        if more.len() > left_out.len()
            && let Some(rest) = contradict(program, of, &more)
        {
            (left_out, found) = (more, rest);
        }
    }
    let needed = |id: &RuleId| !left_out.contains(id);
    Answered::Contradicts {
        own: (own.into_iter())
            .filter_map(|(id, named)| needed(&id).then_some(named))
            .collect(),
        others: (others.iter().filter(|id| needed(id)))
            .map(|id| named(program, *id))
            .collect(),
        promised: found.promised,
    }
}

/// The rules and promises that were stated, where it is proved that nothing keeps those of
/// `of` and of what it reads, without those `left_out`.
///
/// A small value that keeps them is looked for first: most rules have one, and
/// where they do the proof that nothing keeps them is not found but by running out of
/// steps.
fn contradict(program: &Proving<'_>, of: Of<'_>, left_out: &BTreeSet<RuleId>) -> Option<Rules> {
    let whole;
    let subject = match of {
        Of::Value(_) | Of::Refinement(_) => {
            let first = program.invariants.iter().find(|i| is_of(i, of));
            invariant_subject(program, first.expect("a rule"))
        }
        Of::Owner(owner) => {
            let rule = Owner::of(program, owner).rules().first().expect("a rule");
            whole = owner_type(program, owner);
            rule_subject(rule, &whole)
        }
        Of::Function(k) => function_subject(program, k, false),
        Of::Body(function, _) => action_subject(function),
    };
    let rules = Rules {
        left_out: left_out.clone(),
        given: match of {
            Of::Function(k) => given_to(program, &program.functions[k]),
            _ => Vec::new(),
        },
        ..Rules::default()
    };
    let settled = Settled::default();
    let exprs: Vec<(RuleId, &Expr)> = match of {
        Of::Value(_) | Of::Refinement(_) => (program.invariants.iter().enumerate())
            .filter(|(_, i)| is_of(i, of))
            .map(|(k, i)| (RuleId::Invariant(k), &i.expr))
            .collect(),
        Of::Owner(owner) => (Owner::of(program, owner).rules().iter().enumerate())
            .map(|(k, rule)| (RuleId::Owner(owner, k), &rule.expr))
            .collect(),
        Of::Function(_) | Of::Body(..) => (required(program, of).iter().enumerate())
            .map(|(k, (expr, _))| (RuleId::Requires(k), *expr))
            .collect(),
    };
    let nothing = Obligation {
        site: 0,
        goal: Goal::Ends(0),
        path: Vec::new(),
        term: "false".to_string(),
        approximate: true,
        aside: false,
        called_with: None,
    };
    let read = |inputs| {
        let (rules, texts) = (rules.clone(), BTreeMap::new());
        let read = Constants::Read;
        let begun = begun_given(rules, read, program, &subject, &settled, inputs, texts);
        let (unit, assumed) = kept_by(of, &exprs, begun);
        let script = unit.script(usize::MAX, &assumed, &nothing);
        (unit, script)
    };
    let given = read(Inputs::Asked(Vec::new())).0.inputs;
    let mut asked = BTreeSet::new();
    for n in SHORT {
        let (unit, script) = read(given.counted(n));
        // Rules that read no list say the same for every length.
        if asked.contains(&script) {
            break;
        }
        if unit.is_kept(&script) {
            return None;
        }
        asked.insert(script);
    }
    let (unit, script) = read(Inputs::Any);
    let proved = match solve_lemma(&script, &unit.sums) {
        Answer::Proved(..) => true,
        // What is known of sums is told apart from the rest only there.
        _ if !unit.sums.prefixes.is_empty() => {
            matches!(
                solve_for(&script, &unit.sums, Want::Quick),
                Answer::Proved(..)
            )
        }
        _ => false,
    };
    proved.then_some(unit.rules)
}

/// What is known where the rules `exprs` of `of` hold, of what was `begun` with.
fn kept_by<'p>(
    of: Of<'p>,
    exprs: &[(RuleId, &'p Expr)],
    (mut unit, mut env, mut assumed): (Unit<'p>, Env<'p>, Vec<String>),
) -> (Unit<'p>, Vec<String>) {
    // What a body changes is in a `let`, and what its rules read may be.
    let mut before = match of {
        Of::Body(function, _) => function.body.as_slice(),
        _ => &[],
    };
    for &(id, expr) in exprs {
        while let Some((s, rest)) = before.split_first() {
            before = rest;
            match s {
                FnStmt::Let { slot, value } => {
                    env.lets[*slot] = Some(unit.eval(&env, value, None));
                }
                _ if own_rule(s).is_some() => break,
                _ => {}
            }
        }
        if unit.rules.says(id) {
            assumed.push(unit.boolean(&env, expr, None));
        }
    }
    env.params.iter().for_each(|p| in_ranges(p, &mut assumed));
    (unit, assumed)
}

/// A line of a body that never does what it says: what it needs is false on
/// every run that comes to it.
pub(super) struct Never {
    pub(super) diagnostic: Diagnostic,
    /// All that the line needs that was not proved, by its `need_id`.
    pub(super) needs: Vec<usize>,
    /// The place among the obligations of the need that is reported.
    at: usize,
    /// The invariants that hold after the calls before it.
    kept: Vec<Rule>,
}

/// What is asked where a line of a body is reached, in the order it is asked.
#[derive(Default)]
struct Reached {
    /// What is known where it is reached.
    path: Vec<String>,
    /// The needs, by their places among the obligations.
    needs: Vec<usize>,
}

/// A line that needs something: a need of the body itself, by its `need_id`, or a
/// call of an action or a deletion, by its place among `Function::pasted`, with
/// all that what it calls needs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Line {
    Need(usize),
    Call(usize),
}

/// The lines of a body that never have what they need, whoever calls it: by
/// what the body itself says before them (SPEC.md §7.64.6). `open`: the needs
/// that did not follow there. The lines from the obligation `reported` on rest on
/// one that is an error of its own, so nothing is said of them.
pub(super) fn never_given(
    program: &Proving<'_>,
    subject: &Subject<'_>,
    settled: &Settled,
    open: &BTreeSet<usize>,
    reported: usize,
) -> Vec<Never> {
    let Body::Action(function) = subject.body else {
        return Vec::new();
    };
    if open.is_empty() {
        return Vec::new();
    }
    let (mut never, stated) = false_lines(program, subject, settled, open, None);
    never.retain(|_, line| line.at < reported);
    if never.is_empty() {
        return Vec::new();
    }
    let left_out: BTreeSet<RuleId> = (stated.into_iter())
        .filter(|id| matches!(id, RuleId::Owner(..)))
        .collect();
    let amid = AmidChanges::of(program).has_body(program, function);
    // Those that are so whatever is known of the invariants, or where the body
    // may be called in the middle of a change, whether they hold there or not.
    let only = Only {
        lines: never.keys().copied().collect(),
        kept: left_out.iter().map(|id| named(program, *id).rule).collect(),
        left_out,
        without_kept: !amid,
    };
    let still = false_lines(program, subject, settled, open, Some(&only)).0;
    if amid {
        return still.into_values().collect();
    }
    for (line, never) in &mut never {
        if !still.contains_key(line) {
            (never.diagnostic.rests_on).extend(only.kept.iter().cloned().chain(never.kept.clone()));
        }
    }
    never.into_values().collect()
}

/// What to ask again, with less known.
struct Only {
    lines: BTreeSet<Line>,
    /// The invariants that are taken not to be written, and how reports
    /// name them.
    left_out: BTreeSet<RuleId>,
    kept: Vec<Rule>,
    /// Also nothing of what holds after a call because they do.
    without_kept: bool,
}

/// The lines of `never_given`, and the rules that were stated to find them.
fn false_lines(
    program: &Proving<'_>,
    subject: &Subject<'_>,
    settled: &Settled,
    open: &BTreeSet<usize>,
    only: Option<&Only>,
) -> (BTreeMap<Line, Never>, BTreeSet<RuleId>) {
    let rules = Rules {
        left_out: only.map_or(BTreeSet::new(), |only| only.left_out.clone()),
        not_begun: only.is_some(),
        ..Rules::default()
    };
    let (mut unit, mut env, assumed) = begun_with(rules, program, subject, settled);
    let assumed = unit.requires(&env, subject, assumed);
    unit.unkept = only.is_some_and(|only| only.without_kept);
    unit.body(&mut env, subject);
    if let (false, Some(span)) = (unit.compares_none(), subject.sites.first()) {
        unit.settle_merges(&|from| assumed.at(from), subject.path, *span);
    }
    let asked = reached(&unit, subject, settled);
    let types: Vec<Ty> = subject.params.iter().map(|(_, ty)| (*ty).clone()).collect();
    let mut steps = decided::STEPS;
    let mut never = BTreeMap::new();
    for (line, all) in asked {
        let ids: Vec<usize> = (all.iter().flat_map(|r| &r.needs))
            .filter_map(|&index| tried(&unit.obligations[index]).map(|(id, _)| id))
            .filter(|id| open.contains(id))
            .collect();
        if ids.is_empty() || only.is_some_and(|only| !only.lines.contains(&line)) {
            continue;
        }
        // The first need that is false after those before it, each time the
        // line is reached.
        let first: Option<Vec<(&Reached, usize)>> = (all.iter())
            .map(|r| {
                let is_false = |n: &usize| cannot_be(&unit, &assumed, &r.path, &r.needs[..=*n]);
                let last = r.needs.len().checked_sub(1).filter(is_false)?;
                (0..=last).find(is_false).map(|n| (r, n))
            })
            .collect();
        if let Some(&(reached, n)) = first.as_ref().and_then(|first| first.first()) {
            let index = reached.needs[n];
            let obligation = &unit.obligations[index];
            let (_, need) = tried(obligation).expect("a need");
            let mut diagnostic = never_true(subject, obligation.site, need);
            // A run that comes to it breaks it.
            let before = with_needs(&unit, assumed.at(index), &reached.needs[..n]);
            let script = unit.comes_there(index, &before, &reached.path);
            let given = unit.values((&script, ""), &types, &env.params);
            let asked = Asked {
                site: obligation.site,
                of_call: subject.called(obligation.site).is_some(),
                rule: &need.rule,
                kept: None,
            };
            diagnostic = subject.pointed(program, &given, asked, diagnostic, &mut steps);
            diagnostic.rests_on = unit.rules.promised.clone();
            let kept = (unit.obligations[..index].iter()).filter_map(|o| match &o.goal {
                Goal::Needs(need) if need.tried.is_none() => Some(need.rule.clone()),
                _ => None,
            });
            never.insert(
                line,
                Never {
                    diagnostic,
                    needs: ids,
                    at: index,
                    kept: kept.collect(),
                },
            );
        }
    }
    (never, unit.rules.stated)
}

/// The need that `obligation` asks in the body it is written in.
fn tried(obligation: &Obligation) -> Option<(usize, &Needs)> {
    match &obligation.goal {
        Goal::Needs(need) => need.tried.map(|id| (id, need)),
        _ => None,
    }
}

/// What each line of the body of `subject` needs, each time it is reached.
/// What a called action never has is reported there (`never_there`), and is
/// not one of them.
fn reached(
    unit: &Unit<'_>,
    subject: &Subject<'_>,
    settled: &Settled,
) -> BTreeMap<Line, Vec<Reached>> {
    let Body::Action(function) = subject.body else {
        return BTreeMap::new();
    };
    let mut all: BTreeMap<Line, Vec<Reached>> = BTreeMap::new();
    for (index, obligation) in unit.obligations.iter().enumerate() {
        if let Goal::Begins(call) = &obligation.goal {
            let called = function.pasted.iter().rposition(|p| p.call == Some(*call));
            // One that is called by another one is part of the call around it.
            if let Some(k) = called
                && function.pasted[k].via.len() == 1
            {
                all.entry(Line::Call(k)).or_default().push(Reached {
                    path: obligation.path.clone(),
                    needs: Vec::new(),
                });
            }
            continue;
        }
        let Some((id, _)) = tried(obligation) else {
            continue;
        };
        if never_there(function, id, settled) {
            continue;
        }
        // An inner one ends before the one around it does.
        let around = (function.pasted.iter()).rposition(|p| p.sites.contains(&obligation.site));
        let times = all
            .entry(around.map_or(Line::Need(id), Line::Call))
            .or_default();
        let again = times.last().is_none_or(|last| {
            (last.needs.iter())
                .any(|&n| tried(&unit.obligations[n]).is_some_and(|(other, _)| other == id))
        });
        if again {
            times.push(Reached {
                path: obligation.path.clone(),
                needs: Vec::new(),
            });
        }
        times.last_mut().expect("one").needs.push(index);
    }
    all
}

/// Whether it is proved that `needs`, by their places among the obligations of
/// `unit`, are not all true where `path` is.
fn cannot_be(unit: &Unit<'_>, assumed: &Assumed, path: &[String], needs: &[usize]) -> bool {
    let last = *needs.last().expect("a need");
    let facts = with_needs(unit, assumed.at(last), needs);
    let script = unit.comes_there(last, &facts, path);
    matches!(solve_lemma(&script, &unit.sums), Answer::Proved(..))
}

/// `assumed`, and that `needs` are true.
fn with_needs(unit: &Unit<'_>, assumed: &[String], needs: &[usize]) -> Vec<String> {
    let mut facts = assumed.to_vec();
    facts.extend(needs.iter().map(|&n| {
        let Obligation { path, term, .. } = &unit.obligations[n];
        known_where(path, term)
    }));
    facts
}

/// The report of `need`, false on every run that comes to `site`.
fn never_true(subject: &Subject<'_>, site: usize, need: &Needs) -> Diagnostic {
    let (file, span) = (subject.file(site), subject.sites[site]);
    let message = format!("{} {} here", need.what, need.never);
    let diagnostic = match subject.called(site) {
        // What an action it calls needs is needed where it is called.
        Some((_, (path, at))) => Diagnostic::new(Code::RuleBroken, path, *at, message)
            .with_related(file, span, need.written.2),
        None => Diagnostic::new(Code::RuleBroken, file, span, message),
    };
    diagnostic.with_rule(need.rule.clone(), Vec::new())
}

/// The functions that `function`, a use of one that takes functions, was made
/// for: they are named after it (`twice<Int>(half)`, SPEC.md §7.39.5).
fn given_to(program: &Proving<'_>, function: &Function) -> Vec<usize> {
    let mut depth = 0;
    let mut start = None;
    let mut names = Vec::new();
    for (at, c) in function.name.char_indices() {
        match c {
            '(' if depth == 0 && start.is_none() => start = Some(at + 1),
            ')' | ',' if depth == 0 => {
                if let Some(from) = start {
                    names.push(function.name[from..at].trim());
                    start = Some(at + 1);
                }
            }
            '(' | '<' => depth += 1,
            ')' | '>' => depth -= 1,
            _ => {}
        }
    }
    (program.functions.iter().enumerate())
        .filter(|(_, f)| names.contains(&f.name.as_str()))
        .map(|(k, _)| k)
        .collect()
}

/// That every `Int` in `sym`, but those in lists, is one a run can have.
fn in_ranges(sym: &Sym, out: &mut Vec<String>) {
    match sym {
        Sym::Int(term) => out.push(failing::in_range(term)),
        Sym::Record(_, parts) => parts.iter().for_each(|p| in_ranges(p, out)),
        Sym::Choice { cases, .. } => cases.iter().for_each(|p| in_ranges(p, out)),
        Sym::Option { value, .. } => in_ranges(value, out),
        Sym::Entity { fields, held, .. } => {
            fields.iter().chain(held).for_each(|p| in_ranges(p, out));
        }
        Sym::Bool(_) | Sym::Dec(_) | Sym::Text(_) | Sym::List(_) | Sym::Items(..) => {}
    }
}
