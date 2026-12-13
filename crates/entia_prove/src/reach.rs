//! Is the example of an action's step one a program can reach (SPEC.md
//! §7.47, V4)? The step of a change action (§7.44.3) is proved one action
//! at a time: an example that breaks it starts from an aggregate that
//! keeps every invariant, but no run of the program may ever make that
//! aggregate. So before such an example is shown as `E0310`:
//!
//! - `search` looks for a real run: a constructor, then up to `MIDDLE`
//!   change actions, then the action, each with arguments of its types
//!   that keep its rules, every invariant holding until the action breaks
//!   one. The steps are read one after the other in one formula, so the
//!   run is found by the same reading as the proofs.
//! - `helper` looks for what rules the example out when there is no such
//!   run: invariants of simple forms (a field against a number or another
//!   field, a `Bool` field, each alone or under `d is S implies`) that
//!   every constructor makes true and every change action keeps (the
//!   greatest such set, found by dropping what a step breaks until
//!   nothing is dropped) and with which the action is proved. Only the
//!   ones the proof needs are named, so the author can write them.
//!
//! Nothing here proves anything: an `E0310` with a run rejects the
//! program, and so does the `E0311` that names a helper.

use super::*;
use entia_check::core::Ty;
use entia_check::run::Val;
use entia_diagnostics::Call;

/// Change actions before the one an example is about.
pub(super) const MIDDLE: usize = 3;
/// The most runs tried for one example.
const RUNS: usize = 256;
/// Numbers in a run are first looked for from 0 to this, so that what is
/// shown reads well and a command can write it (it has no literal below
/// 0).
const SMALL: i64 = 100;
/// The most helper invariants tried for one aggregate.
const CANDIDATES: usize = 2000;

/// A way a constructor of an entity makes an entity given to a call of a
/// run: shown as that call when the model takes it.
struct Made {
    entity: Sym,
    /// `OrderLine.create`.
    call: String,
    params: Vec<Sym>,
    /// Whether the model takes this way.
    flag: String,
}

/// An aggregate between two steps: its fields and the index of the
/// state each dimension is in.
#[derive(Clone)]
struct State {
    fields: Vec<Sym>,
    tags: Vec<String>,
}

/// One step read in a unit: its parameters, `ok`, and the aggregate
/// after it.
struct Read<'p> {
    env: Env<'p>,
    ok: String,
    after: State,
}

/// What a step's parameter is: the aggregate before it, the state of a
/// dimension before it, or an argument.
enum Role {
    Before,
    Tag(usize),
    Argument,
}

fn role(step: &ProofStep, param: usize) -> Role {
    if !step.create && param == 0 {
        return Role::Before;
    }
    match step.states.iter().position(|(p, _)| *p == param) {
        Some(d) => Role::Tag(d),
        None => Role::Argument,
    }
}

/// A step leaves something the steps do not follow (SPEC.md §7.44.5).
fn has_unknown(step: &ProofStep) -> bool {
    step.params.iter().any(|p| p.name.starts_with("#unknown"))
}

/// The start state of every dimension after a constructor.
fn start_tags(aggregate: &Aggregate, step: &ProofStep) -> Vec<String> {
    let create = aggregate
        .creates
        .iter()
        .chain(&aggregate.drafts)
        .find(|c| c.name == step.action)
        .expect("the constructor of a step");
    create.start.iter().map(|s| s.state.to_string()).collect()
}

impl<'p> Unit<'p> {
    /// Reads `step` after `before` (a fresh aggregate when `None`):
    /// parameters are named by `name`, shown when `show`; what they are
    /// valid, the step's `requires` and `ok` go to `assumed`.
    fn read_step(
        &mut self,
        aggregate: &Aggregate,
        step: &'p ProofStep,
        before: Option<&State>,
        name: &dyn Fn(&str) -> String,
        show: bool,
        assumed: &mut Vec<String>,
    ) -> Read<'p> {
        let index = self
            .program
            .aggregates
            .iter()
            .position(|a| a.name == aggregate.name)
            .expect("the aggregate of the step");
        let mut params = Vec::new();
        for (k, (param, ty)) in step.params.iter().zip(&step.refined).enumerate() {
            let sym = match (role(step, k), before) {
                (Role::Before, Some(before)) => Sym::Aggregate(before.fields.clone()),
                (Role::Tag(d), Some(before)) => Sym::Int(before.tags[d].clone()),
                (Role::Before, None) => {
                    let fields = aggregate
                        .fields
                        .iter()
                        .zip(&self.program.aggregate_fields[index])
                        .map(|(f, ty)| self.any(ty, &name(&f.name), false))
                        .collect();
                    Sym::Aggregate(fields)
                }
                (Role::Tag(d), None) => {
                    let tag = self.constant(&name(&aggregate.dims[d].name), "Int", None);
                    let n = aggregate.dims[d].states.len();
                    assumed.push(format!("(and (<= 0 {tag}) (< {tag} {n}))"));
                    Sym::Int(tag)
                }
                (Role::Argument, _) => {
                    let shown = &step.shown[k];
                    match shown.is_empty() {
                        true => self.any(ty, &name(&param.name), false),
                        false => self.any(ty, &name(shown), show),
                    }
                }
            };
            self.valid(ty, &sym, assumed);
            params.push(sym);
        }
        let mut env = Env {
            params,
            lets: vec![None; step.let_types.len()],
            function: None,
        };
        for requires in &step.requires {
            let term = self.boolean(&env, requires, None);
            assumed.push(term);
        }
        self.block(&mut env, &step.body, None);
        let ok = match &env.lets[step.ok] {
            Some(Sym::Bool(term)) => term.clone(),
            other => unreachable!("whether the step is made is {other:?}"),
        };
        let fields = aggregate.fields.len();
        let after = match step.create {
            true => {
                let goal = &step.goals[0];
                let fields = goal.args[..fields]
                    .iter()
                    .map(|arg| self.eval(&env, arg, None))
                    .collect();
                State {
                    fields,
                    tags: start_tags(aggregate, step),
                }
            }
            false => State {
                fields: (0..fields)
                    .map(|k| {
                        env.lets[step.ok + 1 + k]
                            .clone()
                            .expect("a field after the step")
                    })
                    .collect(),
                tags: (0..aggregate.dims.len())
                    .map(|d| match &env.lets[step.ok + 1 + fields + d] {
                        Some(Sym::Int(tag)) => tag.clone(),
                        other => unreachable!("a state after the step is {other:?}"),
                    })
                    .collect(),
            },
        };
        Read { env, ok, after }
    }

    /// An entity given to a call of a run is one a constructor of its
    /// entity can make (SPEC.md §7.47.1): in the states the constructor
    /// starts in, with fields that keep its `requires`. Without the
    /// constructors in the run form, in states marked `start`.
    fn entity_made(&mut self, sym: &Sym, made: &mut Vec<Made>) -> Option<String> {
        let Sym::Entity {
            entity,
            fields,
            tags,
        } = sym
        else {
            return None;
        };
        let program = self.program;
        let decl = &program.entities[*entity];
        let creates = program
            .entity_creates
            .get(*entity)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let mut ways = Vec::new();
        for create in creates {
            let mut params: Vec<Option<Sym>> = vec![None; create.params.len()];
            let mut fits = true;
            let mut guards_extra = Vec::new();
            for (k, value) in create.fields.iter().enumerate() {
                match value {
                    Val::Param(p) if *p < params.len() && k < fields.len() => {
                        params[*p] = Some(fields[k].clone())
                    }
                    // An option field set from a parameter of its inner type.
                    Val::Some(p) if *p < params.len() && k < fields.len() => match &fields[k] {
                        Sym::Option { some, value } => {
                            guards_extra.push(some.clone());
                            params[*p] = Some((**value).clone());
                        }
                        _ => fits = false,
                    },
                    _ => fits = false,
                }
            }
            if !fits {
                continue;
            }
            let params: Vec<Sym> = params
                .into_iter()
                .zip(&create.params)
                .map(|(sym, param)| {
                    sym.unwrap_or_else(|| {
                        self.fresh += 1;
                        self.any(&param.ty, &format!("{} {}", param.name, self.fresh), false)
                    })
                })
                .collect();
            let env = Env {
                params,
                lets: Vec::new(),
                function: None,
            };
            let mut parts: Vec<String> = create
                .start
                .iter()
                .zip(tags)
                .map(|(start, tag)| format!("(= {tag} {})", start.state))
                .collect();
            parts.extend(guards_extra);
            for guard in &create.guards {
                if let Some(rule) = &guard.data {
                    parts.push(self.boolean(&env, rule, None));
                }
            }
            let way = format!("(and true {})", parts.join(" "));
            self.fresh += 1;
            let flag = self.constant(&format!("made {}", self.fresh), "Bool", None);
            made.push(Made {
                entity: sym.clone(),
                call: format!(
                    "{}.{}",
                    decl.name,
                    create.name.rsplit('.').next().unwrap_or(&create.name)
                ),
                params: env.params,
                flag: flag.clone(),
            });
            ways.push(format!("(and (= {flag} {way}) {flag})"));
        }
        if ways.is_empty() {
            let parts: Vec<String> = decl
                .starts
                .iter()
                .zip(tags)
                .map(|(starts, tag)| {
                    let any: Vec<String> =
                        starts.iter().map(|s| format!("(= {tag} {s})")).collect();
                    format!("(or false {})", any.join(" "))
                })
                .collect();
            return Some(format!("(and true {})", parts.join(" ")));
        }
        Some(format!("(or {})", ways.join(" ")))
    }

    /// The invariant `rule` of the aggregate `state`.
    fn rule_on(&mut self, rules: &[DataInvariant], rule: usize, state: &State) -> String {
        let tests = Env {
            params: state.tags.iter().map(|t| Sym::Int(t.clone())).collect(),
            lets: Vec::new(),
            function: None,
        };
        let mut params = state.fields.clone();
        for test in &rules[rule].tests {
            let test = entia_check::steps::test_expr(test, &Expr::Param)
                .expect("a test of the aggregate's own states");
            params.push(Sym::Bool(self.boolean(&tests, &test, None)));
        }
        let env = Env {
            params,
            lets: Vec::new(),
            function: None,
        };
        self.boolean(&env, &rules[rule].expr, None)
    }

    /// Shown constants, named `name`, for the parts of `sym` an example
    /// shows (SPEC.md §7.44.4): numbers, truth values, texts, whether an
    /// option is set, and the count of a list.
    fn probe(&mut self, sym: &Sym, name: &str, assumed: &mut Vec<String>) {
        let mut equal = |unit: &mut Self, sort: &'static str, term: &str, shown: &str| {
            let c = unit.constant(shown, sort, Some(shown));
            assumed.push(format!("(= {c} {term})"));
            c
        };
        match sym {
            Sym::Bool(t) => {
                equal(self, "Bool", t, name);
            }
            Sym::Int(t) => {
                equal(self, "Int", t, name);
            }
            Sym::Dec(t) => {
                equal(self, "Real", t, name);
            }
            Sym::Text(t) => {
                let c = equal(self, "Int", t, name);
                self.text_names.push(c);
            }
            Sym::Option { some, value } => {
                equal(self, "Bool", some, &format!("{name} is set"));
                self.probe(&value.clone(), name, assumed);
            }
            Sym::Items(count, _) => {
                equal(self, "Int", count, &format!("count({name})"));
            }
            Sym::List(items) => {
                let count = items.len().to_string();
                equal(self, "Int", &count, &format!("count({name})"));
            }
            _ => {}
        }
    }
}

/// A run that breaks an invariant (SPEC.md §7.47.1): the calls, and the
/// example of the action's step that the run reaches.
pub(super) struct Run {
    pub calls: Vec<Call>,
    /// The example of the action's step, as `Unit::example` gives it.
    pub example: Vec<ExampleValue>,
}

/// Looks for a run that ends with `target` breaking the invariant of
/// `goal`, the shortest first.
pub(super) fn search(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    goal: &RuleAt,
) -> Option<Run> {
    if has_unknown(target) {
        return None;
    }
    let creates: Vec<&ProofStep> = aggregate.steps.iter().filter(|s| s.create).collect();
    let actions: Vec<&ProofStep> = aggregate
        .steps
        .iter()
        .filter(|s| !s.create && !has_unknown(s))
        .collect();
    let mut tried = 0;
    for length in 0..=MIDDLE {
        let mut sequence = vec![0usize; length];
        loop {
            for create in &creates {
                tried += 1;
                if tried > RUNS {
                    return None;
                }
                let middle: Vec<&ProofStep> = sequence.iter().map(|&k| actions[k]).collect();
                if let Some(run) = try_run(program, aggregate, create, &middle, target, goal) {
                    return Some(run);
                }
            }
            // The next sequence of this length.
            let mut k = 0;
            loop {
                if k == length {
                    break;
                }
                sequence[k] += 1;
                if sequence[k] < actions.len() {
                    break;
                }
                sequence[k] = 0;
                k += 1;
            }
            if k == length {
                break;
            }
        }
        if actions.is_empty() {
            break;
        }
    }
    None
}

/// One run: `create`, then `middle`, then `target`. Its numbers are kept
/// small when that still breaks the invariant.
fn try_run(
    program: &Program,
    aggregate: &Aggregate,
    create: &ProofStep,
    middle: &[&ProofStep],
    target: &ProofStep,
    goal: &RuleAt,
) -> Option<Run> {
    let small = run_script(program, aggregate, create, middle, target, goal, true);
    let script = match solve_sums(&small.0, &small.1.sums) {
        Answer::Broken(model) => return finish(small, model, create, middle, target),
        _ => run_script(program, aggregate, create, middle, target, goal, false),
    };
    match solve_sums(&script.0, &script.1.sums) {
        Answer::Broken(model) => finish(script, model, create, middle, target),
        _ => None,
    }
}

type Script<'p> = (String, Unit<'p>, Vec<Vec<Sym>>, bool, Vec<Made>);

fn finish(
    (_, unit, args, real, made): Script<'_>,
    model: String,
    create: &ProofStep,
    middle: &[&ProofStep],
    target: &ProofStep,
) -> Option<Run> {
    if !real {
        return None;
    }
    let steps: Vec<&ProofStep> = std::iter::once(create)
        .chain(middle.iter().copied())
        .chain(std::iter::once(target))
        .collect();
    let calls: Vec<Call> = steps
        .iter()
        .zip(&args)
        .map(|(step, args)| unit.call_of(step, args, &made, &model))
        .collect();
    // A text the run makes up is shown by its number; where the proofs
    // read what is in a text, that is not the text the model means.
    let reads_texts = unit.uses_length || unit.uses_trim || unit.uses_to_int;
    let made_up = calls.iter().flat_map(|c: &Call| &c.arguments).any(|a| {
        a.value.starts_with("\"text ") && !unit.texts.contains_key(&a.value[1..a.value.len() - 1])
    });
    if reads_texts && made_up {
        return None;
    }
    let example = unit.example(&model);
    Some(Run { calls, example })
}

/// The script of one run, the unit it was read in, the arguments of the
/// calls before the action, whether a model of it is a real run, and
/// the names of the action's own parameters.
fn run_script<'p>(
    program: &'p Program,
    aggregate: &'p Aggregate,
    create: &'p ProofStep,
    middle: &[&'p ProofStep],
    target: &'p ProofStep,
    goal: &RuleAt,
    small: bool,
) -> Script<'p> {
    let mut unit = Unit::new(program, &[]);
    let mut assumed = Vec::new();
    let mut args = Vec::new();
    let mut made = Vec::new();
    let mut state: Option<State> = None;
    for (k, step) in std::iter::once(create)
        .chain(middle.iter().copied())
        .enumerate()
    {
        let prefix = format!("#{} ", k + 1);
        let read = unit.read_step(
            aggregate,
            step,
            state.as_ref(),
            &|n| format!("{prefix}{n}"),
            false,
            &mut assumed,
        );
        assumed.push(read.ok.clone());
        for param in &read.env.params {
            if let Some(made) = unit.entity_made(param, &mut made) {
                assumed.push(made);
            }
        }
        args.push(read.env.params.clone());
        // Every invariant holds until the action breaks one. What these
        // facts leave unknown only narrows the runs looked at: the calls
        // and what the action breaks are read exactly or not shown.
        let approximate = unit.approximate;
        for rule in 0..aggregate.rules.len() {
            let term = unit.rule_on(&aggregate.rules, rule, &read.after);
            assumed.push(term);
        }
        unit.approximate = approximate;
        state = Some(read.after);
    }
    let state = state.expect("a constructor");
    // The aggregate before the action, shown as the example of §7.44.4.
    let taken = |name: &str| target.shown.iter().any(|shown| shown == name);
    for (field, sym) in aggregate.fields.iter().zip(&state.fields) {
        let name = match taken(&field.name) {
            true => format!("{} before", field.name),
            false => field.name.clone(),
        };
        unit.probe(sym, &name, &mut assumed);
    }
    for (d, (param, _)) in target.states.iter().enumerate() {
        let shown = target.shown[*param].clone();
        unit.probe(&Sym::Int(state.tags[d].clone()), &shown, &mut assumed);
    }
    let read = unit.read_step(
        aggregate,
        target,
        Some(&state),
        &|n| n.to_string(),
        true,
        &mut assumed,
    );
    for param in &read.env.params {
        if let Some(made) = unit.entity_made(param, &mut made) {
            assumed.push(made);
        }
    }
    args.push(read.env.params.clone());
    let term = unit.rule_at(&read.env, &aggregate.rules, goal);
    let real = !unit.approximate && !term.contains("#unknown");
    if small {
        for (constant, sort) in unit.consts.clone() {
            if sort == "Int" || sort == "Real" {
                let bound = match sort {
                    "Real" => format!("{SMALL}.0"),
                    _ => SMALL.to_string(),
                };
                // A command writes no number below 0 as a literal, and a
                // text is shown by its number.
                assumed.push(format!("(<= 0 {constant} {bound})"));
            }
        }
    }
    let obligation = Obligation {
        site: 0,
        goal: Goal::Invariant {
            value: aggregate.name.clone(),
            name: aggregate.rules[goal.rule].name.clone(),
        },
        path: Vec::new(),
        term: format!("(=> {} {term})", read.ok),
        approximate: !real,
    };
    let script = unit.script(&assumed, &obligation);
    (script, unit, args, real, made)
}

impl Unit<'_> {
    /// A call of a run as Entia writes it in a command: `let account :=
    /// Account.open("a", 1, 0)` for the constructor, `account.freeze()`
    /// for an action.
    fn call_of(&self, step: &ProofStep, params: &[Sym], made: &[Made], model: &str) -> Call {
        let mut arguments = Vec::new();
        let mut texts = Vec::new();
        for (k, (param, sym)) in step.params.iter().zip(params).enumerate() {
            if !matches!(role(step, k), Role::Argument) || param.name.starts_with('#') {
                continue;
            }
            match self
                .render(sym, model)
                .or_else(|| self.made_by(sym, made, model))
            {
                Some(value) => {
                    texts.push(value.clone());
                    arguments.push(ExampleValue {
                        name: param.name.clone(),
                        value,
                    });
                }
                None => {
                    texts.push(param.name.clone());
                    self.leaves(sym, &param.name, model, &mut arguments);
                }
            }
        }
        let (owner, action) = step
            .path
            .rsplit('/')
            .next()
            .and_then(|file| {
                let mut parts = file.split('.');
                Some((parts.next()?.to_string(), parts.next()?.to_string()))
            })
            .unwrap_or_default();
        let owner = match owner.is_empty() {
            true => step
                .action
                .split('.')
                .next()
                .unwrap_or_default()
                .to_string(),
            false => owner,
        };
        let action = match action.is_empty() {
            true => step.action.clone(),
            false => action,
        };
        let variable = lower_first(&owner);
        let text = match step.create {
            true => format!("let {variable} := {owner}.{action}({})", texts.join(", ")),
            false => format!("{variable}.{action}({})", texts.join(", ")),
        };
        Call {
            action: format!("{owner}.{action}"),
            arguments,
            text,
        }
    }

    /// A value of a model as Entia writes it; `None` for one it has no
    /// one-line literal for.
    fn render(&self, sym: &Sym, model: &str) -> Option<String> {
        let value = |term: &str| value_of(model, term);
        Some(match sym {
            Sym::Bool(t) => value(t).unwrap_or_else(|| "false".to_string()),
            Sym::Int(t) => value(t).map_or_else(|| "0".to_string(), |v| shown_value(&v)),
            Sym::Dec(t) => {
                let v = value(t).map_or_else(|| "0.0".to_string(), |v| shown_value(&v));
                match v.contains('.') {
                    true => v,
                    false => format!("{v}.0"),
                }
            }
            Sym::Text(t) => {
                let code = value(t).unwrap_or_else(|| "0".to_string());
                match self.texts.iter().find(|(_, id)| id.to_string() == code) {
                    Some((text, _)) => format!("\"{text}\""),
                    None => format!("\"text {}\"", shown_value(&code)),
                }
            }
            Sym::Option { some, value: inner } => match value(some).as_deref() {
                Some("true") => self.render(inner, model)?,
                _ => "none".to_string(),
            },
            _ => return None,
        })
    }

    /// An entity as the call of the constructor that makes it in the
    /// model.
    fn made_by(&self, sym: &Sym, made: &[Made], model: &str) -> Option<String> {
        let way = made
            .iter()
            .find(|m| m.entity == *sym && value_of(model, &m.flag).as_deref() == Some("true"))?;
        let args = way
            .params
            .iter()
            .map(|p| self.render(p, model))
            .collect::<Option<Vec<_>>>()?;
        Some(format!("{}({})", way.call, args.join(", ")))
    }

    /// The parts of a value that has no one-line literal, as `name =
    /// value` (SPEC.md §7.44.4).
    fn leaves(&self, sym: &Sym, name: &str, model: &str, out: &mut Vec<ExampleValue>) {
        match sym {
            Sym::Record(value, fields) => {
                let names = &self.program.values[*value].fields;
                for (field, sym) in names.iter().zip(fields) {
                    self.leaves(sym, &format!("{name}.{}", field.name), model, out);
                }
            }
            Sym::Entity { entity, fields, .. } => {
                let decl = &self.program.entities[*entity];
                for (field, sym) in decl.fields.iter().zip(fields) {
                    self.leaves(sym, &format!("{name}.{}", field.name), model, out);
                }
            }
            Sym::Items(count, _) => out.push(ExampleValue {
                name: format!("count({name})"),
                value: value_of(model, count).unwrap_or_else(|| "0".to_string()),
            }),
            other => {
                if let Some(value) = self.render(other, model) {
                    out.push(ExampleValue {
                        name: name.to_string(),
                        value,
                    });
                }
            }
        }
    }
}

fn lower_first(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) => first.to_lowercase().chain(chars).collect(),
        None => String::new(),
    }
}

/// The value a model gives a constant (`|name|` or a plain name); `None`
/// for a term that is not a constant.
fn value_of(model: &str, term: &str) -> Option<String> {
    let name = term.trim_matches('|');
    model.lines().find_map(|line| {
        let line = line.trim();
        let rest = line
            .strip_prefix(&format!("|{name}|"))
            .or_else(|| line.strip_prefix(name))?;
        Some(rest.strip_prefix(" -> ")?.trim().to_string())
    })
}

// ---- helper invariants ----------------------------------------------------

/// An invariant of a simple form, tried as a helper: `test`, or `states
/// implies test`, where `test` compares an `Int` field with a number or
/// another `Int` field, or is a `Bool` field or its negation.
#[derive(Clone, Debug)]
struct Candidate {
    states: Option<(usize, usize)>,
    test: Test,
}

#[derive(Clone, Debug)]
enum Test {
    /// `field op number`.
    Number(usize, &'static str, i64),
    /// `field op other`.
    Fields(usize, &'static str, usize),
    /// `field` or `not field`.
    Flag(usize, bool),
}

impl Candidate {
    fn term(&self, state: &State) -> String {
        let int = |f: usize| match &state.fields[f] {
            Sym::Int(t) => t.clone(),
            other => unreachable!("an Int field is {other:?}"),
        };
        let number = |n: i64| match n < 0 {
            true => format!("(- {})", n.unsigned_abs()),
            false => n.to_string(),
        };
        let test = match &self.test {
            Test::Number(f, op, n) => format!("({op} {} {})", int(*f), number(*n)),
            Test::Fields(f, op, g) => format!("({op} {} {})", int(*f), int(*g)),
            Test::Flag(f, value) => match &state.fields[*f] {
                Sym::Bool(t) if *value => t.clone(),
                Sym::Bool(t) => format!("(not {t})"),
                other => unreachable!("a Bool field is {other:?}"),
            },
        };
        match self.states {
            Some((d, s)) => format!("(=> (= {} {s}) {test})", state.tags[d]),
            None => test,
        }
    }

    /// As Entia writes it.
    fn text(&self, aggregate: &Aggregate) -> String {
        let field = |f: usize| aggregate.fields[f].name.clone();
        let op = |op: &str| match op {
            ">=" => ">=",
            "<=" => "<=",
            _ => "=",
        };
        let test = match &self.test {
            Test::Number(f, o, n) => format!("{} {} {n}", field(*f), op(o)),
            Test::Fields(f, o, g) => format!("{} {} {}", field(*f), op(o), field(*g)),
            Test::Flag(f, true) => field(*f),
            Test::Flag(f, false) => format!("not {}", field(*f)),
        };
        match self.states {
            Some((d, s)) => {
                let dim = &aggregate.dims[d];
                format!("{} is {} implies {test}", dim.name, dim.states[s].name)
            }
            None => test,
        }
    }
}

/// The numbers the aggregate's invariants and steps are written with, and
/// 0 and 1.
fn numbers(aggregate: &Aggregate) -> Vec<i64> {
    let mut text = String::new();
    for rule in &aggregate.rules {
        let _ = write!(text, "{:?}", rule.expr);
    }
    for step in &aggregate.steps {
        let _ = write!(text, "{:?}{:?}", step.requires, step.body);
    }
    let mut out = vec![0, 1];
    for (k, _) in text.match_indices("Int(") {
        let rest = &text[k + 4..];
        let end = rest.find(')').unwrap_or(0);
        if let Ok(n) = rest[..end].parse::<i64>()
            && !out.contains(&n)
            && n.unsigned_abs() <= 1_000_000
        {
            out.push(n);
        }
        if out.len() >= 8 {
            break;
        }
    }
    out
}

fn candidates(program: &Program, aggregate: &Aggregate) -> Vec<Candidate> {
    let index = program
        .aggregates
        .iter()
        .position(|a| a.name == aggregate.name)
        .expect("a declared aggregate");
    let types = &program.aggregate_fields[index];
    let base = |ty: &Ty| -> Ty {
        let mut ty = ty.clone();
        while let Ty::Refined { base, .. } | Ty::Identity { base, .. } = ty {
            ty = *base;
        }
        ty
    };
    let ints: Vec<usize> = (0..aggregate.fields.len())
        .filter(|&f| f != aggregate.key && base(&types[f]) == Ty::Int)
        .collect();
    let flags: Vec<usize> = (0..aggregate.fields.len())
        .filter(|&f| base(&types[f]) == Ty::Bool)
        .collect();
    let numbers = numbers(aggregate);
    let mut tests = Vec::new();
    for &f in &ints {
        for &n in &numbers {
            for op in [">=", "<=", "="] {
                tests.push(Test::Number(f, op, n));
            }
        }
        for &g in ints.iter().filter(|&&g| g > f) {
            for op in [">=", "<=", "="] {
                tests.push(Test::Fields(f, op, g));
            }
        }
    }
    for &f in &flags {
        tests.push(Test::Flag(f, true));
        tests.push(Test::Flag(f, false));
    }
    let mut out: Vec<Candidate> = tests
        .iter()
        .map(|test| Candidate {
            states: None,
            test: test.clone(),
        })
        .collect();
    for (d, dim) in aggregate.dims.iter().enumerate() {
        for s in 0..dim.states.len() {
            for test in &tests {
                out.push(Candidate {
                    states: Some((d, s)),
                    test: test.clone(),
                });
            }
        }
    }
    out.truncate(CANDIDATES);
    out
}

/// Reads `step` from an aggregate that keeps the invariants and the
/// `active` helpers (each behind its literal when `literals`), into a
/// unit and the facts assumed.
fn helper_unit<'p>(
    program: &'p Program,
    aggregate: &'p Aggregate,
    step: &'p ProofStep,
    cands: &[Candidate],
    active: &[bool],
    literals: bool,
) -> (Unit<'p>, Vec<String>, Read<'p>, Vec<String>) {
    let mut unit = Unit::new(program, &[]);
    let mut assumed = Vec::new();
    let mut names = Vec::new();
    let before = match step.create {
        true => None,
        false => {
            let mut fields = Vec::new();
            let index = program
                .aggregates
                .iter()
                .position(|a| a.name == aggregate.name)
                .expect("a declared aggregate");
            for (f, ty) in aggregate
                .fields
                .iter()
                .zip(&program.aggregate_fields[index])
            {
                fields.push(unit.any(ty, &f.name, false));
            }
            let mut tags = Vec::new();
            for dim in &aggregate.dims {
                let tag = unit.constant(&dim.name, "Int", None);
                assumed.push(format!("(and (<= 0 {tag}) (< {tag} {}))", dim.states.len()));
                tags.push(tag);
            }
            let state = State { fields, tags };
            unit.valid(
                &Ty::Aggregate(aggregate.name.clone()),
                &Sym::Aggregate(state.fields.clone()),
                &mut assumed,
            );
            for rule in 0..aggregate.rules.len() {
                let term = unit.rule_on(&aggregate.rules, rule, &state);
                assumed.push(term);
            }
            for (k, cand) in cands.iter().enumerate() {
                if !active[k] {
                    continue;
                }
                let term = cand.term(&state);
                match literals {
                    true => {
                        let literal = unit.constant(&format!("use{k}"), "Bool", None);
                        names.push(format!("use{k}"));
                        assumed.push(format!("(=> {literal} {term})"));
                    }
                    false => assumed.push(term),
                }
            }
            Some(state)
        }
    };
    let read = unit.read_step(
        aggregate,
        step,
        before.as_ref(),
        &|n| n.to_string(),
        false,
        &mut assumed,
    );
    (unit, assumed, read, names)
}

/// Solves `script` under the literals `names`: the ones the proof used,
/// or `None` when it is not proved.
fn core(script: &str, names: &[String]) -> Option<Vec<usize>> {
    let solver = z3::Solver::new();
    let mut params = z3::Params::new();
    params.set_u32("rlimit", BUDGET);
    if solver.set_params(&params).is_err() || solver.load_smtlib2(script.to_string()).is_err() {
        return None;
    }
    let literals: Vec<z3::ast::Bool> = names
        .iter()
        .map(|n| z3::ast::Bool::new_const(n.as_str()))
        .collect();
    match solver.check_assumptions(&literals) {
        z3::SatResult::Unsat => Some(
            solver
                .get_unsat_core()
                .iter()
                .filter_map(|b| {
                    b.to_string()
                        .trim_matches('|')
                        .strip_prefix("use")?
                        .parse()
                        .ok()
                })
                .collect(),
        ),
        _ => None,
    }
}

/// Helper invariants with which `goal` is proved after `target` (SPEC.md
/// §7.47.2), as Entia writes them; `None` when there are none of the
/// forms tried.
pub(super) fn helper(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    goal: &RuleAt,
) -> Option<Vec<String>> {
    let cands = candidates(program, aggregate);
    if cands.is_empty() {
        return None;
    }
    let mut active = vec![true; cands.len()];
    // The greatest set every step keeps: drop what a step can break until
    // nothing is dropped.
    let mut changed = true;
    while changed {
        changed = false;
        for step in &aggregate.steps {
            loop {
                let (mut unit, mut assumed, read, _) =
                    helper_unit(program, aggregate, step, &cands, &active, false);
                let mut after = Vec::new();
                for (k, cand) in cands.iter().enumerate() {
                    if !active[k] {
                        continue;
                    }
                    let term = cand.term(&read.after);
                    let name = unit.constant(&format!("keeps{k}"), "Bool", None);
                    assumed.push(format!("(= {name} {term})"));
                    after.push((k, name));
                }
                if after.is_empty() {
                    return None;
                }
                let all = after
                    .iter()
                    .map(|(_, n)| n.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                let obligation = Obligation {
                    site: 0,
                    goal: Goal::Invariant {
                        value: aggregate.name.clone(),
                        name: String::new(),
                    },
                    path: Vec::new(),
                    term: format!("(=> {} (and true {all}))", read.ok),
                    approximate: false,
                };
                match solve_sums(&unit.script(&assumed, &obligation), &unit.sums) {
                    Answer::Proved(_) => break,
                    Answer::Broken(model) => {
                        let mut dropped = false;
                        for (k, name) in &after {
                            if value_of(&model, name).as_deref() != Some("true") {
                                active[*k] = false;
                                dropped = true;
                            }
                        }
                        if !dropped {
                            return None;
                        }
                        changed = true;
                    }
                    Answer::Unknown => return None,
                }
            }
        }
    }
    // The action with them, and which it needs.
    let needs = |step: &ProofStep, term: &dyn Fn(&mut Unit<'_>, &Read<'_>) -> String| {
        let (mut unit, assumed, read, names) =
            helper_unit(program, aggregate, step, &cands, &active, true);
        let term = term(&mut unit, &read);
        let obligation = Obligation {
            site: 0,
            goal: Goal::Invariant {
                value: aggregate.name.clone(),
                name: String::new(),
            },
            path: Vec::new(),
            term: format!("(=> {} {term})", read.ok),
            approximate: false,
        };
        core(&unit.script(&assumed, &obligation), &names)
    };
    let mut needed: Vec<usize> = needs(target, &|unit, read| {
        unit.rule_at(&read.env, &aggregate.rules, goal)
    })?;
    // And what each of those needs, until nothing more is.
    let mut next = 0;
    while next < needed.len() {
        let k = needed[next];
        next += 1;
        for step in aggregate.steps.iter().filter(|s| !s.create) {
            let more = needs(step, &|_, read| cands[k].term(&read.after))?;
            for m in more {
                if !needed.contains(&m) {
                    needed.push(m);
                }
            }
        }
    }
    needed.sort_unstable();
    Some(needed.iter().map(|&k| cands[k].text(aggregate)).collect())
}
