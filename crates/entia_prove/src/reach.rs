//! Is the example of an action's step one a program can reach (SPEC.md
//! §7.47, V4)? The step of a change action (§7.44.3) is proved one action
//! at a time: an example that breaks it starts from an aggregate that
//! keeps every invariant, but no run of the program may ever make that
//! aggregate. So before such an example is shown as `E0310`:
//!
//! - `search` looks for a real run: a constructor, then up to `MIDDLE`
//!   change actions, then the action, each with arguments of its types
//!   that keep its rules, every invariant holding until the action breaks
//!   one. The steps are read one after the other, in one formula per
//!   length that picks the constructor and the action at each place, so
//!   every run of up to `MIDDLE + 2` calls is looked at, by the same
//!   reading as the proofs.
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
use entia_check::run::{Create, Val};
use entia_diagnostics::Call;

mod any;

/// Change actions before the one an example is about, looked at first.
pub(super) const MIDDLE: usize = 3;
/// Change actions before it looked at when runs of any length are known
/// to get there (SPEC.md §7.47.4).
pub(super) const LONG: usize = 12;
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
    /// The names of the constructor's parameters.
    names: Vec<String>,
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

/// The constructor of a step, and whether it is a draft: the steps of
/// constructors come in the order of the creates and then the drafts, and
/// the returns of one constructor with `if` share its name (SPEC.md §7.57).
fn made_by<'a>(aggregate: &'a Aggregate, step: &ProofStep) -> (&'a Create, bool) {
    let made: Vec<(&Create, bool)> = aggregate
        .creates
        .iter()
        .map(|c| (c, false))
        .chain(aggregate.drafts.iter().map(|c| (c, true)))
        .collect();
    aggregate
        .run_steps
        .iter()
        .filter(|s| s.create)
        .position(|s| std::ptr::eq(s, step))
        .and_then(|k| made.get(k).copied())
        .or_else(|| made.iter().find(|(c, _)| c.name == step.action).copied())
        .expect("the constructor of a step")
}

/// The fields a constructor makes, as expressions of its step: its
/// parameters, a parameter given to an option, or a value it worked out
/// (SPEC.md §7.44.3); the identity a draft leaves out is its last
/// parameter.
fn made_fields(aggregate: &Aggregate, step: &ProofStep) -> Vec<Expr> {
    let (create, draft) = made_by(aggregate, step);
    let mut fields: Vec<Expr> = create
        .fields
        .iter()
        .map(|v| match v {
            Val::Param(p) => Expr::Param(*p),
            Val::Some(p) => Expr::Some(Box::new(Expr::Param(*p))),
            Val::Let(k) => Expr::Let(*k),
            other => unreachable!("a constructor gives {other:?}"),
        })
        .collect();
    if draft {
        fields.insert(aggregate.key, Expr::Param(step.params.len() - 1));
    }
    fields
}

/// The start state of every dimension after a constructor.
fn start_tags(aggregate: &Aggregate, step: &ProofStep) -> Vec<String> {
    let (create, _) = made_by(aggregate, step);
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
                let fields = made_fields(aggregate, step)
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
    fn entity_made(
        &mut self,
        sym: &Sym,
        made: &mut Vec<Made>,
        unmade: &mut bool,
    ) -> Option<String> {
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
                let given = match value {
                    Val::Param(p) if *p < params.len() && k < fields.len() => {
                        Some((*p, fields[k].clone()))
                    }
                    // An option field set from a parameter of its inner type.
                    Val::Some(p) if *p < params.len() && k < fields.len() => match &fields[k] {
                        Sym::Option { some, value } => {
                            guards_extra.push(some.clone());
                            Some((*p, (**value).clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                match given {
                    // A parameter that sets two fields makes them equal.
                    Some((p, field)) => match &params[p] {
                        Some(earlier) => {
                            let same = self.equal(&earlier.clone(), &field);
                            guards_extra.push(same);
                        }
                        None => params[p] = Some(field),
                    },
                    None => fits = false,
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
            let mut env = Env {
                params,
                lets: vec![None; create.lets.len()],
                function: create.data.as_ref(),
            };
            // The values, for the way to a return of a constructor with
            // `if` (SPEC.md §7.57).
            if !create.path.is_empty() {
                for (k, value) in create.lets.iter().enumerate() {
                    let v = self.eval(&env, value, None);
                    env.lets[k] = Some(v);
                }
            }
            let mut parts: Vec<String> = create
                .start
                .iter()
                .zip(tags)
                .map(|(start, tag)| format!("(= {tag} {})", start.state))
                .collect();
            parts.extend(guards_extra);
            // A constructor's rules are all on data (`Create::rules`).
            for rule in &create.rules {
                parts.push(self.boolean(&env, rule, None));
            }
            if !create.path.is_empty() {
                parts.push(self.boolean(&env, &create.way(), None));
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
                names: create.params.iter().map(|p| p.name.clone()).collect(),
                flag: flag.clone(),
            });
            ways.push(format!("(and (= {flag} {way}) {flag})"));
        }
        if ways.is_empty() {
            // No command can make this entity: a run with it is not real.
            *unmade = true;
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

    /// The invariant `rule` of the entity `item`.
    pub(super) fn entity_rule_on(
        &mut self,
        rules: &[DataInvariant],
        rule: usize,
        item: &Sym,
    ) -> String {
        let Sym::Entity { fields, tags, .. } = item else {
            unreachable!("an item of an owned list is {item:?}")
        };
        let tests = Env {
            params: tags.iter().map(|t| Sym::Int(t.clone())).collect(),
            lets: Vec::new(),
            function: None,
        };
        let mut params = fields.clone();
        for test in &rules[rule].tests {
            let test = entia_check::steps::test_expr(test, &Expr::Param)
                .expect("a test of the entity's own states");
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
    pub(super) fn probe(&mut self, sym: &Sym, name: &str, assumed: &mut Vec<String>) {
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

/// What a run must break at its last call.
#[derive(Clone, Copy)]
pub(super) enum Aim<'r> {
    /// An invariant of the aggregate, as the action's step reads it.
    Aggregate(&'r RuleAt),
    /// The invariant `rule` of an entity of the owned list in the field
    /// `list` (SPEC.md §7.47.5): some entity of the list after the call
    /// does not keep it.
    Entity {
        list: usize,
        rules: &'r [DataInvariant],
        rule: usize,
    },
}

/// What the search for a run gives.
pub(super) enum Search {
    Run(Run),
    /// Some run gets there (SPEC.md §7.47.4), but none of up to `LONG + 2`
    /// calls was shown. `complete`: none of those gets there.
    Longer {
        complete: bool,
    },
    /// No run was shown. `complete`: there is none of up to `MIDDLE + 2`
    /// calls that keeps the invariants until its last call. `never`: there
    /// is none of any length; `lemmas` are what rules the example out, as
    /// the solver found it (each as an SMT term over the parts of an
    /// aggregate, and as Entia writes it).
    None {
        complete: bool,
        never: bool,
        lemmas: Vec<Lemma>,
    },
}

/// A part of what the solver found to rule an example out (SPEC.md
/// §7.47.4).
#[derive(Clone, Debug)]
pub(super) struct Lemma {
    smt: String,
    text: String,
}

/// Whether a value of type `ty` given to a call can be written by a
/// command: an entity only as itself, made by a constructor (checked
/// where it is made); none inside a list, an option or a value.
fn plain(program: &Program, ty: &Ty, depth: usize) -> bool {
    match ty {
        Ty::EntityRef(_) => false,
        Ty::List(inner) | Ty::Option(inner) => plain(program, inner, depth + 1),
        Ty::Refined { base, .. } | Ty::Identity { base, .. } => plain(program, base, depth),
        Ty::ValueRef(name) if depth < 8 => program
            .values
            .iter()
            .position(|v| &v.name == name)
            .is_none_or(|v| {
                program.value_fields[v]
                    .iter()
                    .all(|t| plain(program, t, depth + 1))
            }),
        Ty::ValueRef(_) => false,
        _ => true,
    }
}

/// Looks for a run that ends with `target` breaking the invariant of
/// `goal`, the shortest first: for each length, one formula that picks
/// the constructor and the action at each place, so that every run of
/// that length is looked at.
pub(super) fn search(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    goal: &RuleAt,
) -> Search {
    let aim = Aim::Aggregate(goal);
    let (found, complete) = deepen(program, aggregate, target, aim, 0, MIDDLE);
    if let Some(run) = found {
        return Search::Run(run);
    }
    // Is there a longer one? (SPEC.md §7.47.4)
    match any::any_length(program, aggregate, target, goal) {
        any::Any::Reached => match deepen(program, aggregate, target, aim, MIDDLE + 1, LONG) {
            (Some(run), _) => Search::Run(run),
            (None, longer) => Search::Longer {
                complete: complete && longer,
            },
        },
        any::Any::Unreached { lemmas } => Search::None {
            complete: true,
            never: true,
            lemmas,
        },
        any::Any::Unknown => Search::None {
            complete,
            never: false,
            lemmas: Vec::new(),
        },
    }
}

/// Looks for a run that ends with the change action `action` breaking
/// the invariant `rule` of an entity of the owned list `path` (SPEC.md
/// §7.47.5): only the lists of the aggregate itself are looked at, with
/// runs of up to `MIDDLE + 2` calls.
pub(super) fn search_entity(
    program: &Program,
    aggregate: &Aggregate,
    action: &str,
    path: &[usize],
    rules: &[DataInvariant],
    rule: usize,
) -> Search {
    let none = Search::None {
        complete: false,
        never: false,
        lemmas: Vec::new(),
    };
    let ([list], Some(target)) = (
        path,
        aggregate
            .run_steps
            .iter()
            .find(|s| !s.create && s.action == action),
    ) else {
        return none;
    };
    let aim = Aim::Entity {
        list: aggregate.lists[*list],
        rules,
        rule,
    };
    match deepen(program, aggregate, target, aim, 0, MIDDLE) {
        (Some(run), _) => Search::Run(run),
        (None, complete) => Search::None {
            complete,
            never: false,
            lemmas: Vec::new(),
        },
    }
}

/// Looks for a run with `from` to `to` change actions before `target`,
/// the shortest first; and whether none was left out.
fn deepen(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    aim: Aim<'_>,
    from: usize,
    to: usize,
) -> (Option<Run>, bool) {
    let creates: Vec<&ProofStep> = aggregate.run_steps.iter().filter(|s| s.create).collect();
    let actions: Vec<&ProofStep> = aggregate.run_steps.iter().filter(|s| !s.create).collect();
    let mut complete = true;
    if creates.is_empty() {
        return (None, complete);
    }
    for length in from..=to {
        if length > 0 && actions.is_empty() {
            break;
        }
        // Numbers from 0 to SMALL first; then any.
        for small in [true, false] {
            let script = run_script(
                program, aggregate, &creates, &actions, length, target, aim, small,
            );
            complete &= !script.excluded;
            match solve_sums(&script.text, &script.unit.sums) {
                Answer::Broken(model) => {
                    if let Some(run) = finish(script, aggregate, model) {
                        return (Some(run), complete);
                    }
                    // A model that is not a run says nothing either way.
                    complete = false;
                    break;
                }
                Answer::Proved(..) => {}
                Answer::Unknown => {
                    complete = false;
                    break;
                }
            }
        }
    }
    (None, complete)
}

/// One place of a run: the steps that may be called there, each read
/// after the aggregate before it.
struct Place<'p> {
    /// The constant that says which step is called; none for one step.
    pick: Option<String>,
    steps: Vec<&'p ProofStep>,
    /// Per step: its parameters, and whether it is read exactly.
    params: Vec<Vec<Sym>>,
    real: Vec<bool>,
}

/// The formula of the runs of `length` actions between a constructor and
/// `target`.
struct RunScript<'p> {
    text: String,
    unit: Unit<'p>,
    places: Vec<Place<'p>>,
    made: Vec<Made>,
    /// A call was left out because it is not read exactly.
    excluded: bool,
}

#[allow(clippy::too_many_arguments)]
fn run_script<'p>(
    program: &'p Program,
    aggregate: &'p Aggregate,
    creates: &[&'p ProofStep],
    actions: &[&'p ProofStep],
    length: usize,
    target: &'p ProofStep,
    aim: Aim<'_>,
    small: bool,
) -> RunScript<'p> {
    let mut unit = Unit::new(program, &[]);
    unit.named = Some(Named::default());
    let mut assumed = Vec::new();
    let mut made = Vec::new();
    let mut places = Vec::new();
    let mut excluded = false;
    let mut state: Option<State> = None;
    for k in 0..=length {
        let steps: Vec<&'p ProofStep> = match k {
            0 => creates.to_vec(),
            _ => actions.to_vec(),
        };
        let pick = (steps.len() > 1).then(|| {
            let pick = unit.constant(&format!("pick {k}"), "Int", None);
            assumed.push(format!("(and (<= 0 {pick}) (< {pick} {}))", steps.len()));
            pick
        });
        let mut place = Place {
            pick: pick.clone(),
            steps: steps.clone(),
            params: Vec::new(),
            real: Vec::new(),
        };
        let mut after: Option<State> = None;
        for (j, step) in steps.iter().enumerate().rev() {
            let chosen = match &pick {
                Some(pick) => format!("(= {pick} {j})"),
                None => "true".to_string(),
            };
            let outer = unit.approximate;
            // A call of an unknown kept function (SPEC.md §7.50.6) is not read
            // exactly either.
            let outer_kept = std::mem::replace(&mut unit.kept_called, false);
            unit.approximate = false;
            unit.guards.push(chosen.clone());
            let prefix = format!("#{}.{j} ", k + 1);
            let mut facts = Vec::new();
            let read = unit.read_step(
                aggregate,
                step,
                state.as_ref(),
                &|n| format!("{prefix}{n}"),
                false,
                &mut facts,
            );
            facts.push(read.ok.clone());
            let mut real = !has_unknown(step);
            for (i, (param, ty)) in read.env.params.iter().zip(&step.refined).enumerate() {
                if !matches!(role(step, i), Role::Argument) {
                    continue;
                }
                let mut unmade = false;
                match unit.entity_made(param, &mut made, &mut unmade) {
                    Some(term) => facts.push(term),
                    None => real &= plain(program, ty, 0),
                }
                real &= !unmade;
            }
            unit.guards.pop();
            real &= !unit.approximate && !unit.kept_called;
            unit.approximate = outer;
            unit.kept_called |= outer_kept;
            assumed.push(format!("(=> {chosen} (and true {}))", facts.join(" ")));
            // A call that is not read exactly is not picked: the runs
            // looked at are then only some of them.
            if !real {
                assumed.push(format!("(not {chosen})"));
                excluded = true;
            }
            place.params.insert(0, read.env.params.clone());
            place.real.insert(0, real);
            after = Some(match after {
                None => read.after,
                Some(later) => State {
                    fields: read
                        .after
                        .fields
                        .into_iter()
                        .zip(later.fields)
                        .map(|(a, b)| unit.choose(&chosen, a, b))
                        .collect(),
                    tags: read
                        .after
                        .tags
                        .iter()
                        .zip(&later.tags)
                        .map(|(a, b)| unit.ite(&chosen, a, b, "Int"))
                        .collect(),
                },
            });
        }
        let after = after.expect("a step at every place");
        // Every invariant holds until the action breaks one, those of the
        // entities of its lists too (`valid`). What these facts leave
        // unknown only narrows the runs looked at.
        let approximate = unit.approximate;
        unit.valid(
            &Ty::Aggregate(aggregate.name.clone()),
            &Sym::Aggregate(after.fields.clone()),
            &mut assumed,
        );
        for rule in 0..aggregate.rules.len() {
            let term = unit.rule_on(&aggregate.rules, rule, &after);
            assumed.push(term);
        }
        unit.approximate = approximate;
        places.push(place);
        state = Some(after);
    }
    let state = state.expect("a constructor");
    // The aggregate before the action, shown as the example of §7.44.4.
    let taken = |name: &str| target.shown.iter().any(|shown| shown == name);
    for (k, (field, sym)) in aggregate.fields.iter().zip(&state.fields).enumerate() {
        // The identity is the constructor's argument, shown in the run.
        if k == aggregate.key {
            continue;
        }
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
    let outer = unit.approximate;
    // A call of an unknown kept function (SPEC.md §7.50.6) is not read
    // exactly either.
    let outer_kept = std::mem::replace(&mut unit.kept_called, false);
    unit.approximate = false;
    let read = unit.read_step(
        aggregate,
        target,
        Some(&state),
        &|n| n.to_string(),
        true,
        &mut assumed,
    );
    let mut real = !has_unknown(target);
    for (i, (param, ty)) in read.env.params.iter().zip(&target.refined).enumerate() {
        if !matches!(role(target, i), Role::Argument) {
            continue;
        }
        let mut unmade = false;
        match unit.entity_made(param, &mut made, &mut unmade) {
            Some(term) => assumed.push(term),
            None => real &= plain(program, ty, 0),
        }
        real &= !unmade;
    }
    let (term, name) = match aim {
        Aim::Aggregate(goal) => (
            unit.rule_at(&read.env, &aggregate.rules, goal),
            aggregate.rules[goal.rule].name.clone(),
        ),
        // Some entity of the list after the call breaks it.
        Aim::Entity { list, rules, rule } => {
            let name = rules[rule].name.clone();
            let element = match &aggregate.fields[list].ty {
                Ty::List(element) => element.as_ref().clone(),
                other => unreachable!("an owned list is {other:?}"),
            };
            let after = read.after.fields[list].clone();
            let term = match unit.by_position(&after) {
                // An empty list: no entity of it breaks anything.
                None if matches!(&after, Sym::List(items) if items.is_empty()) => {
                    "true".to_string()
                }
                // Its items are not known: the run is not read exactly.
                None => "#unknown".to_string(),
                Some(of) => {
                    let position = unit.constant("position", "Int", None);
                    let count = Unit::count(&after);
                    assumed.push(format!("(and (<= 0 {position}) (< {position} {count}))"));
                    let item = unit.item_at(of, &element, &position);
                    unit.entity_rule_on(rules, rule, &item)
                }
            };
            (term, name)
        }
    };
    real &= !unit.approximate && !unit.kept_called && !term.contains("#unknown");
    unit.approximate = outer;
    unit.kept_called |= outer_kept;
    places.push(Place {
        pick: None,
        steps: vec![target],
        params: vec![read.env.params.clone()],
        real: vec![real],
    });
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
            name,
        },
        path: Vec::new(),
        term: format!("(=> {} {term})", read.ok),
        approximate: false,
    };
    let text = unit.script(&assumed, &obligation);
    RunScript {
        text,
        unit,
        places,
        made,
        excluded,
    }
}

/// The run a model of a run's formula picks; `None` when a step it
/// picks is not read exactly, or it makes up a text whose contents the
/// proofs read.
fn finish(script: RunScript<'_>, aggregate: &Aggregate, model: String) -> Option<Run> {
    let RunScript {
        unit, places, made, ..
    } = script;
    let mut calls: Vec<Call> = Vec::new();
    let mut lets = 0;
    for place in &places {
        let j = match &place.pick {
            Some(pick) => value_of(&model, pick)
                .and_then(|v| v.parse::<usize>().ok())
                .unwrap_or(0),
            None => 0,
        };
        if !place.real.get(j).copied().unwrap_or(false) {
            return None;
        }
        calls.extend(unit.call_of(
            &aggregate.name,
            place.steps[j],
            &place.params[j],
            &made,
            &model,
            &mut lets,
        ));
    }
    // A text the run makes up is shown by its number; where the proofs
    // read what is in a text, that is not the text the model means.
    let reads_texts = unit.uses_length || unit.uses_trim || unit.uses_to_int;
    let made_up = calls.iter().flat_map(|c| &c.arguments).any(|a| {
        a.value.starts_with("\"text ") && !unit.texts.contains_key(&a.value[1..a.value.len() - 1])
    });
    if reads_texts && made_up {
        return None;
    }
    // Every field and state of the aggregate before the action, and the
    // action's arguments: what the run shows it gets to.
    let example = unit.example_up_to(&model, usize::MAX);
    Some(Run { calls, example })
}

impl Unit<'_> {
    /// A call of a run as Entia writes it in a command: `let account :=
    /// Account.open("a", 1, 0)` for the constructor, `account.freeze()`
    /// for an action. An entity a constructor makes for an argument is
    /// made by its own call first, as a command makes it (SPEC.md
    /// §7.16.2): `let orderLine1 := OrderLine.create("L1", 1, 1)`, then
    /// `order.addLine(orderLine1)`; `lets` numbers those across the run.
    fn call_of(
        &self,
        owner: &str,
        step: &ProofStep,
        params: &[Sym],
        made: &[Made],
        model: &str,
        lets: &mut usize,
    ) -> Vec<Call> {
        let mut calls = Vec::new();
        let mut arguments = Vec::new();
        let mut texts = Vec::new();
        for (k, (param, sym)) in step.params.iter().zip(params).enumerate() {
            if !matches!(role(step, k), Role::Argument) || param.name.starts_with('#') {
                continue;
            }
            if let Some(value) = self.render(sym, model) {
                texts.push(value.clone());
                arguments.push(ExampleValue {
                    name: param.name.clone(),
                    value,
                });
            } else if let Some(call) = self.made_by(sym, made, model, lets) {
                let variable = call
                    .text
                    .strip_prefix("let ")
                    .and_then(|t| t.split(' ').next())
                    .unwrap_or_default()
                    .to_string();
                texts.push(variable.clone());
                arguments.push(ExampleValue {
                    name: param.name.clone(),
                    value: variable,
                });
                calls.push(call);
            } else {
                texts.push(param.name.clone());
                self.leaves(sym, &param.name, model, &mut arguments);
            }
        }
        let action = &step.action;
        let variable = lower_first(owner);
        let text = match step.create {
            true => format!("let {variable} := {owner}.{action}({})", texts.join(", ")),
            false => format!("{variable}.{action}({})", texts.join(", ")),
        };
        calls.push(Call {
            action: format!("{owner}.{action}"),
            arguments,
            text,
        });
        calls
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

    /// The call of the constructor that makes an entity in the model, as
    /// a `let` of its own.
    fn made_by(&self, sym: &Sym, made: &[Made], model: &str, lets: &mut usize) -> Option<Call> {
        let way = made
            .iter()
            .find(|m| m.entity == *sym && value_of(model, &m.flag).as_deref() == Some("true"))?;
        let args = way
            .params
            .iter()
            .map(|p| self.render(p, model))
            .collect::<Option<Vec<_>>>()?;
        *lets += 1;
        let entity = way.call.split('.').next().unwrap_or(&way.call);
        let variable = format!("{}{}", lower_first(entity), lets);
        Some(Call {
            action: way.call.clone(),
            arguments: way
                .names
                .iter()
                .zip(&args)
                .map(|(name, value)| ExampleValue {
                    name: name.clone(),
                    value: value.clone(),
                })
                .collect(),
            text: format!("let {variable} := {}({})", way.call, args.join(", ")),
        })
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
/// implies test`.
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
    /// `field is none` (true) or `not (field is none)` (false).
    Unset(usize, bool),
    /// `term op number`, where `term` is an `Int` the invariants of the
    /// aggregate write (a sum, a count), by its index among the terms.
    Term(usize, &'static str, i64),
    /// `field op term`.
    FieldTerm(usize, &'static str, usize),
    /// A `Bool` term the invariants write (`lines |> all(...)`), or `not`
    /// it.
    Holds(usize, bool),
    /// A part of what the solver found to rule the example out (SPEC.md
    /// §7.47.4).
    Lemma(Lemma),
}

/// A term the invariants of an aggregate write, over its fields only: an
/// expression, and how Entia writes it.
#[derive(Clone, Debug)]
struct Term {
    expr: Expr,
    text: String,
}

/// What the helpers are made of.
struct Forms {
    terms: Vec<Term>,
}

/// An aggregate between two steps with the terms of `Forms` worked out
/// on it once each.
struct At<'s> {
    state: &'s State,
    values: Vec<Option<Sym>>,
}

impl<'s> At<'s> {
    fn new(state: &'s State) -> At<'s> {
        At {
            state,
            values: Vec::new(),
        }
    }
}

impl Candidate {
    fn term(
        &self,
        unit: &mut Unit<'_>,
        aggregate: &Aggregate,
        forms: &Forms,
        at: &mut At<'_>,
    ) -> Option<String> {
        let state = at.state;
        let int = |f: usize| match &state.fields[f] {
            Sym::Int(t) => t.clone(),
            other => unreachable!("an Int field is {other:?}"),
        };
        let number = |n: i64| match n < 0 {
            true => format!("(- {})", n.unsigned_abs()),
            false => n.to_string(),
        };
        let mut value = |unit: &mut Unit<'_>, k: usize| {
            if at.values.len() <= k {
                at.values.resize(k + 1, None);
            }
            if at.values[k].is_none() {
                let env = Env {
                    params: state.fields.clone(),
                    lets: Vec::new(),
                    function: None,
                };
                at.values[k] = Some(unit.eval(&env, &forms.terms[k].expr, None));
            }
            at.values[k].clone().expect("worked out")
        };
        let test = match &self.test {
            Test::Number(f, op, n) => format!("({op} {} {})", int(*f), number(*n)),
            Test::Fields(f, op, g) => format!("({op} {} {})", int(*f), int(*g)),
            Test::Flag(f, value) => match &state.fields[*f] {
                Sym::Bool(t) if *value => t.clone(),
                Sym::Bool(t) => format!("(not {t})"),
                other => unreachable!("a Bool field is {other:?}"),
            },
            Test::Unset(f, none) => match &state.fields[*f] {
                Sym::Option { some, .. } if *none => format!("(not {some})"),
                Sym::Option { some, .. } => some.clone(),
                other => unreachable!("an option field is {other:?}"),
            },
            Test::Term(k, op, n) => match value(unit, *k) {
                Sym::Int(t) => format!("({op} {t} {})", number(*n)),
                _ => return None,
            },
            Test::FieldTerm(f, op, k) => match value(unit, *k) {
                Sym::Int(t) => format!("({op} {} {t})", int(*f)),
                _ => return None,
            },
            Test::Holds(k, truth) => match value(unit, *k) {
                Sym::Bool(t) if *truth => t,
                Sym::Bool(t) => format!("(not {t})"),
                _ => return None,
            },
            Test::Lemma(lemma) => {
                let (parts, _) = any::flat_state(aggregate, state)?;
                any::instantiate(&lemma.smt, &parts)?
            }
        };
        Some(match self.states {
            Some((d, s)) => format!("(=> (= {} {s}) {test})", state.tags[d]),
            None => test,
        })
    }

    /// Whether `other` is this comparison with `=` in place of `>=` or
    /// `<=`.
    fn equal_twin(&self, other: &Candidate) -> bool {
        if self.states != other.states {
            return false;
        }
        let ordered = |op: &str| op == ">=" || op == "<=";
        match (&self.test, &other.test) {
            (Test::Number(f, o, n), Test::Number(g, "=", m)) => ordered(o) && f == g && n == m,
            (Test::Fields(f, o, a), Test::Fields(g, "=", b)) => ordered(o) && f == g && a == b,
            (Test::Term(t, o, n), Test::Term(u, "=", m)) => ordered(o) && t == u && n == m,
            (Test::FieldTerm(f, o, t), Test::FieldTerm(g, "=", u)) => {
                ordered(o) && f == g && t == u
            }
            _ => false,
        }
    }

    /// As Entia writes it.
    fn text(&self, aggregate: &Aggregate, forms: &Forms) -> String {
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
            Test::Unset(f, true) => format!("{} is none", field(*f)),
            Test::Unset(f, false) => format!("not ({} is none)", field(*f)),
            Test::Term(k, o, n) => format!("{} {} {n}", forms.terms[*k].text, op(o)),
            Test::FieldTerm(f, o, k) => format!("{} {} {}", field(*f), op(o), forms.terms[*k].text),
            Test::Holds(k, true) => forms.terms[*k].text.clone(),
            Test::Holds(k, false) => format!("not ({})", forms.terms[*k].text),
            Test::Lemma(lemma) => lemma.text.clone(),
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

/// Every object of the run form's JSON (SPEC.md §11.3) inside `value`.
fn objects<'v>(
    value: &'v serde_json::Value,
    out: &mut Vec<&'v serde_json::Map<String, serde_json::Value>>,
) {
    match value {
        serde_json::Value::Object(map) => {
            out.push(map);
            for v in map.values() {
                objects(v, out);
            }
        }
        serde_json::Value::Array(items) => {
            for v in items {
                objects(v, out);
            }
        }
        _ => {}
    }
}

/// The run form of `value` as JSON.
fn json(value: &impl serde::Serialize) -> serde_json::Value {
    serde_json::to_value(value).unwrap_or(serde_json::Value::Null)
}

/// The numbers the aggregate's invariants and steps are written with, and
/// 0 and 1.
fn numbers(aggregate: &Aggregate) -> Vec<i64> {
    let written = json(&(&aggregate.rules, &aggregate.run_steps));
    let mut all = Vec::new();
    objects(&written, &mut all);
    let mut out = vec![0, 1];
    for n in all.iter().filter_map(|o| o.get("int")?.as_i64()) {
        if !out.contains(&n) && n.unsigned_abs() <= 1_000_000 && out.len() < 8 {
            out.push(n);
        }
    }
    out
}

/// The fields the helpers are about: those the invariant reads.
fn read_fields(aggregate: &Aggregate, goal: &RuleAt) -> Vec<usize> {
    let fields = aggregate.fields.len();
    let mut out = Vec::new();
    let mut all = Vec::new();
    let rule = json(&aggregate.rules[goal.rule].expr);
    objects(&rule, &mut all);
    for k in all.iter().filter_map(|o| o.get("param")?.as_u64()) {
        out.push(k as usize);
    }
    out.retain(|&k| k < fields);
    out.sort_unstable();
    out.dedup();
    out
}

/// Whether `e` reads only the fields of the aggregate (parameters below
/// `fields`) and no `let`.
fn over_fields(e: &Expr, fields: usize) -> bool {
    let mut all = Vec::new();
    let json = json(e);
    objects(&json, &mut all);
    all.iter().all(|o| {
        o.get("param")
            .and_then(|p| p.as_u64())
            .is_none_or(|p| (p as usize) < fields)
            && !o.contains_key("let")
    })
}

/// The parts of an expression, as far as the terms of helpers go.
fn parts(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::At { of, .. }
        | Expr::Some(of)
        | Expr::Not(of)
        | Expr::Neg { of, .. }
        | Expr::ListCount(of)
        | Expr::IsNone(of)
        | Expr::Held(of)
        | Expr::Length(of) => vec![of],
        Expr::Arith { left, right, .. }
        | Expr::Order { left, right, .. }
        | Expr::Equal { left, right, .. } => vec![left, right],
        Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => vec![a, b],
        Expr::Else { of, otherwise, .. } => vec![of, otherwise],
        Expr::Call { args, .. } => args.iter().collect(),
        _ => Vec::new(),
    }
}

/// Without the marks of places.
fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::At { of, .. } => bare(of),
        other => other,
    }
}

/// The type a term is, `Int` or `Bool`; `None` for others.
fn term_type(program: &Program, e: &Expr) -> Option<bool> {
    match bare(e) {
        Expr::ListCount(_) => Some(false),
        Expr::Arith { dec: false, .. } => Some(false),
        Expr::Call { function, .. } => match &program.functions[*function].result {
            Ty::Int => Some(false),
            Ty::Bool => Some(true),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a term is worth a helper: it reads a list or calls a function.
fn rich(e: &Expr) -> bool {
    match bare(e) {
        Expr::ListCount(_) | Expr::Call { .. } => true,
        other => parts(other).into_iter().any(rich),
    }
}

/// How Entia writes `e`, its parameters called `names`; `None` for what
/// this does not write.
fn expr_text(program: &Program, names: &[String], e: &Expr) -> Option<String> {
    let inner = |e: &Expr| -> Option<String> {
        let text = expr_text(program, names, e)?;
        Some(match bare(e) {
            Expr::Arith { .. }
            | Expr::Order { .. }
            | Expr::Equal { .. }
            | Expr::And(..)
            | Expr::Or(..)
            | Expr::Implies(..)
            | Expr::Not(_)
            | Expr::IsNone(_) => format!("({text})"),
            _ => text,
        })
    };
    Some(match bare(e) {
        Expr::Bool(b) => b.to_string(),
        Expr::Int(n) => n.to_string(),
        Expr::Dec(d) => d.clone(),
        Expr::Param(k) => names.get(*k)?.clone(),
        Expr::Neg { of, .. } => format!("-{}", inner(of)?),
        Expr::Arith {
            op, left, right, ..
        } => {
            let op = match op {
                ArithOp::Add => "+",
                ArithOp::Sub => "-",
                ArithOp::Mul => "*",
            };
            format!("{} {op} {}", inner(left)?, inner(right)?)
        }
        Expr::Order {
            op, left, right, ..
        } => {
            let op = match op {
                OrderOp::Lt => "<",
                OrderOp::Le => "<=",
                OrderOp::Gt => ">",
                OrderOp::Ge => ">=",
            };
            format!("{} {op} {}", inner(left)?, inner(right)?)
        }
        Expr::Equal { left, right, .. } => format!("{} = {}", inner(left)?, inner(right)?),
        Expr::Not(of) => format!("not {}", inner(of)?),
        Expr::And(a, b) => format!("{} and {}", inner(a)?, inner(b)?),
        Expr::Or(a, b) => format!("{} or {}", inner(a)?, inner(b)?),
        Expr::Implies(a, b) => format!("{} implies {}", inner(a)?, inner(b)?),
        Expr::ListCount(of) => format!("count({})", expr_text(program, names, of)?),
        Expr::IsNone(of) => format!("{} is none", expr_text(program, names, of)?),
        Expr::EntityField { of, entity, field } => {
            let decl = program.entities.iter().find(|d| &d.name == entity)?;
            format!("{}.{}", inner(of)?, decl.fields.get(*field)?.name)
        }
        Expr::Call { function, args } => {
            let callee = &program.functions[*function];
            let name = &callee.name;
            let base: String = name
                .chars()
                .take_while(|c| *c != '<' && *c != '(')
                .collect();
            // `sum<CartLine, Int>(Cart.aggregate.lambda1)`: a function
            // given a lambda, written `list |> sum(lambda line => ...)`.
            if let Some(open) = name.rfind(">(") {
                let given = name.get(open + 2..name.len() - 1)?;
                let lambda = program.functions.iter().find(|f| f.name == given)?;
                let ([list], [param], [FnStmt::Return(body)]) = (
                    args.as_slice(),
                    lambda.params.as_slice(),
                    lambda.body.as_slice(),
                ) else {
                    return None;
                };
                let body = expr_text(program, std::slice::from_ref(&param.name), body)?;
                format!(
                    "{} |> {base}(lambda {} => {body})",
                    expr_text(program, names, list)?,
                    param.name
                )
            } else if name.contains('(') || name.contains('.') {
                return None;
            } else {
                let args: Vec<String> = args
                    .iter()
                    .map(|a| expr_text(program, names, a))
                    .collect::<Option<_>>()?;
                format!("{base}({})", args.join(", "))
            }
        }
        _ => return None,
    })
}

/// The `Int` and `Bool` terms over the aggregate's fields that its
/// invariants write and that read a list or call a function (`count(lines)`,
/// `lines |> sum(lambda line => line.price)`, `lines |> all(...)`), and the
/// count of each of its lists.
fn written_terms(program: &Program, aggregate: &Aggregate) -> Vec<Term> {
    let fields = aggregate.fields.len();
    let names: Vec<String> = aggregate.fields.iter().map(|f| f.name.clone()).collect();
    let mut out: Vec<Term> = Vec::new();
    let mut push = |expr: &Expr| {
        let Some(text) = expr_text(program, &names, expr) else {
            return;
        };
        if !out.iter().any(|t| t.text == text) {
            out.push(Term {
                expr: expr.clone(),
                text,
            });
        }
    };
    for (f, field) in aggregate.fields.iter().enumerate() {
        if matches!(field.ty, Ty::List(_)) {
            push(&Expr::ListCount(Box::new(Expr::Param(f))));
        }
    }
    fn walk<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
        out.push(e);
        for part in parts(e) {
            walk(part, out);
        }
    }
    for rule in &aggregate.rules {
        let mut all = Vec::new();
        walk(&rule.expr, &mut all);
        for e in all {
            if term_type(program, e).is_some() && rich(e) && over_fields(e, fields) {
                push(bare(e));
            }
        }
    }
    out
}

fn candidates(
    program: &Program,
    aggregate: &Aggregate,
    goal: &RuleAt,
    forms: &Forms,
    lemmas: &[Lemma],
) -> Vec<Candidate> {
    let read = read_fields(aggregate, goal);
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
    // The fields the invariant reads first, then the others.
    let mut order: Vec<usize> = read.clone();
    order.extend((0..aggregate.fields.len()).filter(|f| !read.contains(f)));
    order.retain(|&f| f != aggregate.key);
    let ints: Vec<usize> = order
        .iter()
        .copied()
        .filter(|&f| base(&types[f]) == Ty::Int)
        .collect();
    let flags: Vec<usize> = order
        .iter()
        .copied()
        .filter(|&f| base(&types[f]) == Ty::Bool)
        .collect();
    let options: Vec<usize> = order
        .iter()
        .copied()
        .filter(|&f| matches!(base(&types[f]), Ty::Option(_)))
        .collect();
    let numbers = numbers(aggregate);
    let mut tests = Vec::new();
    // What the solver found first: each is a whole helper.
    for lemma in lemmas {
        tests.push(Test::Lemma(lemma.clone()));
    }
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
    for &f in &options {
        tests.push(Test::Unset(f, true));
        tests.push(Test::Unset(f, false));
    }
    for (k, term) in forms.terms.iter().enumerate() {
        match term_type(program, &term.expr) {
            Some(true) => {
                tests.push(Test::Holds(k, true));
                tests.push(Test::Holds(k, false));
            }
            Some(false) => {
                for &n in &numbers {
                    for op in [">=", "<=", "="] {
                        tests.push(Test::Term(k, op, n));
                    }
                }
                for &f in &ints {
                    for op in [">=", "<=", "="] {
                        tests.push(Test::FieldTerm(f, op, k));
                    }
                }
            }
            None => {}
        }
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
            for test in tests.iter().filter(|t| !matches!(t, Test::Lemma(_))) {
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
#[allow(clippy::too_many_arguments)]
fn helper_unit<'p>(
    program: &'p Program,
    aggregate: &'p Aggregate,
    step: &'p ProofStep,
    forms: &Forms,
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
            let state = any::fresh_state(&mut unit, aggregate, "", &mut assumed);
            let mut at = At::new(&state);
            for (k, cand) in cands.iter().enumerate() {
                if !active[k] {
                    continue;
                }
                let Some(term) = cand.term(&mut unit, aggregate, forms, &mut at) else {
                    continue;
                };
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
/// none of which can be left out, or `None` when it is not proved.
fn core(script: &str, names: &[String]) -> Option<Vec<usize>> {
    let solver = z3::Solver::new();
    let params = crate::limits();
    if solver.set_params(&params).is_err() || solver.load_smtlib2(script.to_string()).is_err() {
        return None;
    }
    let literal = |k: usize| z3::ast::Bool::new_const(format!("use{k}"));
    let all: Vec<usize> = names
        .iter()
        .filter_map(|n| n.strip_prefix("use")?.parse().ok())
        .collect();
    let used = |with: &[usize]| -> Option<Vec<usize>> {
        let literals: Vec<z3::ast::Bool> = with.iter().map(|&k| literal(k)).collect();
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
    };
    let mut kept = used(&all)?;
    kept.sort_unstable();
    // The solver's core may hold more than it needs: leave each out in
    // turn while the proof stands.
    let mut k = 0;
    while k < kept.len() {
        let without: Vec<usize> = kept
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != k)
            .map(|(_, c)| *c)
            .collect();
        match used(&without) {
            Some(mut smaller) => {
                smaller.sort_unstable();
                kept = smaller;
            }
            None => k += 1,
        }
    }
    Some(kept)
}

/// Helper invariants with which `goal` is proved after `target` (SPEC.md
/// §7.47.2), as Entia writes them; `None` when there are none of the
/// forms tried. `lemmas`: what the solver found to rule the example out
/// (§7.47.4), tried first.
pub(super) fn helper(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    goal: &RuleAt,
    lemmas: &[Lemma],
) -> Option<Vec<String>> {
    let forms = Forms {
        terms: written_terms(program, aggregate),
    };
    let cands = candidates(program, aggregate, goal, &forms, lemmas);
    if cands.is_empty() {
        return None;
    }
    let mut active = vec![true; cands.len()];
    // The greatest set every step keeps: drop what a step can break until
    // nothing is dropped.
    let mut changed = true;
    while changed {
        changed = false;
        for step in &aggregate.run_steps {
            loop {
                let (mut unit, mut assumed, read, _) =
                    helper_unit(program, aggregate, step, &forms, &cands, &active, false);
                let mut after = Vec::new();
                let mut at = At::new(&read.after);
                for (k, cand) in cands.iter().enumerate() {
                    if !active[k] {
                        continue;
                    }
                    let Some(term) = cand.term(&mut unit, aggregate, &forms, &mut at) else {
                        active[k] = false;
                        changed = true;
                        continue;
                    };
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
                // Any model will do to drop helpers, though its sums are
                // not those of a list: dropping more keeps what is left a
                // set every step keeps.
                match solve(&unit.script(&assumed, &obligation)) {
                    Answer::Proved(..) => break,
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
    // `a = b` reads better than `a >= b`: where both are kept, the one
    // with `=` says all the other does, so only it is offered.
    for k in 0..cands.len() {
        if active[k] && (0..cands.len()).any(|j| active[j] && cands[k].equal_twin(&cands[j])) {
            active[k] = false;
        }
    }
    // The action with them, and which it needs: the simple forms alone
    // first, so that what the solver found is named only when they do not
    // do.
    let simple: Vec<bool> = active
        .iter()
        .zip(&cands)
        .map(|(a, c)| *a && !matches!(c.test, Test::Lemma(_)))
        .collect();
    let mut needed = needed_helpers(program, aggregate, target, goal, &forms, &cands, &simple)
        .or_else(|| needed_helpers(program, aggregate, target, goal, &forms, &cands, &active))?;
    needed.sort_unstable();
    let mut texts: Vec<String> = Vec::new();
    for k in needed {
        let text = cands[k].text(aggregate, &forms);
        if !texts.contains(&text) {
            texts.push(text);
        }
    }
    Some(texts)
}

/// The helpers among `active` that the proof of `goal` after `target`
/// needs, and those their own proofs need, until nothing more is; `None`
/// when they do not prove it.
fn needed_helpers(
    program: &Program,
    aggregate: &Aggregate,
    target: &ProofStep,
    goal: &RuleAt,
    forms: &Forms,
    cands: &[Candidate],
    active: &[bool],
) -> Option<Vec<usize>> {
    let needs = |step: &ProofStep, term: &dyn Fn(&mut Unit<'_>, &Read<'_>) -> Option<String>| {
        let (mut unit, assumed, read, names) =
            helper_unit(program, aggregate, step, forms, cands, active, true);
        let term = term(&mut unit, &read)?;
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
        Some(unit.rule_at(&read.env, &aggregate.rules, goal))
    })?;
    let mut next = 0;
    while next < needed.len() {
        let k = needed[next];
        next += 1;
        for step in aggregate.run_steps.iter().filter(|s| !s.create) {
            let more = needs(step, &|unit, read| {
                cands[k].term(unit, aggregate, forms, &mut At::new(&read.after))
            })?;
            for m in more {
                if !needed.contains(&m) {
                    needed.push(m);
                }
            }
        }
    }
    Some(needed)
}
