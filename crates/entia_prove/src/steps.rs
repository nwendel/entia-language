//! That every constructor and every change action keeps the invariants
//! (SPEC.md §7.44.3, §7.45.3): the body is a function from the aggregate
//! before it and the arguments to the aggregate after it, and is read as
//! every other function is.

use super::*;
use entia_check::core::Dimension;
use entia_check::run::OwnRule;
use entia_diagnostics::Call;

/// A constructor or a change action of an aggregate or an entity.
#[derive(Clone, Copy)]
pub(super) struct Step<'p> {
    /// Whose it is, by its index among the owners.
    pub(super) owner: usize,
    pub(super) create: bool,
    pub(super) function: &'p Function,
    /// Where it is declared; none for what stands for the constructors of
    /// one that has none.
    site: Option<Span>,
}

/// The constructors, then the change actions, of owner `index`.
pub(super) fn steps_of<'p>(program: &'p Proving<'p>, index: usize) -> Vec<Step<'p>> {
    let mut steps = all_steps(program, index);
    steps.retain(|s| s.site.is_some());
    steps
}

/// What makes an aggregate or an entity that has no constructor yet, in
/// every state it may start in: nothing calls it, but its rules over states
/// are to hold there.
pub(super) fn starts_of<'p>(program: &'p Proving<'p>, index: usize) -> Vec<Step<'p>> {
    let mut steps = all_steps(program, index);
    steps.retain(|s| s.site.is_none());
    steps
}

fn all_steps<'p>(program: &'p Proving<'p>, index: usize) -> Vec<Step<'p>> {
    let Some(bodies) = Owner::of(program, index).bodies else {
        return Vec::new();
    };
    (bodies.constructors(program).map(|f| (true, f)))
        .chain(bodies.actions.iter().map(|f| (false, f)))
        .map(|(create, function)| Step {
            owner: index,
            create,
            function,
            site: (bodies.places.iter())
                .find(|(name, _)| *name == function.name)
                .map(|(_, at)| *at),
        })
        .collect()
}

/// An invariant that is to hold after a step: of the aggregate or entity
/// itself, or of every entity of an owned list at any depth (`path`: the
/// fields of the lists to it).
#[derive(Clone)]
pub(super) struct Kept<'p> {
    /// Whose invariant it is.
    pub(super) owner: usize,
    pub(super) rule: &'p OwnRule,
    pub(super) path: Vec<usize>,
}

impl Kept<'_> {
    /// Whether `other` is the same invariant of the same entities.
    fn is(&self, other: &Kept<'_>) -> bool {
        std::ptr::eq(self.rule, other.rule) && self.path == other.path
    }
}

/// The invariants that hold of `owner` and all it owns.
pub(super) fn kept_by<'p>(program: &'p Proving<'p>, owner: usize) -> Vec<Kept<'p>> {
    fn walk<'p>(program: &'p Proving<'p>, at: usize, path: &[usize], out: &mut Vec<Kept<'p>>) {
        let owner = Owner::of(program, at);
        out.extend(owner.rules().iter().map(|rule| Kept {
            owner: at,
            rule,
            path: path.to_vec(),
        }));
        for (field, entity) in owner.lists(program) {
            let mut inner = path.to_vec();
            inner.push(field);
            walk(program, entity, &inner, out);
        }
    }
    let mut out = Vec::new();
    walk(program, owner, &[], &mut out);
    out
}

/// Whether anything is to be proved of the steps of `owner`.
pub(super) fn has_rules(program: &Proving<'_>, owner: usize) -> bool {
    !kept_by(program, owner).is_empty()
}

/// The example of a step that breaks a rule.
struct Shown {
    /// The names in it that are the state of a dimension.
    states: Vec<String>,
    values: Vec<ExampleValue>,
    /// The script it breaks, and the model that does.
    asked: (String, String),
}

/// An entity on the way to the one a goal is about, as an example shows it.
struct Around {
    /// The names of the lists to it.
    list: String,
    item: Sym,
    /// It is the one the goal is about.
    own: bool,
    /// The constant that says whether it was there before the step.
    there: String,
}

/// A step read in a unit: what it is given, and the aggregate after it.
#[derive(Clone)]
pub(super) struct Read {
    pub(super) params: Vec<Sym>,
    pub(super) after: Sym,
    /// An action it calls, or a call before that, left it so: the
    /// invariants hold after it (SPEC.md §7.13.5).
    pub(super) kept: bool,
}

impl Step<'_> {
    /// Its name, without that of what it is of.
    pub(super) fn name(&self) -> &str {
        self.function.name.rsplit('.').next().unwrap_or_default()
    }

    /// Whether it is written in the program: what stands for the
    /// constructors of one that has none is not.
    pub(super) fn declared(&self) -> bool {
        self.site.is_some()
    }
}

impl<'p> Unit<'p> {
    /// Some values for the parameters of `step`, called what `name` makes
    /// of their names; the aggregate before it is `before`, where given.
    /// That they are valid goes to `assumed`.
    pub(super) fn step_params(
        &mut self,
        step: &Step<'p>,
        before: Option<Sym>,
        name: &dyn Fn(&str) -> String,
        show: bool,
        assumed: &mut Vec<String>,
    ) -> Vec<Sym> {
        let arguments = usize::from(!step.create);
        let types = &step.function.refined.params;
        let mut params = Vec::new();
        if !step.create {
            params.push(before.unwrap_or_else(|| {
                // Its fields by their names, told apart from a parameter
                // of the same name.
                let whole = self.any_owner(
                    step.owner,
                    &|part| match taken(step, part) {
                        true => name(&format!("{part} before")),
                        false => name(part),
                    },
                    show,
                );
                let whole = self.input(
                    &Ty::EntityRef(self.owner(step.owner).name.to_string()),
                    whole,
                );
                self.valid_owner(&whole, assumed);
                whole
            }));
        }
        let given = step.function.params.iter().zip(types).enumerate();
        for (k, (param, ty)) in given.skip(arguments) {
            let value = self.any(ty, &name(&param.name), show);
            let value = self.input(ty, value);
            self.valid_param(step.function, k, &value, assumed);
            params.push(value);
        }
        params
    }

    /// Reads the body of `step` on `params`: what the checks it passed say
    /// goes to `assumed`.
    pub(super) fn read_step(
        &mut self,
        step: &Step<'p>,
        params: Vec<Sym>,
        assumed: &mut Vec<String>,
    ) -> Read {
        let mut env = Env {
            params,
            lets: vec![None; step.function.let_types.len()],
            function: Some(step.function),
            runs: false,
        };
        let outer = std::mem::take(&mut self.passed);
        let known = std::mem::take(&mut self.known);
        if !step.create {
            self.known.push(env.params[0].clone());
        }
        let returned = self.alone(|unit| unit.block(&mut env, &step.function.body, None));
        assumed.append(&mut self.passed);
        self.passed = outer;
        self.known = known;
        let returned = returned.expect("a body gives the aggregate");
        Read {
            kept: self.left.contains(&returned.value),
            after: returned.value,
            params: env.params,
        }
    }

    /// That `kept` holds of `whole`.
    pub(super) fn kept_holds(&mut self, kept: &Kept<'_>, whole: &Sym) -> String {
        let Sym::Entity { entity, .. } = whole else {
            unreachable!("an aggregate, not {whole:?}")
        };
        let holds = everywhere(self.program, *entity, &kept.path, &kept.rule.expr);
        let env = Env {
            params: vec![whole.clone()],
            lets: Vec::new(),
            function: None,
            runs: false,
        };
        self.boolean(&env, &holds, None)
    }

    /// That `kept`, the invariant `at` of those that a step is to keep, holds
    /// after the step read as `read`.
    fn kept_goal(
        &mut self,
        program: &Proving<'_>,
        kept: &Kept<'_>,
        at: usize,
        read: &Read,
    ) -> Obligation {
        Obligation {
            site: at,
            goal: Goal::Invariant {
                value: Owner::of(program, kept.owner).name.to_string(),
                name: kept.rule.name.clone(),
            },
            path: Vec::new(),
            term: self.kept_holds(kept, &read.after),
            approximate: self.approximate,
            aside: false,
            called_with: None,
        }
    }

    /// The names among those shown that are the state of a dimension.
    pub(super) fn shown_states(&self) -> Vec<String> {
        (self.shown.iter())
            .filter(|(c, _)| self.state_tags.iter().any(|(tag, _)| tag == c))
            .map(|(_, name)| name.clone())
            .collect()
    }

    /// A shown constant for the state of a dimension, `tag`.
    pub(super) fn probe_state(
        &mut self,
        dim: &Dimension,
        tag: &str,
        name: &str,
        assumed: &mut Vec<String>,
    ) {
        let shown = self.state_tag(dim, name, true);
        assumed.push(format!("(= {shown} {tag})"));
    }

    /// An example of a goal about the entities of owned lists that can be
    /// false (SPEC.md §7.45.5): the goal is asked again of the entity at a
    /// position of each list on the way, so that a model says which
    /// entity breaks the rule. Shown are the aggregate and the arguments,
    /// the entity before the action, and of the entities around it what
    /// the goal reads; of more than six values, those the goal reads
    /// first, then the entity's. With the names among them that are a
    /// state. `None` when that gives no model.
    fn entity_example(
        &mut self,
        read: &Read,
        kept: &Kept<'_>,
        assumed: &[String],
    ) -> Option<Shown> {
        let mut assumed = assumed.to_vec();
        // The entity at a position of the list, before and after.
        let (mut was, mut is) = (read.params[0].clone(), read.after.clone());
        // How many entities each owned list of the aggregate has before.
        let Sym::Entity { entity, fields, .. } = &was else {
            unreachable!("the aggregate before the step is the first parameter")
        };
        let counts: Vec<String> = (self.owner(*entity).lists(self.program).iter())
            .map(|(f, _)| Self::count(&fields[*f]))
            .collect();
        let mut names = Vec::new();
        let mut around = Vec::new();
        for (depth, field) in kept.path.iter().enumerate() {
            let (Sym::Entity { entity, fields, .. }, Sym::Entity { fields: made, .. }) =
                (&was, &is)
            else {
                unreachable!("an item of an owned list is {was:?}")
            };
            let decl = &self.owner(*entity).fields[*field];
            let Ty::List(element) = &decl.ty else {
                unreachable!("an owned list is {:?}", decl.ty)
            };
            names.push(decl.name.clone());
            let position = self.constant(&format!("position {depth}"), "Int", None);
            let count = Self::count(&made[*field]);
            assumed.push(format!("(and (<= 0 {position}) (< {position} {count}))"));
            // What the action puts in was not there before.
            let there = self.constant(&format!("there {depth}"), "Bool", None);
            let earlier = Self::count(&fields[*field]);
            assumed.push(format!("(= {there} (< {position} {earlier}))"));
            let before = self.by_position(&fields[*field].clone())?;
            let after = self.by_position(&made[*field].clone())?;
            was = self.item_at(before, element, &position);
            is = self.item_at(after, element, &position);
            around.push(Around {
                list: names.join("."),
                item: was.clone(),
                own: depth + 1 == kept.path.len(),
                there,
            });
        }
        let goal = self.rule_on(kept.rule, &is);
        self.entity_model(kept, assumed, goal, around, &counts)
    }

    /// The values of a model of the assumptions where `goal` is false,
    /// with those of the entities `around`.
    fn entity_model(
        &mut self,
        kept: &Kept<'_>,
        mut assumed: Vec<String>,
        goal: String,
        around: Vec<Around>,
        counts: &[String],
    ) -> Option<Shown> {
        // The constants the goal reads.
        let mut read: Vec<String> = names_in(&goal).into_iter().map(String::from).collect();
        let own_from = self.shown.len();
        // What is shown of each, and whether it was there.
        let mut of_each = Vec::new();
        for Around {
            list,
            item,
            own,
            there,
        } in around
        {
            let from = self.shown.len();
            let Sym::Entity {
                entity,
                fields,
                tags,
                ..
            } = item
            else {
                unreachable!("an item of an owned list is an entity")
            };
            let owner = self.owner(entity);
            let owned = owner.lists(self.program);
            let parts = (owner.fields.iter().zip(fields).enumerate())
                .filter(|(k, _)| *k != owner.key && !owned.iter().any(|(f, _)| f == k))
                .map(|(_, (f, sym))| (&f.name, sym, None))
                .chain(
                    (owner.dims.iter().zip(tags)).map(|(d, tag)| (&d.name, Sym::Int(tag), Some(d))),
                );
            for (part, sym, dim) in parts {
                let (consts, facts) = (self.shown.len(), assumed.len());
                let name = format!("{list}.{part}");
                match (dim, &sym) {
                    (Some(dim), Sym::Int(tag)) => self.probe_state(dim, tag, &name, &mut assumed),
                    _ => self.probe(&sym, &name, &mut assumed),
                }
                // Each is `(= constant term)`.
                let reads = assumed[facts..].iter().any(|fact| {
                    fact.split_once("| ")
                        .and_then(|(_, term)| term.strip_suffix(')'))
                        .is_some_and(|term| goal.contains(term))
                });
                if !own && !reads {
                    self.shown.truncate(consts);
                    continue;
                }
                if reads {
                    read.extend(self.shown[consts..].iter().map(|(c, _)| c.clone()));
                }
            }
            let shown = self.shown[from..].iter().map(|(c, _)| c.clone());
            of_each.push((there, shown.collect::<Vec<_>>()));
        }
        let obligation = Obligation {
            site: 0,
            goal: Goal::Invariant {
                value: self.owner(kept.owner).name.to_string(),
                name: kept.rule.name.clone(),
            },
            path: Vec::new(),
            term: goal,
            approximate: false,
            aside: false,
            called_with: None,
        };
        let script = self.script(usize::MAX, &assumed, &obligation);
        let Answer::Broken(model) = solve_sums(&script, &self.sums) else {
            return None;
        };
        let model = self.inputs.told(&model);
        for (there, shown) in of_each {
            if model_value(&model, &there) == Some("false") {
                self.shown.retain(|(c, _)| !shown.contains(c));
            }
        }
        // An owned list is not shown. Those the goal reads come first, then
        // the entity's, all in the order they are shown.
        let entity = self.shown[own_from..].to_vec();
        self.shown
            .retain(|(c, _)| !counts.contains(c) && model_value(&model, c).is_some());
        let mut order: Vec<usize> = (0..self.shown.len()).collect();
        order.sort_by_key(|k| {
            let shown = &self.shown[*k];
            (!read.contains(&shown.0), !entity.contains(shown))
        });
        order.truncate(MOST_SHOWN);
        let mut k = 0;
        self.shown.retain(|_| {
            k += 1;
            order.contains(&(k - 1))
        });
        Some(Shown {
            states: self.shown_states(),
            values: self.example(&model),
            asked: (script, model),
        })
    }
}

/// That `rule`, on parameter 0, holds of every entity down the lists `path`
/// of owner `owner`; of the owner itself where there are none.
pub(super) fn everywhere(program: &Proving<'_>, owner: usize, path: &[usize], rule: &Expr) -> Expr {
    let Some((field, rest)) = path.split_first() else {
        return rule.clone();
    };
    let entity = Owner::of(program, owner).list(program, *field);
    every_item(
        program,
        owner,
        *field,
        everywhere(program, entity, rest, rule),
    )
}

/// That `holds`, on parameter 0, is true of every entity of the list
/// `field` of owner `owner`, parameter 0.
pub(super) fn every_item(program: &Proving<'_>, owner: usize, field: usize, holds: Expr) -> Expr {
    let at = Owner::of(program, owner);
    let entity = Owner::of(program, at.list(program, field));
    let list = Expr::EntityField {
        of: Box::new(Expr::Param(0)),
        entity: at.name.to_string(),
        field,
    };
    Expr::of_every_entity(list, entity.name, holds)
}

/// Whether a parameter of `step` has the name `name`.
pub(super) fn taken(step: &Step<'_>, name: &str) -> bool {
    step.function.params.iter().any(|p| p.name == name)
}

/// How many values an example shows at most.
const MOST_SHOWN: usize = 6;

/// Proves that one constructor or one change action keeps the invariants
/// (SPEC.md §7.44.3): for every aggregate that keeps its invariants before
/// the step and every argument, each holds after it. One over states that is
/// not proved, and that a run breaks with this step, is `E0300` with that
/// run (§7.8); else it is `E0310` with the values before the step that break
/// it, or `E0311` when it is neither proved nor shown broken.
pub(super) fn prove_step<'p>(program: &'p Proving<'p>, step: &Step<'p>, out: &mut Vec<Diagnostic>) {
    let settled = settled_in(program, step);
    if settled.len() == kept_by(program, step.owner).len() {
        return;
    }
    let mut told = Vec::new();
    prove_step_as(program, step, &settled, false, &mut told);
    // What holds after the actions it calls is proved where it calls them,
    // and hides examples from the solver when it is read here too.
    let open = |d: &Diagnostic| d.code == Code::CannotProve.id();
    if told.iter().any(open) && calls_action(&step.function.body) {
        let mut again = Vec::new();
        certify::aside(|| prove_step_as(program, step, &settled, true, &mut again));
        for d in told.iter_mut().filter(|d| open(d)) {
            let rule = |d: &Diagnostic| d.rule.as_ref().map(|r| (r.name.clone(), r.of.clone()));
            let same = |a: &&Diagnostic| {
                [Code::RuleBroken.id(), Code::InvariantViolated.id()].contains(&a.code)
                    && rule(a) == rule(d)
            };
            if let Some(shown) = again.iter().find(same) {
                *d = shown.clone();
            }
        }
    }
    out.append(&mut told);
}

/// Whether a body calls an action, at any depth.
fn calls_action(body: &[FnStmt]) -> bool {
    body.iter().any(|s| match s {
        FnStmt::Check { need, .. } => matches!(need.what, Needed::Kept { .. }),
        s => s.blocks().into_iter().any(calls_action),
    })
}

/// `prove_step` of the invariants that are not `settled`; `unkept` reads the actions called without that the
/// invariants hold after them.
fn prove_step_as<'p>(
    program: &'p Proving<'p>,
    step: &Step<'p>,
    settled: &[Kept<'_>],
    unkept: bool,
    out: &mut Vec<Diagnostic>,
) {
    let begun = || {
        let mut unit = Unit::new(program, &[]);
        unit.unkept = unkept;
        let mut assumed = Vec::new();
        let params = unit.step_params(step, None, &|n| n.to_string(), true, &mut assumed);
        (unit, params, assumed)
    };
    let (mut unit, params, mut assumed) = begun();
    let read = unit.read_step(step, params, &mut assumed);
    // The step read with its calls compared, where something is not proved without.
    let mut compared = None;
    let acting = Owner::of(program, step.owner);
    let when = match step.site {
        Some(_) => format!("after `{}.{}`", acting.name, step.name()),
        None => "in the states it starts in".to_string(),
    };
    let mut left = reach::Left::new();
    let mut runs = None;
    let types = &step.function.refined.params;
    // What finding the parts that break the rules may still take.
    let mut steps = decided::STEPS;
    // The error `diagnostic`, that `kept` is broken when the step is given `given`, at
    // the part that breaks it (SPEC.md §10.4).
    let mut pointed = |kept: &Kept<'_>, given: &[Given], diagnostic: Diagnostic| {
        let Some(rule) = diagnostic.rule.clone().filter(|_| step.site.is_some()) else {
            return diagnostic;
        };
        let asked = Asked {
            site: usize::MAX,
            of_call: false,
            rule: &rule,
            kept: Some(decided::Kept {
                holds: &kept.rule.expr,
                path: &kept.path,
            }),
        };
        let body = decided::Body::Function(step.function);
        decided::pointed(program, body, given, asked, diagnostic, &mut steps)
    };
    let all = kept_by(program, step.owner);
    for kept in asked(program, step, &read) {
        let at = all.iter().position(|k| k.is(&kept)).expect("one of them");
        if settled.iter().any(|s| s.is(&kept)) {
            continue;
        }
        // Without a constructor nothing is known of the data it starts with.
        if step.site.is_none() && kept.rule.data {
            continue;
        }
        let owner = Owner::of(program, kept.owner);
        let name = &kept.rule.name;
        // What stands for a constructor is declared nowhere.
        let (path, site) = match step.site {
            Some(site) => (&step.function.path, site),
            None => (&kept.rule.path, kept.rule.at),
        };
        let obligation = unit.kept_goal(program, &kept, at, &read);
        let rule = Rule {
            kind: "invariant",
            name: name.clone(),
            of: owner.name.to_string(),
        };
        let what = format!("the invariant `{name}` of `{}`", owner.name);
        // What the lists that the rule compares have in common (SPEC.md §7.46.14).
        unit.settle_merges(&|_| &assumed[..], path, site);
        let script = unit.script(usize::MAX, &assumed, &obligation);
        // What is read of the body may be less than what a run makes: an example is
        // shown when a run breaks the rule too (SPEC.md §7.46.15).
        let run_on = !unit.reads_all(&obligation, &script);
        let mut run = None;
        let first = unit.proved_first(usize::MAX, &script, &[&assumed[..], &obligation.path]);
        let first = first.map(|(used, proved)| Answer::Proved(used, Some(proved)));
        let answer = match first.unwrap_or_else(|| solve_sums(&script, &unit.sums)) {
            answer @ (Answer::Broken(_) | Answer::Unknown) if run_on => {
                let runs = runs.get_or_insert_with(|| runs_of(program, step, unkept, &unit));
                let found =
                    (runs.short(&obligation, example::SHORT.len())).or_else(|| match answer {
                        Answer::Broken(_) => runs.of_solver(&unit.sums, &script, &obligation),
                        _ => None,
                    });
                match found {
                    Some(found) => {
                        run = Some(found.run);
                        Answer::Broken(found.model)
                    }
                    None => Answer::Unknown,
                }
            }
            Answer::Unknown if unit.goes_on_reading() => {
                let runs = runs.get_or_insert_with(|| runs_of(program, step, unkept, &unit));
                match runs.short(&obligation, example::SHORTEST) {
                    Some(found) => {
                        run = Some(found.run);
                        Answer::Broken(found.model)
                    }
                    None => Answer::Unknown,
                }
            }
            answer => {
                let goal = (usize::MAX, &assumed[..], &obligation);
                unit.that_ends(&OnceCell::new(), goal, answer)
            }
        };
        // The same function on equal values gives the same (SPEC.md §7.43.5).
        let again = (matches!(answer, Answer::Unknown) && unit.calls_again()).then(|| {
            let (compared, read) = compared.get_or_insert_with(|| {
                let (unit, params, mut assumed) = begun();
                let mut compared = Compared::new(unit, Assumed::only(Vec::new()));
                let read = compared.unit.read_step(step, params, &mut assumed);
                compared.assumed = Assumed::only(assumed);
                (compared, read)
            });
            let obligation = compared.unit.kept_goal(program, &kept, at, read);
            compared.of(&obligation)
        });
        let answer = match again.flatten() {
            Some((used, proved)) => Answer::Proved(used, Some(proved)),
            None => answer,
        };
        if !matches!(answer, Answer::Proved(..)) && !kept.rule.data {
            let last = (step.site.is_some()).then(|| format!("{}.{}", acting.name, step.name()));
            let mut tried = (program.broken.iter())
                .filter(|b| {
                    (&b.of[..], &b.rule) == (owner.name, name) && b.run.last() == last.as_ref()
                })
                .filter_map(|b| reach::replayed(program, b, step, &kept));
            if let Some(run) = tried.next() {
                let given = run.given.clone();
                out.push(pointed(
                    &kept,
                    &given,
                    violated(program, step, &kept, rule, run),
                ));
                continue;
            }
        }
        let model = match answer {
            Answer::Proved(used, proved) => {
                let script = proved.unwrap_or(script);
                let after = format!("{what}, {when}");
                certify::record(path, site, &after, Some(&rule), &script);
                if fragile(used) {
                    out.push(fragile_warning(path, site, used, rule));
                }
                continue;
            }
            Answer::Broken(model) => model,
            // No example, but a missing invariant may still be found.
            Answer::Unknown => {
                let helpers = match step.create {
                    true => None,
                    false => reach::helper(program, step, &kept, &[], &mut left),
                };
                let how = match &helpers {
                    Some(helpers) => format!("{} this action is proved", among(helpers)),
                    None if step.create => {
                        "give the parameters types whose rules make it true".to_string()
                    }
                    None => "state what makes it true in a `requires` of the action, in \
                             another invariant of the aggregate or, where a loop changes it, in \
                             the `invariants` of the loop"
                        .to_string(),
                };
                let message = format!("cannot prove that {what} holds {when}; {how}");
                let mut diagnostic = Diagnostic::new(Code::CannotProve, path, site, message)
                    .with_rule(rule, Vec::new());
                diagnostic.suggested = helpers.unwrap_or_default();
                out.push(diagnostic);
                continue;
            }
        };
        // Where a run was looked for, the example is of that.
        let (unit, read, script) = match &run {
            None => (&unit, &read, script),
            Some(run) => {
                let script =
                    (run.unit).script(usize::MAX, run.assumed.at(usize::MAX), &run.goals[at].1);
                (
                    &run.unit,
                    run.step.as_ref().expect("a step was read"),
                    script,
                )
            }
        };
        let broken = |message: String, example: String, values: Vec<ExampleValue>| {
            let mut diagnostic = Diagnostic::new(Code::RuleBroken, path, site, message);
            if !example.is_empty() {
                diagnostic = diagnostic.with_found(example);
            }
            diagnostic.with_rule(rule.clone(), values)
        };
        let ahead_of = |example: &str| match example.is_empty() {
            true => String::new(),
            false => format!(" when {example}"),
        };
        if step.create {
            let (values, example) = described(&unit.shown_states(), unit.example(&model));
            let ahead = ahead_of(&example);
            let message = format!("{what} does not hold {when}{ahead}");
            let given = unit.values((&script, &model), types, &read.params);
            out.push(pointed(&kept, &given, broken(message, example, values)));
            continue;
        }
        // An action's example starts from an aggregate no run may make:
        // show a run that breaks it, or what rules it out (SPEC.md §7.47).
        let search = match reach::search(program, step, &kept) {
            reach::Search::Run(run) if run.path.is_some() => {
                let given = run.given.clone();
                out.push(pointed(
                    &kept,
                    &given,
                    violated(program, step, &kept, rule, run),
                ));
                continue;
            }
            search => search,
        };
        // The entities of an owned list: a run that breaks the invariant of
        // one of them (SPEC.md §7.47.5).
        if !kept.path.is_empty()
            && let reach::Search::Run(run) = search
        {
            let calls: Vec<String> = run.calls.iter().map(Call::shown).collect();
            let mut diagnostic = broken(
                format!(
                    "{what} does not hold {when} for an entity of `{}`; this run gets \
                     there: {}",
                    acting.name,
                    calls.join(", "),
                ),
                String::new(),
                Vec::new(),
            );
            diagnostic.calls = run.calls;
            out.push(pointed(&kept, &run.given, diagnostic));
            continue;
        }
        let shown = match kept.path.is_empty() {
            true => None,
            // Asked of a copy, so that the goals after this one are read as
            // if it had not been.
            false => {
                let assumed = (run.as_ref()).map_or(&assumed[..], |run| run.assumed.at(usize::MAX));
                (unit.clone()).entity_example(read, &kept, assumed)
            }
        };
        let shown = shown.unwrap_or_else(|| Shown {
            states: unit.shown_states(),
            values: unit.example(&model),
            asked: (script, model),
        });
        let (script, model) = &shown.asked;
        let given = || unit.values((script, model), types, &read.params);
        let (values, example) = described(&shown.states, shown.values.clone());
        let ahead = ahead_of(&example);
        let (searched, never, lemmas) = match search {
            reach::Search::Run(run) => {
                let (values, example) = described(&run.states, run.example);
                let calls: Vec<String> = run.calls.iter().map(Call::shown).collect();
                let message = format!(
                    "{what} does not hold {when}{}; this run gets there: {}",
                    ahead_of(&example),
                    calls.join(", "),
                );
                let mut diagnostic = broken(message, example, values);
                diagnostic.calls = run.calls;
                out.push(pointed(&kept, &run.given, diagnostic));
                continue;
            }
            reach::Search::Longer { complete } => {
                let message = match complete {
                    true => format!(
                        "{what} does not hold {when}{ahead}; a run that keeps the invariants \
                         until its last call gets there, but it is longer than {} calls",
                        reach::LONG + 2
                    ),
                    false => format!(
                        "{what} does not hold {when}{ahead}; a run that keeps the invariants \
                         until its last call gets there, but the proofs found none of up to {} \
                         calls to show",
                        reach::LONG + 2
                    ),
                };
                out.push(pointed(&kept, &given(), broken(message, example, values)));
                continue;
            }
            reach::Search::None {
                complete,
                never,
                lemmas,
            } => (complete, never, lemmas),
        };
        let mut diagnostic = match reach::helper(program, step, &kept, &lemmas, &mut left) {
            Some(helpers) => {
                let mut d = Diagnostic::new(
                    Code::CannotProve,
                    path,
                    site,
                    format!(
                        "cannot prove that {what} holds {when}: it would not hold{ahead}, but \
                         no `{}` that keeps its invariants can be like that; {} this action is \
                         proved",
                        acting.name,
                        among(&helpers)
                    ),
                );
                d.suggested = helpers;
                d
            }
            // No run of any length gets there (SPEC.md §7.47.4), but no
            // invariant Entia can write was found to say why.
            None if never => Diagnostic::new(
                Code::CannotProve,
                path,
                site,
                format!(
                    "cannot prove that {what} holds {when}: it would not hold{ahead}, but no \
                     run of any length that keeps the invariants until its last call gets there; \
                     state why as one more invariant of `{}`",
                    acting.name
                ),
            ),
            // It can be false: the example is shown, though no short run
            // was found to get there.
            None => {
                let mut d = Diagnostic::new(
                    Code::RuleBroken,
                    path,
                    site,
                    format!(
                        "{what} does not hold {when}{ahead}; {}, so if no `{}` can be like \
                         that, state why as one more invariant",
                        match searched {
                            true => format!(
                                "no run of up to {} calls that keeps the invariants until its \
                                 last call gets there",
                                reach::MIDDLE + 2
                            ),
                            false => format!(
                                "the proofs found no run of up to {} calls that keeps the \
                                 invariants until its last call and gets there",
                                reach::MIDDLE + 2
                            ),
                        },
                        match kept.path.is_empty() {
                            true => acting.name,
                            false => owner.name,
                        }
                    ),
                );
                d.example = values;
                d
            }
        };
        if !example.is_empty() {
            diagnostic = diagnostic.with_found(example);
        }
        let example = std::mem::take(&mut diagnostic.example);
        diagnostic = diagnostic.with_rule(rule, example);
        // What cannot be proved is said of the whole step.
        if diagnostic.code == Code::RuleBroken.id() {
            diagnostic = pointed(&kept, &given(), diagnostic);
        }
        out.push(diagnostic);
    }
}

/// The runs of `step`, whose texts are those of `unit`, on examples of what it
/// is given.
fn runs_of<'r, 'p>(
    program: &'p Proving<'p>,
    step: &'r Step<'p>,
    unkept: bool,
    unit: &Unit<'p>,
) -> example::Runs<'r, 'p> {
    let texts = unit.texts.clone();
    let begin = move |inputs| {
        let mut unit = Unit::new(program, &[]);
        unit.unkept = unkept;
        unit.inputs = inputs;
        unit.texts.clone_from(&texts);
        let mut assumed = Vec::new();
        let params = unit.step_params(step, None, &|n| n.to_string(), true, &mut assumed);
        (unit, params, assumed)
    };
    let asked = begin(example::Inputs::Asked(Vec::new())).0.inputs;
    example::Runs::new(asked, move |inputs| {
        let (mut unit, params, mut assumed) = begin(inputs);
        let read = unit.read_step(step, params, &mut assumed);
        let goals = (kept_by(program, step.owner).iter().enumerate())
            .map(|(at, kept)| (usize::MAX, unit.kept_goal(program, kept, at, &read)))
            .collect();
        example::Run {
            ended: OnceCell::new(),
            goals,
            unit,
            assumed: Assumed::only(assumed),
            step: Some(read),
        }
    })
}

/// The invariants that `step`, read as `read`, is to keep: not those of what
/// it leaves or takes as it is.
fn asked<'p>(program: &'p Proving<'p>, step: &Step<'p>, read: &Read) -> Vec<Kept<'p>> {
    let field_of = |whole: &Sym, field: usize| match whole {
        Sym::Entity { fields, .. } => fields[field].clone(),
        other => unreachable!("an aggregate, not {other:?}"),
    };
    let goals = kept_by(program, step.owner).into_iter().filter(|kept| {
        if read.kept {
            return false;
        }
        // The entities of a list the step leaves or takes as it is keep
        // theirs.
        let Some(&list) = kept.path.first() else {
            return true;
        };
        let after = field_of(&read.after, list);
        match step.create {
            true => !read.params.contains(&after),
            false => field_of(&read.params[0], list) != after,
        }
    });
    goals.collect()
}

/// The invariants that `step` is proved to keep by settling each `if` in it
/// before the next (SPEC.md §7.19.8).
fn settled_in<'p>(program: &'p Proving<'p>, step: &Step<'p>) -> Vec<Kept<'p>> {
    // What stands for a constructor is declared nowhere, and has no `if`s.
    let Some(site) = step.site else {
        return Vec::new();
    };
    let all = kept_by(program, step.owner);
    let mut open: Vec<usize> = (0..all.len()).collect();
    let mut settled = Vec::new();
    for reading in joins::Reading::all(&step.function.body) {
        let read = reading.read(|constants| {
            let mut unit = Unit::new(program, &[]);
            unit.take_constants(constants);
            let mut assumed = Vec::new();
            let params = unit.step_params(step, None, &|n| n.to_string(), true, &mut assumed);
            reading.begin(&mut unit, Some(step.function), &assumed);
            let read = unit.read_step(step, params, &mut assumed);
            let asked = asked(program, step, &read);
            let holds = |kept: &Kept<'p>| {
                let asked = asked.iter().any(|a| a.is(kept));
                asked.then(|| unit.kept_holds(kept, &read.after))
            };
            let terms: Vec<Option<String>> = all.iter().map(holds).collect();
            (unit, (assumed, terms))
        });
        let Some((mut unit, (assumed, terms))) = read else {
            continue;
        };
        if let joins::Reading::ByValue = reading {
            unit.settle_merges(&|_| &assumed[..], &step.function.path, site);
        }
        let mut scripts = Vec::new();
        let (kept, left) = open.into_iter().partition(|k| {
            let Some(term) = terms[*k].clone() else {
                return true;
            };
            let obligation = Obligation {
                site: 0,
                goal: Goal::Begins(0),
                path: Vec::new(),
                term,
                approximate: true,
                aside: false,
                called_with: None,
            };
            let proof = unit.row_proof(&step.function.body, usize::MAX, &assumed, &obligation);
            proof.map(|proof| scripts.push(proof)).is_some()
        });
        settled.extend::<Vec<_>>(kept);
        open = left;
        if !scripts.is_empty() {
            unit.record_settled(&step.function.path, site);
            for proof in scripts {
                unit.record(&step.function.path, site, joins::EACH, proof);
            }
        }
        if open.is_empty() {
            break;
        }
    }
    settled.into_iter().map(|k| all[k].clone()).collect()
}

/// How an error names the invariants that are missing.
fn among(helpers: &[String]) -> String {
    let listed: Vec<String> = helpers.iter().map(|h| format!("`{h}`")).collect();
    let named = match listed.len() {
        1 => format!("the invariant {}", listed[0]),
        _ => format!("the invariants {}", listed.join(" and ")),
    };
    format!("with {named} among them")
}

/// The values of an example of a step as an example shows them (SPEC.md
/// §7.44.4): those among `states` are the state of a dimension.
fn described(states: &[String], values: Vec<ExampleValue>) -> (Vec<ExampleValue>, String) {
    let texts: Vec<String> = (values.iter())
        .map(|value| match states.contains(&value.name) {
            true => format!("{} is {}", value.name, value.value),
            false => format!("{} = {}", value.name, value.value),
        })
        .collect();
    let example = texts.join(", ");
    (values, example)
}

/// `E0300` for a rule over states that `run` breaks (SPEC.md §7.8.1).
fn violated(
    program: &Proving<'_>,
    step: &Step<'_>,
    kept: &Kept<'_>,
    rule: Rule,
    run: reach::Run,
) -> Diagnostic {
    let (path, found) = run.path.expect("read for a rule over states");
    let lists = (kept.path.iter()).scan(run.owner, |at, field| {
        let owner = Owner::of(program, *at);
        *at = owner.list(program, *field);
        Some(&owner.fields[*field].name[..])
    });
    let name: Vec<&str> = lists.chain([&rule.name[..]]).collect();
    let actions = path.len() - usize::from(run.created);
    let how = match (&path[..], actions) {
        ([], _) => "already in the initial state".to_string(),
        ([made], 0) => format!("right after `{}`", made.action),
        (_, 1) => "after 1 action".to_string(),
        (_, n) => format!("after {n} actions"),
    };
    let message = format!("invariant `{}` is violated {how}", name.join("."));
    // The step that breaks it is where a change is needed, if one is declared.
    let (file, at) = match step.site {
        Some(site) => (&step.function.path, site),
        None => (&kept.rule.path, kept.rule.at),
    };
    let mut diagnostic = Diagnostic::new(Code::InvariantViolated, file, at, message)
        .with_expected("holds in every reachable state")
        .with_found(found)
        .with_path(path)
        .with_rule(rule, Vec::new());
    if step.site.is_some() {
        let at = kept.rule.at;
        diagnostic = diagnostic.with_related(&kept.rule.path, at, "the invariant is here");
    }
    diagnostic.calls = run.calls;
    diagnostic
}
