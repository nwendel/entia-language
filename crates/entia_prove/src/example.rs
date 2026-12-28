//! Does an example really break the rule it is shown for (SPEC.md §7.46.15)?
//! What the proofs read of a list that rounds appended to, or of a sum, is less
//! than what a run makes of it, so the solver may find values that fit what is
//! read and that no run has. The body is read again with those values given, where
//! each loop is read round by round: that is the run itself. Only what fails there
//! too is shown.

use super::*;
use entia_check::core::Ty;
use entia_check::decided::Given;
use z3::ast::{Ast, Dynamic};

/// A value that a body is given, as the solver is asked for it.
#[derive(Debug, Clone)]
pub(super) enum Input {
    Term(String),
    /// A list: its count, and the values of the item at `at`.
    List {
        count: String,
        at: String,
        items: Vec<Input>,
    },
}

/// The values of the terms a body is given.
type Values = HashMap<String, String>;

/// What is done with the values that a body is given, as they are made.
#[derive(Debug, Clone, Default)]
pub(super) enum Inputs {
    /// They may be any.
    #[default]
    Any,
    /// The same, and what the solver is asked for them is noted.
    Asked(Vec<Input>),
    /// They are those of an example, on which the body is run: each loop round
    /// by round.
    Given(Rc<Values>),
}

impl Inputs {
    pub(super) fn are_given(&self) -> bool {
        matches!(self, Inputs::Given(_))
    }

    /// The model of a script that has these inputs, with the values given.
    pub(super) fn told(&self, model: &str) -> String {
        match self {
            Inputs::Given(given) => (given.iter())
                .map(|(term, value)| format!("{} -> {value}\n", term.trim_matches('|')))
                .chain([model.to_string()])
                .collect(),
            _ => model.to_string(),
        }
    }
}

/// The most items an example has in its lists.
const MOST_ITEMS: usize = 300;

/// The type of each part of a value, and that part, but for the items of lists.
fn parts<'s>(unit: &Unit<'_>, ty: &Ty, sym: &'s Sym) -> Vec<(Ty, &'s Sym)> {
    let typed = |types: Vec<Ty>, syms: &'s [Sym]| types.into_iter().zip(syms).collect();
    match (ty, sym) {
        (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => {
            vec![((**base).clone(), sym)]
        }
        (_, Sym::Record(value, fields)) => typed(unit.program.value_fields[*value].clone(), fields),
        (Ty::Option(inner), Sym::Option { value, .. }) => vec![((**inner).clone(), &**value)],
        (Ty::Choice(choice), Sym::Choice { cases, .. }) => {
            typed(unit.choice(choice).typed.clone(), cases)
        }
        (
            _,
            Sym::Entity {
                entity,
                fields,
                held,
                ..
            },
        ) => {
            let owner = unit.owner(*entity);
            let own: Vec<Ty> = owner.fields.iter().map(|f| f.ty.clone()).collect();
            let of_states = (owner.dims.iter())
                .flat_map(|dim| &dim.states)
                .flat_map(|state| &state.fields)
                .map(|f| f.ty.clone());
            let mut all: Vec<(Ty, &Sym)> = typed(own, fields);
            all.extend(of_states.zip(held));
            all
        }
        _ => Vec::new(),
    }
}

impl Unit<'_> {
    /// What the solver is asked for `sym`, a value of type `ty`. `inside` are the
    /// types around it: the items of a list in an item of the same type are not
    /// asked.
    fn asked(&mut self, ty: &Ty, sym: &Sym, inside: &mut Vec<Ty>, out: &mut Vec<Input>) {
        match sym {
            Sym::Bool(term) | Sym::Int(term) | Sym::Dec(term) | Sym::Text(term) => {
                out.push(Input::Term(term.clone()));
            }
            Sym::Option { some, .. } => out.push(Input::Term(some.clone())),
            Sym::Choice { tag, .. } => out.push(Input::Term(tag.clone())),
            Sym::Entity { tags, .. } => out.extend(tags.iter().cloned().map(Input::Term)),
            Sym::Items(count, Some(list)) => {
                if let Ty::List(element) = ty
                    && !inside.contains(element)
                {
                    let at = format!("|at {}|", inside.len());
                    let item = self.item_at(*list, element, &at);
                    inside.push((**element).clone());
                    let mut items = Vec::new();
                    self.asked(element, &item, inside, &mut items);
                    inside.pop();
                    out.push(Input::List {
                        count: count.clone(),
                        at,
                        items,
                    });
                }
            }
            Sym::List(items) => {
                if let Ty::List(element) = ty {
                    (items.iter()).for_each(|item| self.asked(element, item, inside, out));
                }
            }
            _ => {}
        }
        for (ty, part) in parts(self, ty, sym) {
            self.asked(&ty, part, inside, out);
        }
    }

    /// `sym`, of type `ty`, with the values `given`: a list has its items one by one.
    /// What none is given for stays as it is.
    fn with_given(&mut self, ty: &Ty, sym: &Sym, given: &Values) -> Sym {
        let term = |term: &String| given.get(term).unwrap_or(term).clone();
        let mut inner = (parts(self, ty, sym).into_iter())
            .map(|(ty, part)| (ty, part.clone()))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|(ty, part)| self.with_given(&ty, &part, given))
            .collect::<Vec<_>>();
        match sym {
            // The part of a refinement is the value itself.
            _ if matches!(ty, Ty::Refined { .. } | Ty::Identity { .. }) => {
                inner.pop().expect("one part")
            }
            Sym::Bool(t) => Sym::Bool(term(t)),
            Sym::Int(t) => Sym::Int(term(t)),
            Sym::Dec(t) => Sym::Dec(term(t)),
            Sym::Text(t) => Sym::Text(term(t)),
            Sym::Record(value, _) => Sym::Record(*value, inner),
            Sym::Option { some, .. } => Sym::Option {
                some: term(some),
                value: Box::new(inner.pop().expect("one part")),
            },
            // A function that the program does not have is in no run (SPEC.md
            // §7.50.8): it stays unknown.
            Sym::Choice { tag, cases } => {
                let of_program =
                    |value: &String| literal(value).is_some_and(|k| k < cases.len() as i64);
                let kept = self.kept_tag_terms.contains(tag);
                Sym::Choice {
                    tag: match given.get(tag) {
                        Some(value) if !kept || of_program(value) => value.clone(),
                        _ => tag.clone(),
                    },
                    cases: inner,
                }
            }
            Sym::Entity {
                entity,
                fields,
                tags,
                ..
            } => Sym::Entity {
                entity: *entity,
                held: inner.split_off(fields.len()),
                fields: inner,
                tags: tags.iter().map(term).collect(),
            },
            Sym::Items(count, Some(list)) => {
                let known = (given.get(count).and_then(|n| literal(n)))
                    .and_then(|n| usize::try_from(n).ok());
                match (ty, known) {
                    (Ty::List(element), Some(n)) => {
                        let items = (0..n)
                            .map(|k| {
                                let item = self.item_at(*list, element, &k.to_string());
                                self.with_given(element, &item, given)
                            })
                            .collect();
                        Sym::List(Rc::new(items))
                    }
                    _ => sym.clone(),
                }
            }
            Sym::List(items) => match ty {
                Ty::List(element) => {
                    let items = items.iter();
                    let items = items.map(|item| self.with_given(element, item, given));
                    Sym::List(Rc::new(items.collect()))
                }
                _ => sym.clone(),
            },
            Sym::Items(_, None) => sym.clone(),
        }
    }

    /// Whether all that a run makes for `obligation`, which `script` asks, is read:
    /// an example of the solver is then one.
    pub(super) fn reads_all(&self, obligation: &Obligation, script: &str) -> bool {
        let known = !obligation.approximate && !self.kept_called && !self.lists_compared;
        known && !reads_less(script)
    }

    /// `sym`, of type `ty`, which a body is given: as [`Inputs`] says.
    pub(super) fn input(&mut self, ty: &Ty, sym: Sym) -> Sym {
        match std::mem::take(&mut self.inputs) {
            Inputs::Any => sym,
            Inputs::Asked(mut asked) => {
                self.asked(ty, &sym, &mut Vec::new(), &mut asked);
                self.inputs = Inputs::Asked(asked);
                sym
            }
            Inputs::Given(given) => {
                let sym = self.with_given(ty, &sym, &given);
                self.inputs = Inputs::Given(given);
                sym
            }
        }
    }

    /// What a body is given, `syms` of the types `types`, in an example that breaks
    /// `script`: the one that is as `pinned` says, or else one with short lists. As
    /// far as the body itself says it where neither is found.
    pub(super) fn values(
        &self,
        (script, pinned): (&str, &str),
        types: &[Ty],
        syms: &[Sym],
    ) -> Vec<Given> {
        // The items of the lists are read in a copy.
        let mut unit = self.clone();
        let mut syms = syms.to_vec();
        let mut script = script.to_string();
        let mut pinned = pinned.to_string();
        // An item is read in another way at its own position than at any: what is then
        // left is asked once more, of the same example.
        for _ in 0..2 {
            let mut asked = Vec::new();
            for (ty, sym) in types.iter().zip(&syms) {
                unit.asked(ty, sym, &mut Vec::new(), &mut asked);
            }
            let example = example_of(&format!("{script}\n{pinned}"), &asked, BUDGET / 10)
                .or_else(|| example_of(&short_lists(&script)?, &asked, BUDGET / 10));
            let Some(example) = example else {
                break;
            };
            syms = (types.iter().zip(&syms))
                .map(|(ty, sym)| unit.with_given(ty, sym, &example.given))
                .collect();
            for (term, value) in &example.given {
                let _ = writeln!(script, "(assert (= {term} {value}))");
            }
            pinned.clear();
        }
        (types.iter().zip(&syms))
            .map(|(ty, sym)| unit.written_out(ty, sym))
            .collect()
    }

    /// The value `sym`, of type `ty`, where it is written out.
    fn written_out(&self, ty: &Ty, sym: &Sym) -> Given {
        let all = |parts: Vec<(Ty, &Sym)>| -> Vec<Given> {
            (parts.into_iter())
                .map(|(ty, part)| self.written_out(&ty, part))
                .collect()
        };
        let known = match (ty, sym) {
            (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => {
                return self.written_out(base, sym);
            }
            (_, Sym::Bool(term)) => term.parse().ok().map(Given::Bool),
            (_, Sym::Int(term)) => literal(term).map(Given::Int),
            (_, Sym::Dec(term)) => {
                let digits = shown_value(term);
                let written = (digits.trim_start_matches('-').chars())
                    .all(|c| c.is_ascii_digit() || c == '.');
                written.then_some(Given::Dec(digits))
            }
            (_, Sym::Text(term)) => literal(term).map(|number| {
                let written = self.texts.iter().find(|(_, id)| **id as i64 == number);
                match written {
                    Some((text, _)) => Given::Text(text.clone()),
                    None => Given::Unwritten(number),
                }
            }),
            (_, Sym::Record(..)) => Some(Given::Record(all(parts(self, ty, sym)))),
            // Its fields and then its states, each with the fields it holds.
            (
                _,
                Sym::Entity {
                    entity,
                    fields,
                    tags,
                    ..
                },
            ) => {
                let mut all = all(parts(self, ty, sym));
                let mut held = all.split_off(fields.len()).into_iter();
                for (dim, tag) in self.owner(*entity).dims.iter().zip(tags) {
                    let mut states = (dim.states.iter())
                        .map(|state| {
                            Given::Record(held.by_ref().take(state.fields.len()).collect())
                        })
                        .collect::<Vec<_>>();
                    let state = (literal(tag).and_then(|state| usize::try_from(state).ok()))
                        .filter(|state| *state < states.len());
                    all.push(match state {
                        Some(state) => Given::Case(state, Box::new(states.swap_remove(state))),
                        None => Given::Unknown,
                    });
                }
                Some(Given::Record(all))
            }
            (_, Sym::Option { some, .. }) => match some.as_str() {
                "true" => (all(parts(self, ty, sym)).pop()).map(|held| Given::Some(Box::new(held))),
                "false" => Some(Given::None),
                _ => None,
            },
            (_, Sym::Choice { tag, .. }) => {
                let case = literal(tag).and_then(|case| usize::try_from(case).ok());
                case.and_then(|case| {
                    let held = parts(self, ty, sym);
                    let (ty, held) = held.get(case)?;
                    Some(Given::Case(case, Box::new(self.written_out(ty, held))))
                })
            }
            (Ty::List(element), Sym::List(items)) => {
                let items = items.iter().map(|item| self.written_out(element, item));
                Some(Given::List(items.collect()))
            }
            _ => None,
        };
        known.unwrap_or(Given::Unknown)
    }

    /// [`Self::input`] of a constant that is chosen with what a body is given.
    pub(super) fn chosen_input(&mut self, term: String) -> String {
        match &mut self.inputs {
            Inputs::Any => {}
            Inputs::Asked(asked) => asked.push(Input::Term(term.clone())),
            Inputs::Given(given) => return given.get(&term).cloned().unwrap_or(term),
        }
        term
    }
}

/// How many items every list has where the solver finds no example itself.
const SHORT: [usize; 3] = [1, 2, 3];

/// Whether what is read in `script` may be less than what a run makes: it names
/// what a loop appended, or a sum, by its number.
pub(super) fn reads_less(script: &str) -> bool {
    let kinds = ["rank", "spot", "place", "appended", "before", "sum"];
    let numbered = |rest: &str| rest.starts_with(|c: char| c.is_ascii_digit());
    kinds.iter().any(|kind| {
        let named = format!("|{kind} ");
        script.split(&named).skip(1).any(numbered)
    })
}

/// Values that break what a script says.
struct Example {
    /// As the solver writes them.
    model: String,
    given: Values,
    /// Those of `given` that are the counts of lists.
    counted: HashSet<String>,
}

/// The values of `inputs` in an example that breaks `script`.
fn example_of(script: &str, inputs: &[Input], budget: u32) -> Option<Example> {
    example_with(script, inputs, budget, false)
}

/// The same; `typed` where `script` asks for values that their types have.
fn example_with(script: &str, inputs: &[Input], budget: u32, typed: bool) -> Option<Example> {
    z3::with_z3_config(&z3::Config::new(), || {
        let solver = z3::Solver::new();
        solver.set_params(&limits_of(budget)).ok()?;
        load(&solver, script.to_string()).then_some(())?;
        if solver.check() != z3::SatResult::Sat {
            return None;
        }
        let model = solver.get_model()?;
        // Its values are ones that their types have, or it is none.
        if !has_values(&model.to_string()) {
            return match typed {
                true => None,
                false => example_with(&with_values(script), inputs, budget, true),
            };
        }
        let declared: String = (script.lines())
            .filter(|line| line.starts_with("(declare-") || line.starts_with("(define-"))
            .flat_map(|line| [line, "\n"])
            .collect();
        let value = |term: &str| -> Option<String> {
            let read = z3::Solver::new();
            let script = format!("{declared}(assert (= {term} {term}))");
            read.load_smtlib2(script).ok()?;
            let said: Dynamic = read.get_assertions().first()?.children().first()?.clone();
            Some(model.eval(&said, true)?.to_string())
        };
        let mut given = Values::new();
        let mut counted = HashSet::new();
        let mut open: Vec<Input> = inputs.to_vec();
        let mut items_read = 0;
        while let Some(input) = open.pop() {
            match input {
                Input::Term(term) => {
                    if let Some(value) = value(&term) {
                        given.insert(term, value);
                    }
                }
                Input::List { count, at, items } => {
                    let Some(n) = value(&count) else { continue };
                    let known = usize::try_from(literal(&n)?).ok()?;
                    items_read += known;
                    if items_read > MOST_ITEMS {
                        return None;
                    }
                    counted.insert(count.clone());
                    given.insert(count, n);
                    for k in 0..known {
                        open.extend(items.iter().map(|item| item.at(&at, &k.to_string())));
                    }
                }
            }
        }
        Some(Example {
            model: model.to_string(),
            given,
            counted,
        })
    })
}

impl Input {
    /// Gives every list in it `n` items.
    fn counted(&self, n: usize, given: &mut Values) {
        if let Input::List { count, at, items } = self {
            given.insert(count.clone(), n.to_string());
            for k in 0..n {
                (items.iter()).for_each(|item| item.at(at, &k.to_string()).counted(n, given));
            }
        }
    }

    /// The one at position `k` where `at` stands for it.
    fn at(&self, at: &str, k: &str) -> Input {
        match self {
            Input::Term(term) => Input::Term(term.replace(at, k)),
            Input::List {
                count,
                at: own,
                items,
            } => Input::List {
                count: count.replace(at, k),
                at: own.clone(),
                items: items.iter().map(|item| item.at(at, k)).collect(),
            },
        }
    }
}

/// Runs of a body, on examples of what it is given.
pub(super) struct Runs<'r, 'p> {
    inputs: Vec<Input>,
    /// Reads the body with these inputs.
    read: Box<dyn Fn(Inputs) -> Run<'p> + 'r>,
    /// Those where every list has as many items as [`SHORT`] says, once made.
    short: Option<Vec<Rc<Run<'p>>>>,
}

/// A body run on an example.
pub(super) struct Run<'p> {
    pub(super) unit: Unit<'p>,
    pub(super) assumed: Assumed,
    /// What is to hold in it, and up to which obligation of the unit facts are
    /// assumed for it.
    pub(super) goals: Vec<(usize, Obligation)>,
    /// What a step leaves.
    pub(super) step: Option<steps::Read>,
}

/// An example that breaks a rule when it is run.
pub(super) struct Found<'p> {
    /// As the solver writes it.
    pub(super) model: String,
    pub(super) run: Rc<Run<'p>>,
}

impl<'r, 'p> Runs<'r, 'p> {
    /// Those of the body that `read` reads; `inputs` is what it is given.
    pub(super) fn new(inputs: Inputs, read: impl Fn(Inputs) -> Run<'p> + 'r) -> Self {
        let Inputs::Asked(inputs) = inputs else {
            unreachable!("the inputs are asked for")
        };
        Runs {
            inputs,
            read: Box::new(read),
            short: None,
        }
    }

    pub(super) fn of(
        program: &'p Program,
        subject: &'r Subject<'p>,
        settled: &'p Settled,
        unit: &Unit<'p>,
    ) -> Self {
        let texts = unit.texts.clone();
        let begin = move |inputs| {
            let rules = contradict::Rules::default();
            begun_given(rules, program, subject, settled, inputs, texts.clone())
        };
        let asked = begin(Inputs::Asked(Vec::new())).0.inputs;
        Runs::new(asked, move |inputs| {
            let (mut unit, mut env, assumed) = begin(inputs);
            let assumed = unit.requires(&env, subject, assumed);
            unit.whole(&mut env, subject, assumed.in_requires);
            Run {
                goals: unit.obligations.iter().cloned().enumerate().collect(),
                unit,
                assumed,
                step: None,
            }
        })
    }

    fn on(&self, given: Values) -> Rc<Run<'p>> {
        Rc::new((self.read)(Inputs::Given(Rc::new(given))))
    }

    /// An example of short lists that breaks `obligation`.
    pub(super) fn short(&mut self, obligation: &Obligation) -> Option<Found<'p>> {
        if self.short.is_none() {
            let runs = (SHORT.into_iter())
                .map(|n| {
                    let mut counts = Values::new();
                    (self.inputs.iter()).for_each(|input| input.counted(n, &mut counts));
                    counts
                })
                .filter(|counts| !counts.is_empty())
                .map(|counts| self.on(counts))
                .collect();
            self.short = Some(runs);
        }
        (self.short.iter().flatten()).find_map(|run| Run::breaks(run, obligation))
    }

    /// One that the solver finds for `script`, which has the sums `sums` and says
    /// less than a run makes, where it breaks `obligation` when it is run.
    pub(super) fn of_solver(
        &self,
        sums: &sums::Sums,
        script: &str,
        obligation: &Obligation,
    ) -> Option<Found<'p>> {
        let mut tries = vec![(short_lists(script), BUDGET / 10)];
        if sums.are_in(script) {
            for limit in sums::SMALL {
                let small = sums.small(script, limit);
                tries.push((short_lists(&small), BUDGET / 10));
                tries.push((Some(small), whole_budget(script)));
            }
        } else {
            tries.push((Some(script.to_string()), whole_budget(script)));
        }
        tries.into_iter().find_map(|(script, budget)| {
            let Example {
                model,
                given,
                counted,
            } = example_of(&script?, &self.inputs, budget)?;
            // That one, or else one with lists as long.
            if let Some(found) = Run::breaks(&self.on(given.clone()), obligation) {
                return Some(Found { model, ..found });
            }
            let counts = (given.into_iter()).filter(|(term, _)| counted.contains(term));
            let found = Run::breaks(&self.on(counts.collect()), obligation)?;
            let model = format!("{}\n{model}", found.model);
            Some(Found { model, ..found })
        })
    }
}

impl<'p> Run<'p> {
    /// The values with which `obligation`, or one of the same place and rule, fails
    /// in `run`.
    fn breaks(run: &Rc<Run<'p>>, obligation: &Obligation) -> Option<Found<'p>> {
        let key = joins::goal_key(obligation);
        run.goals.iter().find_map(|(index, one)| {
            if joins::goal_key(one) != key {
                return None;
            }
            let script = run.unit.script(*index, run.assumed.at(*index), one);
            // A loop that is not read round by round here either says nothing.
            if !run.unit.reads_all(one, &script) {
                return None;
            }
            match solve_sums(&script, &run.unit.sums) {
                Answer::Broken(model) => Some(Found {
                    model: run.unit.inputs.told(&model),
                    run: run.clone(),
                }),
                _ => None,
            }
        })
    }
}
