//! Entities and aggregates as the proofs read them (SPEC.md §7.45.8): one
//! symbolic value, whichever of the two it is.

use super::*;
use entia_check::core::{Dimension, Field};
use entia_check::run::{Bodies, OwnRule, RefinedShape};

/// An entity or an aggregate as it is declared.
#[derive(Clone, Copy)]
pub(super) struct Owner<'p> {
    pub(super) name: &'p str,
    pub(super) fields: &'p [Field],
    pub(super) dims: &'p [Dimension],
    /// The field that is its identity.
    pub(super) key: usize,
    refined: Option<&'p RefinedShape>,
    /// Its constructors, actions, deletions and invariants.
    pub(super) bodies: Option<&'p Bodies>,
}

impl<'p> Owner<'p> {
    /// Owner `index` of `program`: the entities, then the aggregates.
    pub(super) fn of(program: &'p Proving<'p>, index: usize) -> Owner<'p> {
        let entities = program.entities.len();
        let (name, fields, dims, key, refined) = match index.checked_sub(entities) {
            None => {
                let e = &program.entities[index];
                let refined = program.entity_shapes.get(index);
                (&e.name, &e.fields, &e.dims, e.key, refined)
            }
            Some(k) => {
                let a = &program.aggregates[k];
                let refined = program.aggregate_shapes.get(k);
                (&a.name, &a.fields, &a.dims, a.key, refined)
            }
        };
        Owner {
            name,
            fields,
            dims,
            key,
            refined,
            bodies: program.bodies.iter().find(|b| b.owner == *name),
        }
    }

    pub(super) fn index(program: &Proving<'_>, name: &str) -> usize {
        (program.entities.iter().map(|e| &e.name))
            .chain(program.aggregates.iter().map(|a| &a.name))
            .position(|n| n == name)
            .expect("the checker found the declaration")
    }

    /// The type of field `k` with its refinements.
    pub(super) fn field_type(&self, k: usize) -> Ty {
        self.refined
            .and_then(|r| r.fields.get(k).cloned().flatten())
            .unwrap_or_else(|| self.fields[k].ty.clone())
    }

    /// The type of a field of a state with its refinements.
    fn held_type(&self, dim: usize, state: usize, k: usize) -> Ty {
        self.refined
            .and_then(|r| r.states.get(dim)?.get(state)?.get(k).cloned().flatten())
            .unwrap_or_else(|| self.dims[dim].states[state].fields[k].ty.clone())
    }

    /// Where the fields of `state` of dimension `dim` begin in `held`.
    pub(super) fn held_at(&self, dim: usize, state: usize) -> usize {
        let count = |d: &Dimension, to: usize| -> usize {
            d.states[..to].iter().map(|s| s.fields.len()).sum()
        };
        let before: usize = (self.dims[..dim].iter())
            .map(|d| count(d, d.states.len()))
            .sum();
        before + count(&self.dims[dim], state)
    }

    /// Per field of a state, in the order of `held`: the dimension, the
    /// state, and the field.
    fn held(&self) -> impl Iterator<Item = (usize, usize, usize)> + use<'p> {
        let dims = self.dims;
        dims.iter().enumerate().flat_map(|(d, dim)| {
            (dim.states.iter().enumerate())
                .flat_map(move |(s, state)| (0..state.fields.len()).map(move |k| (d, s, k)))
        })
    }

    /// Its invariants.
    pub(super) fn rules(&self) -> &'p [OwnRule] {
        self.bodies.map_or(&[], |b| &b.invariants)
    }

    /// Its owned lists: the field of each, and the index of its entity.
    pub(super) fn lists(&self, program: &Proving<'_>) -> Vec<(usize, usize)> {
        (self.fields.iter().enumerate())
            .filter_map(|(k, f)| match &f.ty {
                Ty::List(item) => match item.as_ref() {
                    Ty::EntityRef(name) => Some((k, Owner::index(program, name))),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// The index of the entity of its owned list `field`.
    pub(super) fn list(&self, program: &Proving<'_>, field: usize) -> usize {
        let lists = self.lists(program);
        let list = lists.iter().find(|(f, _)| *f == field);
        list.expect("an owned list").1
    }
}

impl<'p> Unit<'p> {
    pub(super) fn owner(&self, index: usize) -> Owner<'p> {
        Owner::of(self.program, index)
    }

    pub(super) fn owner_index(&self, name: &str) -> usize {
        Owner::index(self.program, name)
    }

    /// An entity or an aggregate about which nothing is known but its type:
    /// each part is called what `name` makes of its own name.
    pub(super) fn any_owner(
        &mut self,
        index: usize,
        name: &dyn Fn(&str) -> String,
        show: bool,
    ) -> Sym {
        let owner = self.owner(index);
        let fields = (owner.fields.iter().enumerate())
            .map(|(k, f)| self.any(&owner.field_type(k), &name(&f.name), show))
            .collect();
        let tags = (owner.dims.iter())
            .map(|d| self.state_tag(d, &name(&d.name), show))
            .collect();
        let held = owner
            .held()
            .map(|(d, s, k)| {
                let state = &owner.dims[d].states[s];
                let part = format!("{}.{}", state.name, state.fields[k].name);
                self.any(&owner.held_type(d, s, k), &name(&part), false)
            })
            .collect();
        Sym::Entity {
            entity: index,
            fields,
            tags,
            held,
        }
    }

    /// What holds of every entity and aggregate (SPEC.md §7.45.8, §7.58.3):
    /// its fields keep the rules of their types, each dimension is in one
    /// of its states, the fields of that state keep their types' rules, and
    /// it keeps its invariants (not while one is being changed,
    /// `unknown_entities`).
    pub(super) fn valid_owner(&mut self, whole: &Sym, out: &mut Vec<String>) {
        self.valid_parts(whole, out);
        if self.unknown_entities {
            return;
        }
        let Sym::Entity { entity, .. } = whole else {
            unreachable!("an entity or an aggregate, not {whole:?}")
        };
        for (k, rule) in self.owner(*entity).rules().iter().enumerate() {
            if self.rules.says(RuleId::Owner(*entity, k)) {
                let term = self.rule_on(rule, whole);
                out.push(term);
            }
        }
    }

    /// `valid_owner` without its own invariants.
    pub(super) fn valid_parts(&mut self, whole: &Sym, out: &mut Vec<String>) {
        let Sym::Entity {
            entity,
            fields,
            tags,
            held,
        } = whole
        else {
            unreachable!("an entity or an aggregate, not {whole:?}")
        };
        let owner = self.owner(*entity);
        // A new entity is as a constructor made it (SPEC.md §7.14.3); what
        // is in an aggregate is not new.
        let new = self.new_entities;
        if *entity >= self.program.entities.len() {
            self.new_entities = false;
        } else if let (true, false, Some(bodies)) = (new, tags.is_empty(), owner.bodies)
            && !bodies.starts.is_empty()
        {
            let ways: Vec<String> = (bodies.starts.iter())
                .map(|states| {
                    let each: Vec<String> = (states.iter().zip(tags))
                        .map(|(states, tag)| {
                            let one = |s: &usize| format!("(= {tag} {s})");
                            match states.as_slice() {
                                [s] => one(s),
                                states => {
                                    let any: Vec<String> = states.iter().map(one).collect();
                                    format!("(or false {})", any.join(" "))
                                }
                            }
                        })
                        .collect();
                    format!("(and true {})", each.join(" "))
                })
                .collect();
            out.push(format!("(or false {})", ways.join(" ")));
        }
        for (k, field) in fields.iter().enumerate() {
            self.valid(&owner.field_type(k), field, out);
        }
        for (dim, tag) in owner.dims.iter().zip(tags) {
            out.push(format!("(and (<= 0 {tag}) (< {tag} {}))", dim.states.len()));
        }
        for ((d, s, k), field) in owner.held().zip(held) {
            let mut inner = Vec::new();
            self.valid_where(format!("(= {} {s})", tags[d]), |unit| {
                unit.valid(&owner.held_type(d, s, k), field, &mut inner);
            });
            for fact in inner {
                out.push(format!("(=> (= {} {s}) {fact})", tags[d]));
            }
        }
        self.new_entities = new;
    }

    /// What holds of parameter `k` of `function`, whoever calls it: it is
    /// valid, and every entity in it is new where that is asked of the
    /// callers (SPEC.md §7.14.3).
    pub(super) fn valid_param(
        &mut self,
        function: &Function,
        k: usize,
        value: &Sym,
        out: &mut Vec<String>,
    ) {
        let new = function.refined.new.get(k) == Some(&true);
        let outer = std::mem::replace(&mut self.new_entities, new);
        self.valid(&function.refined.params[k], value, out);
        self.new_entities = outer;
    }

    /// The invariant `rule` of the entity or aggregate `whole`.
    pub(super) fn rule_on(&mut self, rule: &OwnRule, whole: &Sym) -> String {
        let env = Env {
            params: vec![whole.clone()],
            lets: Vec::new(),
            function: None,
            runs: false,
        };
        self.rule(&env, &rule.expr, None)
    }

    /// The invariants of every entity and aggregate in `sym` (SPEC.md
    /// §7.45.8): whose it is, and the term that says it holds, false where
    /// that is not known. Everything a function is given keeps its
    /// invariants, so a body that is changing it proves that of what it
    /// gives.
    pub(super) fn owner_rules(&mut self, ty: &Ty, sym: &Sym) -> Vec<(Goal, String)> {
        let given = |all: Vec<(Goal, String)>, cond: &str| -> Vec<(Goal, String)> {
            all.into_iter()
                .map(|(goal, term)| (goal, format!("(=> {cond} {term})")))
                .collect()
        };
        match (ty, sym) {
            (Ty::Refined { base, .. } | Ty::Identity { base, .. }, _) => {
                self.owner_rules(base, sym)
            }
            (Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_), whole) => {
                let Sym::Entity { entity, fields, .. } = whole else {
                    unreachable!("an entity or an aggregate, not {whole:?}")
                };
                let owner = self.owner(*entity);
                let mut out = Vec::new();
                for rule in owner.rules() {
                    let goal = Goal::Invariant {
                        value: owner.name.to_string(),
                        name: rule.name.clone(),
                    };
                    out.push((goal, self.rule_on(rule, whole)));
                }
                for (k, field) in fields.iter().enumerate() {
                    out.extend(self.owner_rules(&owner.fields[k].ty, field));
                }
                out
            }
            (Ty::Option(inner), Sym::Option { some, value }) => {
                given(self.owner_rules(inner, value), some)
            }
            (Ty::List(element), _) if !self.holds_owner(element) => Vec::new(),
            (Ty::List(element), Sym::List(items)) => {
                let mut out = Vec::new();
                for item in items.iter() {
                    out.extend(self.owner_rules(element, item));
                }
                out
            }
            (Ty::List(element), Sym::Items(count, list)) => {
                let position = self.each_name();
                let items = list.unwrap_or_else(|| {
                    self.lists
                        .push(ListDef::Named("not known".to_string(), Vec::new()));
                    self.lists.len() - 1
                });
                let there = format!("(and (<= 0 {position}) (< {position} {count}))");
                let (all, kept) = self.every_item(from_ref(&position), from_ref(&there), |unit| {
                    let item = unit.item_at(items, element, &position);
                    unit.owner_rules(element, &item)
                });
                let known = kept && list.is_some();
                self.approximate |= !known;
                all.into_iter()
                    .map(|(goal, term)| {
                        let every = format!(
                            "(forall (({position} Int)) (=> (and (<= 0 {position}) (< {position} \
                             {count})) {term}))"
                        );
                        (goal, if known { every } else { "false".to_string() })
                    })
                    .collect()
            }
            _ => Vec::new(),
        }
    }

    /// Whether what is proved of `function`, or of a function it calls,
    /// needs the invariants of the entities and aggregates it is given: it
    /// is not proved without them. One that does not need them may be given
    /// one that is being changed.
    pub(super) fn relies_on_rules(&mut self, function: usize) -> bool {
        if let Some(known) = self.relies.get(&function) {
            return *known;
        }
        let program = self.program;
        let mut called = vec![function];
        let mut next = 0;
        while next < called.len() {
            for callee in calls(&program.functions[called[next]].body) {
                if !called.contains(&callee) {
                    called.push(callee);
                }
            }
            next += 1;
        }
        let relies = called.into_iter().any(|k| {
            let function = &program.functions[k];
            // One of the standard library is written for any type, so it
            // knows no invariant.
            let proves = entia_check::run::not_standard(&function.path)
                && !(function.sites.is_empty() && function.refined.ensures.is_empty());
            let mut found = Vec::new();
            if proves {
                let settled = Settled::default();
                prove_subject(
                    program,
                    &function_subject(program, k, true),
                    &settled,
                    &mut found,
                );
            }
            found
                .iter()
                .any(|d| d.severity == entia_diagnostics::Severity::Error)
        });
        self.relies.insert(function, relies);
        relies
    }

    /// Whether a value of type `ty` is, or has, an entity or an aggregate.
    pub(super) fn holds_owner(&self, ty: &Ty) -> bool {
        match ty {
            Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_) => true,
            Ty::Option(of) | Ty::List(of) => self.holds_owner(of),
            _ => false,
        }
    }
}

/// The functions a body calls itself.
pub(super) fn calls(body: &[FnStmt]) -> Vec<usize> {
    let body = serde_json::to_value(body).unwrap_or_default();
    let mut all = Vec::new();
    reach::objects(&body, &mut all);
    all.iter()
        .filter_map(|o| Some(o.get("call")?.get("function")?.as_u64()? as usize))
        .collect()
}
