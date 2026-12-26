//! An entity belongs to the aggregate it was put in (SPEC.md §7.14.3): what
//! an aggregate is given, and what a constructor makes one of, is new.
//!
//! The state checker ([`crate::states`]) takes every entity it is given as
//! one a constructor just made. This says that it is, of every place where
//! an entity gets in: a constructor's and an action's arguments, what a
//! constructor writes and returns, and what an action appends. A value has
//! an entity that belongs to an aggregate when it was read from one, in
//! whatever way: a field, an item, a `var`, a function that gives it back.

use crate::core::Ty;
use crate::run::{Bodies, Expr, FnStmt, Function, Needed, Program};
use crate::states::Making;
use entia_diagnostics::{Code, Diagnostic, Span};

struct Belongs<'p> {
    program: &'p Program,
    making: Making<'p>,
    /// Per function, the parameters it puts an entity of in an aggregate or
    /// an entity it makes, by itself or through what it calls.
    takes: Vec<Vec<bool>>,
    commands: Vec<Does>,
}

/// What a command does with the entities it is given and gives.
#[derive(Clone, PartialEq, Eq)]
struct Does {
    /// As [`Belongs::takes`].
    takes: Vec<bool>,
    /// Whether what it gives has an entity of an aggregate, whatever it is
    /// given.
    old: bool,
    /// The parameters it gives an entity of back.
    keeps: Vec<bool>,
}

/// What a body knows: the parameters and slots that have an entity of an
/// aggregate.
struct Has {
    params: Vec<bool>,
    slots: Vec<bool>,
}

impl Has {
    /// Where an item of a list is parameter 0.
    fn with_item(&self, item: bool) -> Has {
        let mut params = vec![item];
        params.extend(&self.params);
        Has {
            params,
            slots: self.slots.clone(),
        }
    }
}

/// An entity put where only a new one can be: its name, and the place
/// around it.
type Put = (String, Option<usize>);

impl<'p> Belongs<'p> {
    /// The first entity or aggregate in a value of type `ty` that `is`
    /// accepts.
    fn within(&self, ty: &Ty, is: &dyn Fn(&str) -> bool) -> Option<String> {
        crate::states::within(self.program, ty, is)
    }

    fn is_aggregate(&self, name: &str) -> bool {
        self.program.aggregates.iter().any(|a| a.name == name)
    }

    /// The entity a value of this type may have, outside any aggregate.
    fn entity(&self, ty: &Ty) -> Option<String> {
        self.within(ty, &|name| !self.is_aggregate(name))
    }

    fn aggregate(&self, ty: &Ty) -> bool {
        self.within(ty, &|name| self.is_aggregate(name)).is_some()
    }

    /// Whether a value of this type may have an entity of an aggregate.
    fn may(&self, ty: &Ty) -> bool {
        self.entity(ty).is_some() || self.aggregate(ty)
    }

    /// Whether the value of `e` has an entity that belongs to an aggregate.
    fn has(&self, known: &Has, e: &Expr) -> bool {
        let has = |e: &Expr| self.has(known, e);
        match e {
            Expr::Bool(_)
            | Expr::Int(_)
            | Expr::Text(_)
            | Expr::Dec(_)
            | Expr::None { .. }
            | Expr::Neg { .. }
            | Expr::Arith { .. }
            | Expr::Order { .. }
            | Expr::TextBefore { .. }
            | Expr::Equal { .. }
            | Expr::Not(_)
            | Expr::Length(_)
            | Expr::Trim(_)
            | Expr::ListCount(_)
            | Expr::And(..)
            | Expr::Or(..)
            | Expr::Implies(..)
            | Expr::Remainder(..)
            | Expr::IsInt(_)
            | Expr::ToInt(_)
            | Expr::Join(_)
            | Expr::IsNone(_)
            | Expr::IsCase { .. }
            | Expr::Distinct { .. }
            | Expr::EntityState { .. }
            | Expr::ListFind { .. }
            | Expr::ListAll { .. }
            | Expr::ForEvery { .. } => false,
            Expr::Param(p) => known.params.get(*p).copied().unwrap_or(false),
            Expr::Let(k) => known.slots.get(*k).copied().unwrap_or(false),
            Expr::At { of, .. }
            | Expr::Some(of)
            | Expr::Held(of)
            | Expr::Shape { of, .. }
            | Expr::Case { of, .. }
            | Expr::ListRemoveAt { of, .. } => has(of),
            Expr::CaseOf { of, .. } => has(of),
            Expr::ListAt { element, of, .. } => self.may(element) && has(of),
            Expr::ListAppend { of, item, .. } => has(of) || has(item),
            Expr::List { items, .. } => items.iter().any(has),
            Expr::Record { fields, .. } => fields.iter().any(has),
            Expr::With { base, fields, .. } => has(base) || fields.iter().any(|(_, e)| has(e)),
            Expr::Field { of, value, field } => {
                self.may(&self.program.values[*value].fields[*field].ty) && has(of)
            }
            Expr::AggregateField {
                of,
                aggregate: owner,
                field,
            }
            | Expr::EntityField {
                of,
                entity: owner,
                field,
            } => self.may(&self.making.fields(owner)[*field].ty) && has(of),
            Expr::StateField {
                of,
                entity,
                dim,
                state,
                index,
            } => {
                let field = &self.making.dims(entity)[*dim].states[*state].fields[*index];
                self.may(&field.ty) && has(of)
            }
            // What a constructor makes is new: what it is given is. That
            // holds of an entity taken out of an aggregate made in the same
            // expression (`Box.create(...).lines[id]`) too: no expression
            // changes an entity, so it is still in a start state and of
            // no aggregate anything else reads.
            Expr::Call { function, .. } if self.program.functions[*function].makes().is_some() => {
                false
            }
            Expr::Call { function, args } => {
                self.may(&self.program.functions[*function].result)
                    && self.making.hands_on(*function, args.iter().map(has))
            }
            // What an aggregate has belongs to it.
            Expr::Entity {
                entity,
                fields,
                start,
            } => {
                self.is_aggregate(entity)
                    || fields.iter().any(has)
                    || start.iter().any(|(_, held)| held.iter().any(has))
            }
            Expr::EntityWith { of, fields, .. } => has(of) || fields.iter().any(|(_, e)| has(e)),
            Expr::EntityMove { of, fields, .. } => has(of) || fields.iter().any(has),
            Expr::ListUpdate { of, item, .. } => {
                has(of) || self.has(&known.with_item(has(of)), item)
            }
            Expr::ListMap { of, item, .. } | Expr::Once { of, item, .. } => {
                self.has(&known.with_item(has(of)), item)
            }
            Expr::Else { of, otherwise, .. } => has(of) || has(otherwise),
            Expr::Choose {
                then, otherwise, ..
            } => has(then) || has(otherwise),
        }
    }

    /// The parameters and slots of `f` that have an entity of an aggregate,
    /// when `params` have one.
    fn known(&self, f: &Function, params: Vec<bool>) -> Has {
        let mut known = Has {
            params,
            slots: f.let_types.iter().map(|ty| self.aggregate(ty)).collect(),
        };
        loop {
            let mut more = false;
            each(&f.body, &mut |s| {
                let given = match s {
                    FnStmt::Let { slot, value } => Some((*slot, self.has(&known, value))),
                    FnStmt::Command {
                        slot: Some(slot),
                        command,
                        args,
                        ..
                    } => {
                        let does = self.does(command);
                        let kept = does.keeps.iter().zip(args);
                        let has = self.may(&f.let_types[*slot])
                            && (does.old
                                || kept.into_iter().any(|(k, a)| *k && self.has(&known, a)));
                        Some((*slot, has))
                    }
                    _ => None,
                };
                if let Some((slot, true)) = given {
                    more |= !std::mem::replace(&mut known.slots[slot], true);
                }
            });
            if !more {
                return known;
            }
        }
    }

    /// The parameters that have an entity of an aggregate whoever calls:
    /// the aggregates.
    fn aggregates(&self, f: &Function) -> Vec<bool> {
        f.params.iter().map(|p| self.aggregate(&p.ty)).collect()
    }

    /// The entity `e` puts in, of type `ty`, when it belongs to an aggregate.
    fn old(&self, known: &Has, ty: &Ty, e: &Expr) -> Option<String> {
        self.entity(ty).filter(|_| self.has(known, e))
    }

    /// Every entity of an aggregate that `e` puts in one it makes or
    /// changes; `site` is the place around it.
    fn puts(&self, known: &Has, e: &Expr, site: Option<usize>, out: &mut Vec<Put>) {
        let mut put = |ty: &Ty, e: &Expr| {
            out.extend(self.old(known, ty, e).map(|name| (name, site)));
        };
        let states = |entity: &str, dim: usize, state: usize| {
            self.making.dims(entity)[dim].states[state].fields.iter()
        };
        match e {
            Expr::Entity {
                entity,
                fields,
                start,
            } => {
                for (field, e) in self.making.fields(entity).iter().zip(fields) {
                    put(&field.ty, e);
                }
                for (dim, (state, held)) in start.iter().enumerate() {
                    for (field, e) in states(entity, dim, *state).zip(held) {
                        put(&field.ty, e);
                    }
                }
            }
            Expr::EntityWith { entity, fields, .. } => {
                for (at, e) in fields {
                    match e {
                        Expr::ListAppend { element, item, .. } => put(element, item),
                        // The list itself, changed in place.
                        Expr::ListUpdate { .. } | Expr::ListRemoveAt { .. } => {}
                        e => put(&self.making.fields(entity)[*at].ty, e),
                    }
                }
            }
            Expr::EntityMove {
                entity,
                dim,
                target,
                fields,
                ..
            } => {
                for (field, e) in states(entity, *dim, *target).zip(fields) {
                    put(&field.ty, e);
                }
            }
            Expr::Call { function, args } => {
                let params = &self.program.functions[*function].params;
                for ((takes, param), arg) in self.takes[*function].iter().zip(params).zip(args) {
                    if *takes {
                        put(&param.ty, arg);
                    }
                }
            }
            _ => {}
        }
        let site = match e {
            Expr::At { site, .. } => Some(*site),
            _ => site,
        };
        match e {
            Expr::ListUpdate { of, item, position } => {
                self.puts(known, of, site, out);
                self.puts(known, position, site, out);
                let known = known.with_item(self.has(known, of));
                self.puts(&known, item, site, out);
            }
            Expr::ListMap { of, item, .. }
            | Expr::ListAll { of, item, .. }
            | Expr::Once { of, item, .. } => {
                self.puts(known, of, site, out);
                let known = known.with_item(self.has(known, of));
                self.puts(&known, item, site, out);
            }
            e => (e.children().into_iter()).for_each(|e| self.puts(known, e, site, out)),
        }
    }

    fn does(&self, command: &str) -> &Does {
        let k = self.program.commands.iter().position(|c| c.name == command);
        &self.commands[k.expect("a command of the program")]
    }

    /// What `command` does, as far as what those it calls do is worked out.
    fn worked_out(&self, command: &Function) -> Does {
        let given = |p: Option<usize>| {
            let mut params = self.aggregates(command);
            if let Some(p) = p {
                params[p] = true;
            }
            params
        };
        let gives = |params: Vec<bool>| {
            let known = self.known(command, params);
            let mut has = false;
            each(&command.body, &mut |s| {
                if let FnStmt::Return(e) = s {
                    has |= self.may(&command.result) && self.has(&known, e);
                }
            });
            has
        };
        let puts = self.body(command, given(None)).len();
        let every = || 0..command.params.len();
        let entity = |p: usize| self.entity(&command.params[p].ty).is_some();
        Does {
            takes: every()
                .map(|p| entity(p) && self.body(command, given(Some(p))).len() > puts)
                .collect(),
            old: gives(given(None)),
            keeps: every()
                .map(|p| entity(p) && gives(given(Some(p))))
                .collect(),
        }
    }

    /// Works out `takes` and `commands`.
    fn settle(&mut self) {
        loop {
            let commands: Vec<Does> = (self.program.commands.iter())
                .map(|c| self.worked_out(c))
                .collect();
            let takes: Vec<Vec<bool>> = (self.program.functions.iter())
                .map(|f| {
                    (0..f.params.len())
                        .map(|p| {
                            let alone = (0..f.params.len()).map(|q| q == p).collect();
                            self.entity(&f.params[p].ty).is_some()
                                && !self.body(f, alone).is_empty()
                        })
                        .collect()
                })
                .collect();
            if takes == self.takes && commands == self.commands {
                return;
            }
            self.takes = takes;
            self.commands = commands;
        }
    }

    /// Every entity of an aggregate that `f` puts in one: every expression
    /// of it is asked, also those that only the proofs read, since what a
    /// call takes as new is known to be new whoever calls. What a
    /// constructor gives back is new too.
    fn body(&self, f: &Function, params: Vec<bool>) -> Vec<Put> {
        let made = f.makes().is_some().then_some(&f.result);
        let known = self.known(f, params);
        let mut out = Vec::new();
        for rule in &f.requires {
            self.puts(&known, &rule.expr, None, &mut out);
        }
        // Whether what is given back has an entity of an aggregate.
        let mut gives = false;
        each(&f.body, &mut |s| {
            let site = match s {
                // A rule that is written; every other need is about what the
                // statement after it does, which is asked there.
                FnStmt::Check { need, .. } => match (&need.what, need.of) {
                    (Needed::Rule(_), None) => Some(need.site),
                    _ => return,
                },
                _ => None,
            };
            for e in s.exprs() {
                self.puts(&known, e, site, &mut out);
            }
            match s {
                FnStmt::Command { command, args, .. } => {
                    let does = self.does(command);
                    let called = self.program.commands.iter().find(|c| c.name == *command);
                    let params = &called.expect("a command of the program").params;
                    for ((takes, param), arg) in does.takes.iter().zip(params).zip(args) {
                        if *takes {
                            let site = match arg {
                                Expr::At { site, .. } => Some(*site),
                                _ => None,
                            };
                            let old = self.old(&known, &param.ty, arg);
                            out.extend(old.map(|name| (name, site)));
                        }
                    }
                }
                FnStmt::Return(e) => {
                    gives |= self.has(&known, e);
                    let old = made.and_then(|ty| self.old(&known, ty, e));
                    out.extend(old.map(|name| (name, None)));
                }
                FnStmt::Act {
                    aggregate,
                    action,
                    args,
                    site,
                    ..
                } => {
                    let of = self.program.bodies.iter().find(|b| b.owner == *aggregate);
                    let of = of.expect("the bodies of a declaration");
                    let mut called = of.actions.iter().chain(&of.deletions);
                    let called = called.find(|f| f.name == *action).expect("what is called");
                    for (param, arg) in called.params[1..].iter().zip(args) {
                        let old = self.old(&known, &param.ty, arg);
                        out.extend(old.map(|name| (name, Some(*site))));
                    }
                }
                _ => {}
            }
        });
        // A promise reads what is given back as one more parameter.
        let mut known = known;
        known.params.push(gives);
        for promise in &f.refined.ensures {
            self.puts(&known, &promise.expr, Some(promise.site), &mut out);
        }
        out
    }

    /// Every entity of an aggregate that the rule `e` puts in one, where
    /// `params` have one.
    fn rule(&self, e: &Expr, params: Vec<bool>) -> Vec<Put> {
        let known = Has {
            params,
            slots: Vec::new(),
        };
        let mut out = Vec::new();
        self.puts(&known, e, None, &mut out);
        out
    }
}

/// Every statement of `body`, at any depth.
pub fn each<'b>(body: &'b [FnStmt], visit: &mut dyn FnMut(&'b FnStmt)) {
    for s in body {
        visit(s);
        s.blocks().into_iter().for_each(|b| each(b, visit));
    }
}

/// `E0301` for every entity of an aggregate that is put in another place
/// as if it were new. What this asks of every caller, that what it gives is
/// new, is then known inside (`Refined::new`), with the states a new one is
/// in (`Bodies::starts`).
pub fn check(program: &mut Program) -> Vec<Diagnostic> {
    let (out, new) = checked(program);
    let making = Making::of(program);
    let starts: Vec<_> = (program.bodies.iter())
        .map(|b| making.starts(&b.owner))
        .collect();
    for (function, new) in program.functions.iter_mut().zip(new.functions) {
        function.refined.new = new;
    }
    for (command, new) in program.commands.iter_mut().zip(new.commands) {
        command.refined.new = new;
    }
    for (bodies, starts) in program.bodies.iter_mut().zip(starts) {
        bodies.starts = starts;
        for changes in bodies.actions.iter_mut().chain(&mut bodies.deletions) {
            // The first is what it changes, which belongs to an aggregate.
            changes.refined.new = (0..changes.params.len()).map(|p| p > 0).collect();
        }
    }
    out
}

/// Per function and per command, the parameters that are new.
struct New {
    functions: Vec<Vec<bool>>,
    commands: Vec<Vec<bool>>,
}

fn checked(program: &Program) -> (Vec<Diagnostic>, New) {
    let mut belongs = Belongs {
        program,
        making: Making::of(program),
        takes: (program.functions.iter())
            .map(|f| vec![false; f.params.len()])
            .collect(),
        commands: (program.commands.iter())
            .map(|c| Does {
                takes: vec![false; c.params.len()],
                old: false,
                keeps: vec![false; c.params.len()],
            })
            .collect(),
    };
    belongs.settle();
    let mut out: Vec<Diagnostic> = Vec::new();
    let mut report = |puts: Vec<Put>, place: &dyn Fn(Option<usize>) -> (String, Span)| {
        for (entity, site) in puts {
            let (path, span) = place(site);
            let message = format!(
                "this puts in a `{entity}` that belongs to an aggregate already; an entity \
                 stays in the one it was put in: make a new `{entity}` with a constructor"
            );
            let d = Diagnostic::new(Code::EntityNotNew, &path, span, message)
                .with_expected(format!("a new `{entity}`"))
                .with_found(format!("a `{entity}` of an aggregate"));
            if !out.contains(&d) {
                out.push(d);
            }
        }
    };
    // The place `site` of `f`; its name without one.
    let of_body = |f: &Function, bodies: Option<&Bodies>, site: Option<usize>| match (site, bodies)
    {
        (Some(site), _) => (f.file(site).to_string(), f.sites[site]),
        (None, Some(bodies)) => (f.path.clone(), bodies.place(&f.name)),
        (None, None) => unreachable!("a call has a place"),
    };
    // An entity a command is given is new: its caller is asked for that.
    for f in &program.commands {
        let puts = belongs.body(f, belongs.aggregates(f));
        report(puts, &|site| of_body(f, None, site));
    }
    for f in &program.functions {
        if f.asks().is_some() {
            continue;
        }
        let bodies = (f.makes())
            .and_then(|made| program.bodies.iter().find(|b| b.owner == made))
            .filter(|b| b.places.iter().any(|(name, _)| *name == f.name));
        let puts = belongs.body(f, belongs.aggregates(f));
        report(puts, &|site| of_body(f, bodies, site));
    }
    for bodies in &program.bodies {
        for action in bodies.actions.iter().chain(&bodies.deletions) {
            // What the action is of belongs to an aggregate, also when it
            // is an entity.
            let mut params = belongs.aggregates(action);
            params[0] = true;
            let puts = belongs.body(action, params);
            report(puts, &|site| of_body(action, Some(bodies), site));
        }
        for rule in &bodies.invariants {
            // Loading asks it of one that is in an aggregate.
            let puts = belongs.rule(&rule.expr, vec![true]);
            report(puts, &|site| {
                (rule.path.clone(), site.map_or(rule.at, |s| rule.sites[s]))
            });
        }
    }
    // No value holds an entity, but a rule may make an aggregate and read it.
    let in_rule = |path: &str, sites: &[Span], site: Option<usize>| {
        let site = site.expect("a call has a place");
        (path.to_string(), sites[site])
    };
    for rule in &program.invariants {
        let puts = belongs.rule(&rule.expr, Vec::new());
        report(puts, &|site| in_rule(&rule.path, &rule.sites, site));
    }
    for rule in &program.agreements {
        let params = rule.params.iter().map(|ty| belongs.may(ty)).collect();
        let puts = belongs.rule(&rule.expr, params);
        report(puts, &|site| {
            in_rule(&rule.path, &rule.sites, site.or(Some(rule.site)))
        });
    }
    let new = New {
        functions: belongs.takes,
        commands: belongs.commands.into_iter().map(|c| c.takes).collect(),
    };
    (out, new)
}
