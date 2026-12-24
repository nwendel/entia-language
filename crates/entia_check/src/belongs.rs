//! An entity belongs to the aggregate it was put in (SPEC.md §7.14.3): what
//! an aggregate is given, and what a constructor makes one of, is new.
//!
//! The state checker ([`crate::states`]) takes every entity it is given as
//! one a constructor just made. This says that it is, of every place where
//! an entity gets in: a constructor's and an action's arguments, what a
//! constructor writes and returns, and what an action appends. A value has
//! an entity that belongs to an aggregate when it was read from one, in
//! whatever way: a field, an item, a function, a `var`, another command.

use crate::core::Ty;
use crate::run::{Bodies, Expr, FnStmt, Function, Program};
use entia_diagnostics::{Code, Diagnostic};
use std::collections::HashSet;

struct Belongs<'p> {
    program: &'p Program,
    /// Per command, which parameters some call gives an entity of an
    /// aggregate, and whether it gives one back.
    given: Vec<Vec<bool>>,
    gives: Vec<bool>,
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
        fn within<'t>(
            program: &'t Program,
            ty: &'t Ty,
            is: &dyn Fn(&str) -> bool,
            seen: &mut HashSet<&'t str>,
        ) -> Option<String> {
            match ty {
                Ty::List(of) | Ty::Option(of) => within(program, of, is, seen),
                Ty::Refined { base, .. } => within(program, base, is, seen),
                Ty::EntityRef(name) | Ty::Aggregate(name) | Ty::Unidentified(name) => {
                    is(name).then(|| name.clone())
                }
                Ty::ValueRef(name) if seen.insert(name) => {
                    let value = program.values.iter().find(|v| v.name == *name)?;
                    (value.fields.iter()).find_map(|f| within(program, &f.ty, is, seen))
                }
                Ty::Choice(name) if seen.insert(name) => {
                    let choice = program.choices.iter().find(|c| c.name == *name)?;
                    (choice.cases.iter()).find_map(|c| within(program, c, is, seen))
                }
                _ => None,
            }
        }
        within(self.program, ty, is, &mut HashSet::new())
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

    /// The types of the fields of the aggregate or entity `name`, and of
    /// its states.
    fn fields(&self, name: &str) -> &'p [crate::core::Field] {
        let of = self.program.aggregates.iter().find(|a| a.name == name);
        let entity = || self.program.entities.iter().find(|e| e.name == name);
        of.map(|a| &a.fields[..])
            .or_else(|| Some(&entity()?.fields[..]))
            .expect("a declaration")
    }

    fn dims(&self, name: &str) -> &'p [crate::core::Dimension] {
        let of = self.program.aggregates.iter().find(|a| a.name == name);
        let entity = || self.program.entities.iter().find(|e| e.name == name);
        of.map(|a| &a.dims[..])
            .or_else(|| Some(&entity()?.dims[..]))
            .expect("a declaration")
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
            | Expr::EntityState { .. }
            | Expr::ListFind { .. }
            | Expr::ListAll { .. } => false,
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
            } => self.may(&self.fields(owner)[*field].ty) && has(of),
            Expr::StateField {
                of,
                entity,
                dim,
                state,
                index,
            } => {
                let field = &self.dims(entity)[*dim].states[*state].fields[*index];
                self.may(&field.ty) && has(of)
            }
            Expr::Call { function, args } => {
                self.may(&self.program.functions[*function].result) && args.iter().any(has)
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
            Expr::ListMap { of, item } => self.has(&known.with_item(has(of)), item),
            Expr::Else { of, otherwise, .. } => has(of) || has(otherwise),
            Expr::Choose {
                then, otherwise, ..
            } => has(then) || has(otherwise),
        }
    }

    /// The parameters and slots of `f` that have an entity of an aggregate.
    fn known(&self, f: &Function, params: Vec<bool>) -> Has {
        let mut known = Has {
            params,
            slots: f.let_types.iter().map(|ty| self.aggregate(ty)).collect(),
        };
        loop {
            let mut more = false;
            each(&f.body, &mut |s| {
                let (slot, has) = match s {
                    FnStmt::Let { slot, value } => (*slot, self.has(&known, value)),
                    FnStmt::Command {
                        slot: Some(slot),
                        command,
                        ..
                    } => (*slot, self.gives[self.command(command)]),
                    _ => return,
                };
                more |= has && !std::mem::replace(&mut known.slots[slot], true);
            });
            if !more {
                return known;
            }
        }
    }

    fn command(&self, name: &str) -> usize {
        let at = self.program.commands.iter().position(|c| c.name == name);
        at.expect("a command that is called")
    }

    /// The parameters that have an entity of an aggregate whoever calls:
    /// the aggregates.
    fn aggregates(&self, f: &Function) -> Vec<bool> {
        f.params.iter().map(|p| self.aggregate(&p.ty)).collect()
    }

    /// Works out what the commands give each other.
    fn commands(&mut self) {
        loop {
            let mut more = false;
            for (k, command) in self.program.commands.iter().enumerate() {
                let known = self.known(command, self.given[k].clone());
                let mut calls = Vec::new();
                let mut gives = self.gives[k];
                each(&command.body, &mut |s| match s {
                    FnStmt::Command { command, args, .. } => {
                        let has: Vec<bool> = args.iter().map(|a| self.has(&known, a)).collect();
                        calls.push((self.command(command), has));
                    }
                    FnStmt::Return(e) => gives |= self.has(&known, e),
                    _ => {}
                });
                more |= std::mem::replace(&mut self.gives[k], gives) != gives;
                for (callee, has) in calls {
                    for (at, has) in has.into_iter().enumerate().filter(|(_, has)| *has) {
                        more |= has && !std::mem::replace(&mut self.given[callee][at], true);
                    }
                }
            }
            if !more {
                return;
            }
        }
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
            self.dims(entity)[dim].states[state].fields.iter()
        };
        match e {
            Expr::Entity {
                entity,
                fields,
                start,
            } => {
                for (field, e) in self.fields(entity).iter().zip(fields) {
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
                        e => put(&self.fields(entity)[*at].ty, e),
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
            Expr::ListMap { of, item } | Expr::ListAll { of, item, .. } => {
                self.puts(known, of, site, out);
                let known = known.with_item(self.has(known, of));
                self.puts(&known, item, site, out);
            }
            e => (e.children().into_iter()).for_each(|e| self.puts(known, e, site, out)),
        }
    }

    /// Every entity of an aggregate that `f` puts in one. `made` is what a
    /// constructor gives back.
    fn body(&self, f: &Function, params: Vec<bool>, made: Option<&Ty>) -> Vec<Put> {
        let known = self.known(f, params);
        let mut out = Vec::new();
        each(&f.body, &mut |s| match s {
            FnStmt::Let { value, .. } => self.puts(&known, value, None, &mut out),
            FnStmt::Return(e) => {
                self.puts(&known, e, None, &mut out);
                let old = made.and_then(|ty| self.old(&known, ty, e));
                out.extend(old.map(|name| (name, None)));
            }
            FnStmt::Make {
                owner,
                create,
                args,
                site,
                ..
            }
            | FnStmt::Act {
                aggregate: owner,
                action: create,
                args,
                site,
                ..
            } => {
                let of = self.program.bodies.iter().find(|b| b.owner == *owner);
                let of = of.expect("the bodies of a declaration");
                let own = usize::from(matches!(s, FnStmt::Act { .. }));
                let mut called = (of.creates.iter())
                    .chain(&of.drafts)
                    .chain(&of.actions)
                    .chain(&of.deletions);
                let called = called.find(|f| f.name == *create).expect("what is called");
                for (param, arg) in called.params[own..].iter().zip(args) {
                    let old = self.old(&known, &param.ty, arg);
                    out.extend(old.map(|name| (name, Some(*site))));
                }
            }
            _ => {}
        });
        out
    }
}

/// Every statement of `body`, at any depth.
fn each<'b>(body: &'b [FnStmt], visit: &mut dyn FnMut(&'b FnStmt)) {
    for s in body {
        visit(s);
        match s {
            FnStmt::If {
                then, otherwise, ..
            } => {
                each(then, visit);
                each(otherwise, visit);
            }
            FnStmt::For { body, .. } | FnStmt::Repeat { body } => each(body, visit),
            FnStmt::Match { arms, .. } => arms.iter().for_each(|a| each(a, visit)),
            _ => {}
        }
    }
}

/// `E0301` for every entity of an aggregate that is put in another place
/// as if it were new.
pub fn check(program: &Program) -> Vec<Diagnostic> {
    let mut belongs = Belongs {
        program,
        given: Vec::new(),
        gives: Vec::new(),
    };
    belongs.given = (program.commands.iter())
        .map(|c| belongs.aggregates(c))
        .collect();
    belongs.gives = vec![false; program.commands.len()];
    belongs.commands();
    let mut out: Vec<Diagnostic> = Vec::new();
    let mut report = |f: &Function, bodies: Option<&Bodies>, puts: Vec<Put>| {
        for (entity, site) in puts {
            let (path, span) = match (site, bodies) {
                (Some(site), _) => (f.file(site), f.sites[site]),
                (None, Some(bodies)) => (f.path.as_str(), bodies.place(&f.name)),
                (None, None) => unreachable!("a command calls at a place"),
            };
            let d = Diagnostic::new(
                Code::EntityNotNew,
                path,
                span,
                format!(
                    "this puts in a `{entity}` that belongs to an aggregate already; an entity \
                     stays in the one it was put in: make a new `{entity}` with a constructor"
                ),
            )
            .with_expected(format!("a new `{entity}`"))
            .with_found(format!("a `{entity}` of an aggregate"));
            if !out.contains(&d) {
                out.push(d);
            }
        }
    };
    for (command, given) in program.commands.iter().zip(&belongs.given) {
        report(command, None, belongs.body(command, given.clone(), None));
    }
    for bodies in &program.bodies {
        for create in bodies.creates.iter().chain(&bodies.drafts) {
            let puts = belongs.body(create, belongs.aggregates(create), Some(&create.result));
            report(create, Some(bodies), puts);
        }
        for action in bodies.actions.iter().chain(&bodies.deletions) {
            // What the action is of belongs to an aggregate, also when it
            // is an entity.
            let mut params = belongs.aggregates(action);
            params[0] = true;
            let puts = belongs.body(action, params, None);
            report(action, Some(bodies), puts);
        }
    }
    out
}
