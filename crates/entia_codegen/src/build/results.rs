//! What an operation gives back is checked at the boundary (SPEC.md
//! §7.37): every invariant of its type, at every place inside it. The
//! check follows from the type alone, for every operation of every
//! effect; `Proofs/Entia/Core/Results.lean` states what it lists.

use super::{BUF, BYTES, Fb, Gen, Helper, Shape, get, heap, nullable, rf};
use crate::runtime as rt;
use entia_check::core::{Field, Ty};
use entia_check::run::{FnStmt, Function as RunFunction, Members, OwnRule, Role, unreadable};
use entia_check::standard::{BROKEN_INVARIANT, BROKEN_RULE};
use std::collections::HashMap;
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// The rules a value's type has that the check runs, with the name of the
/// type each belongs to.
type Rules = Vec<(String, usize)>;

/// What a walk over owned entities does with each, and the lists to it.
type Visit<'v, B> = dyn FnMut(&mut B, &mut Fb, Visited, &[Owned]) + 'v;

/// An entity that a walk over all an aggregate owns comes to: its type, and
/// the local it is in.
struct Visited {
    entity: usize,
    item: u32,
}

/// A list on the way to an entity: its name, and the identity in it of the
/// entity on the way.
struct Owned {
    list: String,
    key: u32,
    key_ty: Ty,
}

/// Adds one to local `count`.
fn next(f: &mut Fb, count: u32) {
    f.ops([
        I::LocalGet(count),
        I::I32Const(1),
        I::I32Add,
        I::LocalSet(count),
    ]);
}

impl Gen<'_> {
    /// Checks the value in local `value`, given by `operation`, against
    /// every invariant of its type `ty` (with its refinements). When one or
    /// more are broken the command fails with `BrokenInvariant`, listing
    /// them (SPEC.md §7.37.2). A type with nothing to check makes no code.
    pub(super) fn check_result(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        value: u32,
        ty: &Ty,
        operation: &str,
    ) {
        if !self.needs_check(ty) {
            return;
        }
        f.ops([I::RefNull(super::ANY), I::GlobalSet(self.broken_global())]);
        self.check_from(f, value, ty, operation);
        // A rule that failed to run (`Overflow`, `TooDeep`) fails the
        // command as it is.
        self.unless_failed(f, function, lets);
        f.ops([
            I::GlobalGet(self.broken_global()),
            I::RefIsNull,
            I::I32Eqz,
            I::If(BlockType::Empty),
        ]);
        let list = self.broken_list();
        f.ops([
            I::GlobalGet(self.broken_global()),
            I::RefCastNonNull(heap(list)),
        ]);
        let failure = self.make_value(f, BROKEN_INVARIANT);
        self.fail(f, function, lets, BROKEN_INVARIANT, failure);
        f.op(I::End);
    }

    /// Adds to the broken rules what the value in local `value`, which `from`
    /// gave, breaks of its type `ty`.
    fn check_from(&mut self, f: &mut Fb, value: u32, ty: &Ty, from: &str) {
        let path = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(path)]);
        self.making_nothing(f, |g, f| {
            f.get(value);
            g.name(f, from);
            f.op(I::RefNull(heap(BYTES)));
            f.get(path);
            f.op(I::Call(g.helper_fn(Helper::Check(ty.clone()))));
        });
    }

    /// Reads argument `p` of a command, for its parameter `name` of type
    /// `ty`, into local `value`, as what a store gives is read and checked
    /// (SPEC.md §7.26.6). What is wrong with it is added to the broken
    /// rules, with the parameter in the place of the operation.
    pub(super) fn argument(&mut self, f: &mut Fb, p: usize, name: &str, ty: &Ty, value: u32) {
        let plain = ty.plain();
        f.op(I::I32Const(p as i32));
        self.name_out(f, &plain.text());
        f.ops([
            self.import(super::ARGUMENT),
            I::If(BlockType::Empty),
            I::Call(self.helper_fn(Helper::Read(plain.clone()))),
        ]);
        f.set(value);
        f.op(self.import(super::IMPORT_LEAVE));
        if self.needs_check(ty) {
            self.check_from(f, value, ty, name);
        }
        f.op(I::Else);
        let (from, nothing) = (f.local(rf(BYTES)), f.local(nullable(rf(BYTES))));
        let path = f.local(rf(BUF));
        self.name(f, name);
        f.set(from);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(path)]);
        self.entry(f, from, nothing, path, &ty.text(), &unreadable(ty));
        f.op(I::End);
    }

    /// Writes the broken rules of the arguments, as the items of a JSON
    /// list, to the buffer in local `out` (SPEC.md §7.26.6).
    pub(super) fn put_broken_arguments(&mut self, f: &mut Fb, out: u32) {
        let array = self.broken_list();
        let rule = Ty::ValueRef(BROKEN_RULE.to_string());
        let ty = self.values[self.value_index(BROKEN_RULE)];
        let (list, item) = (f.local(rf(array)), f.local(self.rep(&rule)));
        let (i, n) = (f.local(ValType::I32), f.local(ValType::I32));
        f.ops([
            I::GlobalGet(self.broken_global()),
            I::RefCastNonNull(heap(array)),
            I::LocalTee(list),
            I::ArrayLen,
            I::LocalSet(n),
        ]);
        rt::count_loop(f, i, n, |f| {
            f.get(list);
            f.op(I::LocalGet(i));
            self.element(f, &rule);
            f.set(item);
            f.ops([I::LocalGet(i), I::If(BlockType::Empty)]);
            self.put(f, out, ",");
            f.op(I::End);
            // The parameter is in the place of the operation.
            for (before, field) in [
                ("{\"parameter\":", 0),
                (",\"type\":", 3),
                (",\"invariant\":", 4),
            ] {
                self.put(f, out, before);
                f.get(out);
                f.get(item);
                f.ops([get(ty, field), I::Call(rt::PUT_STR)]);
            }
            self.put(f, out, "}");
        });
    }

    /// The type of a list of broken rules.
    fn broken_list(&mut self) -> u32 {
        let rule = self.rep(&Ty::ValueRef(BROKEN_RULE.to_string()));
        self.array_of(rule)
    }

    /// Whether a value of type `ty` has anything to check.
    pub(super) fn needs_check(&self, ty: &Ty) -> bool {
        self.checks_in(ty, &mut Vec::new())
    }

    /// The same, but for the declarations `seen` before, which may hold
    /// themselves: whether one has is asked of each once.
    fn checks_in<'t>(&'t self, ty: &'t Ty, seen: &mut Vec<&'t str>) -> bool {
        let program = self.program;
        let (name, own) = match ty {
            Ty::Refined { base, .. } => {
                return !program.rule_chain(ty).is_empty() || self.checks_in(base, seen);
            }
            Ty::Identity { base: of, .. } | Ty::Option(of) | Ty::List(of) => {
                return self.checks_in(of, seen);
            }
            Ty::ValueRef(name) => (name, !self.value_rules(self.value_index(name)).is_empty()),
            Ty::Choice(name) => (name, false),
            Ty::EntityRef(name) => (name, !self.rules_of(name).1.is_empty()),
            Ty::Aggregate(name) => {
                let aggregate = &program.aggregates[self.aggregate_index(name)];
                let rules = !self.rules_of(name).1.is_empty();
                (name, rules || !aggregate.lists.is_empty())
            }
            _ => return false,
        };
        if own || seen.contains(&name.as_str()) {
            return own;
        }
        seen.push(name);
        let members = program.members_of(name);
        (members.fields.iter())
            .chain(members.states.iter().flatten().flatten())
            .any(|t| self.checks_in(t, seen))
    }

    /// The invariants of a value, by their index among the invariants.
    fn value_rules(&self, index: usize) -> Rules {
        let program = self.program;
        program
            .invariants
            .iter()
            .enumerate()
            .filter(|(_, i)| !i.refinement && i.value == index)
            .map(|(k, i)| (i.name.clone(), k))
            .collect()
    }

    /// The invariants of an aggregate or an entity, and its place among the
    /// `bodies`.
    fn rules_of(&self, name: &str) -> (usize, &[OwnRule]) {
        let bodies = &self.program.bodies;
        let k = (bodies.iter())
            .position(|b| b.owner == name)
            .expect("every aggregate and entity has bodies");
        (k, &bodies[k].invariants)
    }

    /// Reports the invariants of the aggregate or entity `name` in local
    /// `value` that are false.
    fn check_invariants(
        &mut self,
        f: &mut Fb,
        name: &str,
        value: u32,
        (operation, identity, path): (u32, u32, u32),
    ) {
        let (k, rules) = self.rules_of(name);
        let rules: Vec<String> = rules.iter().map(|rule| rule.name.clone()).collect();
        for (j, rule) in rules.iter().enumerate() {
            f.op(I::LocalGet(value));
            f.ops([I::Call(self.invariant_fn(k, j)), I::I32Eqz]);
            f.op(I::If(BlockType::Empty));
            self.entry(f, operation, identity, path, name, rule);
            f.op(I::End);
        }
    }

    /// The type a check helper takes its value as.
    pub(super) fn check_params(&mut self, ty: &Ty) -> Vec<ValType> {
        let (text, buf) = (rf(BYTES), rf(BUF));
        vec![self.rep(&ty.erased()), text, nullable(text), buf]
    }

    /// The body of the helper `(value, operation, identity, path)` that adds
    /// to the broken rules one for every invariant the value of type `ty`
    /// breaks (SPEC.md §7.37.2): `identity` is that of the aggregate the
    /// value is in, or nothing, and `path` where the value is inside it. What is inside the value comes first,
    /// then its own rules.
    pub(super) fn check_helper(&mut self, ty: &Ty) -> Fb {
        let mut f = Fb::new(4);
        let (value, operation, identity, path) = (0, 1, 2, 3);
        match ty {
            Ty::Refined { name: of, base } => {
                let before = self.broken_count(&mut f);
                self.check_part(&mut f, value, base, operation, identity, path);
                self.when_sound(&mut f, before, |g, f| {
                    for (name, rule) in g.program.rule_chain(ty) {
                        let owner = g.program.invariants[rule].value;
                        // Those of what it refines are checked with the base.
                        if g.program.refinements[owner].name != *of {
                            continue;
                        }
                        f.get(value);
                        f.ops([I::Call(g.rule_fn(rule)), I::I32Eqz]);
                        f.op(I::If(BlockType::Empty));
                        g.entry(f, operation, identity, path, of, &name);
                        f.op(I::End);
                    }
                });
            }
            Ty::Identity { base, .. } => {
                self.check_part(&mut f, value, base, operation, identity, path)
            }
            Ty::Option(inner) => {
                if self.needs_check(inner) {
                    let erased = inner.erased();
                    f.ops([I::LocalGet(value), I::RefIsNull, I::I32Eqz]);
                    f.op(I::If(BlockType::Empty));
                    f.op(I::LocalGet(value));
                    self.unwrap(&mut f, &erased);
                    f.get(operation);
                    f.get(identity);
                    f.get(path);
                    f.op(I::Call(self.helper_fn(Helper::Check((**inner).clone()))));
                    f.op(I::End);
                }
            }
            Ty::List(element) => self.check_list(&mut f, element, value, operation, identity, path),
            Ty::ValueRef(name) => {
                let index = self.value_index(name);
                let struct_ty = self.values[index];
                let types = self.program.members_of(name).fields.clone();
                let names: Vec<String> = self.program.values[index]
                    .fields
                    .iter()
                    .map(|field| field.name.clone())
                    .collect();
                let before = self.broken_count(&mut f);
                for (k, (field, ty)) in names.iter().zip(&types).enumerate() {
                    if !self.needs_check(ty) {
                        continue;
                    }
                    let inner = f.local(self.rep(&ty.erased()));
                    f.ops([I::LocalGet(value), get(struct_ty, k as u32)]);
                    f.set(inner);
                    let at = self.path_field(&mut f, path, field);
                    self.check_part(&mut f, inner, ty, operation, identity, at);
                }
                self.when_sound(&mut f, before, |g, f| {
                    for (rule_name, rule) in g.value_rules(index) {
                        for k in 0..names.len() {
                            f.ops([I::LocalGet(value), get(struct_ty, k as u32)]);
                        }
                        f.ops([I::Call(g.value_rule_fn(rule)), I::I32Eqz]);
                        f.op(I::If(BlockType::Empty));
                        g.entry(f, operation, identity, path, name, &rule_name);
                        f.op(I::End);
                    }
                });
            }
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                let cases = self.program.members_of(name).fields.clone();
                for (k, case) in cases.iter().enumerate() {
                    if !self.needs_check(case) {
                        continue;
                    }
                    let inner = f.local(self.rep(&case.erased()));
                    f.ops([
                        I::LocalGet(value),
                        get(self.choices[choice], 0),
                        I::I32Const(k as i32),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                        I::LocalGet(value),
                    ]);
                    self.take_case(&mut f, choice, k);
                    f.set(inner);
                    self.check_part(&mut f, inner, case, operation, identity, path);
                    f.op(I::End);
                }
            }
            Ty::EntityRef(name) => {
                let index = self.entity_index(name);
                let before = self.broken_count(&mut f);
                self.check_members(&mut f, false, index, value, operation, identity, path);
                self.when_sound(&mut f, before, |g, f| {
                    g.check_invariants(f, name, value, (operation, identity, path));
                });
            }
            Ty::Aggregate(name) => {
                let a = self.aggregate_index(name);
                // Every entry names the aggregate by its identity: a text
                // is itself, and any other its JSON.
                let named = f.local(rf(BYTES));
                let shape = self.aggregates[a].clone();
                let k = self.program.aggregates[a].key;
                let ty = self.program.aggregates[a].fields[k].ty.clone();
                match ty {
                    Ty::String | Ty::Date | Ty::Instant | Ty::Decimal => {
                        f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(k))]);
                    }
                    ty => {
                        let buf = f.local(rf(BUF));
                        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
                        f.get(buf);
                        f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(k))]);
                        f.op(I::Call(self.json_fn(&ty)));
                        f.get(buf);
                        f.op(I::Call(rt::BUF_TEXT));
                    }
                }
                f.set(named);
                let before = self.broken_count(&mut f);
                self.check_members(&mut f, true, a, value, operation, named, path);
                self.check_identities(&mut f, a, value, operation, named, path);
                self.when_sound(&mut f, before, |g, f| {
                    g.check_invariants(f, name, value, (operation, named, path));
                });
            }
            _ => {}
        }
        f
    }

    /// How many broken rules there are now: leaves its local.
    fn broken_count(&mut self, f: &mut Fb) -> u32 {
        let count = f.local(ValType::I32);
        self.count_broken(f);
        f.op(I::LocalSet(count));
        count
    }

    /// The number of broken rules, on the stack.
    fn count_broken(&mut self, f: &mut Fb) {
        let list = self.broken_list();
        f.ops([
            I::GlobalGet(self.broken_global()),
            I::RefIsNull,
            I::If(BlockType::Result(ValType::I32)),
            I::I32Const(0),
            I::Else,
            I::GlobalGet(self.broken_global()),
            I::RefCastNonNull(heap(list)),
            I::ArrayLen,
            I::End,
        ]);
    }

    /// Runs what `rules` makes, the own rules of a value, only when no rule was
    /// broken since there were `before`, that is, in what the value has inside:
    /// they are proved to have a meaning for sound ones only (SPEC.md §7.37.1).
    fn when_sound(&mut self, f: &mut Fb, before: u32, rules: impl FnOnce(&mut Self, &mut Fb)) {
        self.count_broken(f);
        f.ops([I::LocalGet(before), I::I32Eq, I::If(BlockType::Empty)]);
        rules(self, f);
        f.op(I::End);
    }

    /// Checks the value in local `value` of type `ty`, when it has
    /// anything to check.
    fn check_part(
        &mut self,
        f: &mut Fb,
        value: u32,
        ty: &Ty,
        operation: u32,
        identity: u32,
        path: u32,
    ) {
        if !self.needs_check(ty) {
            return;
        }
        f.get(value);
        f.get(operation);
        f.get(identity);
        f.get(path);
        f.op(I::Call(self.helper_fn(Helper::Check(ty.clone()))));
    }

    /// The fields and the state fields of the aggregate or entity in local
    /// `value`.
    #[allow(clippy::too_many_arguments)]
    fn check_members(
        &mut self,
        f: &mut Fb,
        aggregate: bool,
        owner: usize,
        value: u32,
        operation: u32,
        identity: u32,
        path: u32,
    ) {
        let shape = self.shape(aggregate, owner);
        let program = self.program;
        let name = match aggregate {
            true => &program.aggregates[owner].name,
            false => &program.entities[owner].name,
        };
        let Members { fields, states, .. } = program.members_of(name);
        for (k, ty) in fields.iter().enumerate() {
            if !self.needs_check(ty) {
                continue;
            }
            let inner = f.local(self.rep(&ty.erased()));
            f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(k))]);
            f.set(inner);
            let at = self.path_field(f, path, &shape.fields[k].name);
            self.check_part(f, inner, ty, operation, identity, at);
        }
        for (d, dim) in shape.dims.iter().enumerate() {
            let base = shape.dim_base[d];
            for (s, state) in dim.states.iter().enumerate() {
                let types = &states[d][s];
                if !types.iter().any(|t| self.needs_check(t)) {
                    continue;
                }
                let state_ty = base + 1 + s as u32;
                let held = f.local(rf(state_ty));
                f.ops([
                    I::LocalGet(value),
                    get(shape.ty, shape.dim_slot(d)),
                    I::RefTestNonNull(heap(state_ty)),
                    I::If(BlockType::Empty),
                    I::LocalGet(value),
                    get(shape.ty, shape.dim_slot(d)),
                    I::RefCastNonNull(heap(state_ty)),
                ]);
                f.set(held);
                let at_dim = self.path_field(f, path, &dim.name);
                for (k, ty) in types.iter().enumerate() {
                    if !self.needs_check(ty) {
                        continue;
                    }
                    let inner = f.local(self.rep(&ty.erased()));
                    f.get(held);
                    f.op(get(state_ty, k as u32));
                    f.set(inner);
                    let at = self.path_field(f, at_dim, &state.fields[k].name);
                    self.check_part(f, inner, ty, operation, identity, at);
                }
                f.op(I::End);
            }
        }
    }

    /// Every element of the list in local `value`; the entities of an
    /// owned list by their identity.
    fn check_list(
        &mut self,
        f: &mut Fb,
        element: &Ty,
        value: u32,
        operation: u32,
        identity: u32,
        path: u32,
    ) {
        let erased = element.erased();
        let entity = match element {
            Ty::EntityRef(name) => Some(name.clone()),
            _ => None,
        };
        let i = f.local(ValType::I32);
        let n = f.local(ValType::I32);
        let item = f.local(self.rep(&erased));
        let at = f.local(rf(BUF));
        let checks = self.needs_check(element);
        let mut read = Fb::new(0);
        self.element(&mut read, &erased);
        let read = read.code;
        f.ops([I::LocalGet(value), I::ArrayLen, I::LocalSet(n)]);
        let key = entity.as_ref().map(|name| {
            let index = self.entity_index(name);
            let shape = self.entities[index].clone();
            let k = self.program.entities[index].key;
            let ty = self.program.entities[index].fields[k].ty.clone();
            (shape, k, ty)
        });
        f.ops([
            I::I32Const(0),
            I::LocalSet(i),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(i),
            I::LocalGet(n),
            I::I32GeU,
            I::BrIf(1),
        ]);
        f.ops([I::LocalGet(value), I::LocalGet(i)]);
        f.ops(read.clone());
        f.set(item);
        // The place: `lines[L1]` for an entity, `tags[2]` otherwise; an
        // aggregate is named by its identity in each entry instead.
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(at)]);
        f.get(at);
        f.get(path);
        f.op(I::Call(rt::PUT_BUF));
        if !matches!(element, Ty::Aggregate(_)) {
            self.put(f, at, "[");
            match &key {
                Some((shape, k, ty)) => {
                    f.get(at);
                    f.ops([I::LocalGet(item), get(shape.ty, shape.field_slot(*k))]);
                    self.put_word(f, ty);
                }
                None => {
                    f.get(at);
                    f.ops([I::LocalGet(i), I::I64ExtendI32U, I::Call(rt::PUT_I64)]);
                }
            }
            self.put(f, at, "]");
        }
        if checks {
            f.get(item);
            f.get(operation);
            f.get(identity);
            f.get(at);
            f.op(I::Call(self.helper_fn(Helper::Check(element.clone()))));
        }
        f.ops([
            I::LocalGet(i),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(i),
            I::Br(0),
            I::End,
            I::End,
        ]);
    }

    /// The identities of the entities of the aggregate in local `value`
    /// (SPEC.md §7.14.1, §7.37.1): an entity whose identity an entity of its
    /// type before it has, in whichever owned list at whatever depth, breaks
    /// `uniqueIdentity`, once.
    fn check_identities(
        &mut self,
        f: &mut Fb,
        a: usize,
        value: u32,
        operation: u32,
        identity: u32,
        path: u32,
    ) {
        let shape = self.aggregates[a].clone();
        // Per entity type, every entity of it in the order they are walked,
        // and how far a walk has come among them.
        let mut every: HashMap<usize, (u32, u32, u32)> = HashMap::new();
        for (entity, array) in self.entities_in(&shape) {
            every.entry(entity).or_insert_with(|| {
                let (all, come) = (f.local(rf(array)), f.local(ValType::I32));
                f.ops([I::I32Const(0), I::LocalSet(come)]);
                (array, all, come)
            });
        }
        let mut arrays: Vec<(u32, u32, u32)> = every.values().copied().collect();
        arrays.sort_unstable();
        self.walk_owned(f, &shape, value, &mut Vec::new(), &mut |_, f, at, _| {
            next(f, every[&at.entity].2);
        });
        for (array, all, come) in &arrays {
            f.ops([I::LocalGet(*come), I::ArrayNewDefault(*array)]);
            f.set(*all);
            f.ops([I::I32Const(0), I::LocalSet(*come)]);
        }
        self.walk_owned(f, &shape, value, &mut Vec::new(), &mut |_, f, at, _| {
            let (array, all, come) = every[&at.entity];
            f.get(all);
            f.op(I::LocalGet(come));
            f.get(at.item);
            f.op(I::ArraySet(array));
            next(f, come);
        });
        for (_, _, come) in &arrays {
            f.ops([I::I32Const(0), I::LocalSet(*come)]);
        }
        self.walk_owned(
            f,
            &shape,
            value,
            &mut Vec::new(),
            &mut |this, f, at, way| {
                let (_, all, come) = every[&at.entity];
                let entity = this.entities[at.entity].clone();
                let decl = &this.program.entities[at.entity];
                let element = Ty::EntityRef(decl.name.clone());
                let key = way[way.len() - 1].key;
                // The first with this identity comes before.
                let found = this.find(f, all, &element, Some((&entity, decl.key)), key);
                f.ops([
                    I::LocalGet(found),
                    I::LocalGet(come),
                    I::I32LtS,
                    I::If(BlockType::Empty),
                ]);
                let mut at = path;
                for step in way {
                    at = this.path_field(f, at, &step.list);
                    this.put(f, at, "[");
                    f.get(at);
                    f.get(step.key);
                    this.put_word(f, &step.key_ty);
                    this.put(f, at, "]");
                }
                this.entry(f, operation, identity, at, &decl.name, "uniqueIdentity");
                f.op(I::End);
                next(f, come);
            },
        );
    }

    /// Every entity type that is owned in `shape`, at any depth, with the
    /// type of a list of it.
    fn entities_in(&mut self, shape: &Shape) -> Vec<(usize, u32)> {
        let mut out = Vec::new();
        for (field, entity) in self.owned_lists(shape) {
            let array = self.array_type(&shape.fields[field].ty.clone());
            out.push((entity, array));
            let inner = self.entities[entity].clone();
            out.extend(self.entities_in(&inner));
        }
        out
    }

    /// Runs `visit` for every entity owned by what is in local `value`, at
    /// any depth: the entities of each list in order, each before those it
    /// owns. `way` is the lists to it, the last its own.
    fn walk_owned(
        &mut self,
        f: &mut Fb,
        shape: &Shape,
        value: u32,
        way: &mut Vec<Owned>,
        visit: &mut Visit<'_, Self>,
    ) {
        for (field, entity) in self.owned_lists(shape) {
            let inner = self.entities[entity].clone();
            let k = self.program.entities[entity].key;
            let list_ty = shape.fields[field].ty.clone();
            let Ty::List(element) = &list_ty else {
                unreachable!("an owned list is a list")
            };
            let element = &**element;
            let key_ty = inner.fields[k].ty.clone();
            let list = f.local(self.rep(&list_ty));
            let (i, n) = (f.local(ValType::I32), f.local(ValType::I32));
            let item = f.local(self.rep(element));
            let key = f.local(self.rep(&key_ty));
            f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(field))]);
            f.set(list);
            f.get(list);
            f.ops([I::ArrayLen, I::LocalSet(n)]);
            way.push(Owned {
                list: shape.fields[field].name.clone(),
                key,
                key_ty,
            });
            rt::count_loop(f, i, n, |f| {
                f.get(list);
                f.op(I::LocalGet(i));
                self.element(f, element);
                f.set(item);
                f.get(item);
                f.op(get(inner.ty, inner.field_slot(k)));
                f.set(key);
                visit(self, f, Visited { entity, item }, way);
                self.walk_owned(f, &inner, item, way, visit);
            });
            way.pop();
        }
    }

    /// Puts a value of type `ty` as its word, without quotes (SPEC.md §7.30.3):
    /// in a text with expressions inside, and an identity in a path. On the
    /// stack are the buffer and the value. An identity of several fields is
    /// written as JSON.
    pub(super) fn put_word(&mut self, f: &mut Fb, ty: &Ty) {
        match ty {
            Ty::String | Ty::Date | Ty::Instant | Ty::Decimal => f.op(I::Call(rt::PUT_BYTES)),
            Ty::Int => f.op(I::Call(rt::PUT_I64)),
            other => {
                let json = self.json_fn(other);
                f.op(I::Call(json));
            }
        }
    }

    /// A new path: the one in local `path` and `.name` (just `name` at the
    /// start); leaves its local.
    fn path_field(&mut self, f: &mut Fb, path: u32, name: &str) -> u32 {
        let at = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(at)]);
        f.get(at);
        f.get(path);
        f.op(I::Call(rt::PUT_BUF));
        f.get(path);
        f.ops([get(BUF, 1), I::If(BlockType::Empty)]);
        self.put(f, at, ".");
        f.op(I::End);
        self.put(f, at, name);
        at
    }

    /// Adds a broken rule: the operation, the identity and the place when
    /// there are, the type and the invariant.
    fn entry(
        &mut self,
        f: &mut Fb,
        operation: u32,
        identity: u32,
        path: u32,
        ty: &str,
        name: &str,
    ) {
        let text = Ty::Option(Box::new(Ty::String));
        let field = self.rep(&text);
        f.get(operation);
        f.get(identity);
        f.get(path);
        f.ops([get(BUF, 1), I::If(BlockType::Result(field))]);
        f.get(path);
        f.op(I::Call(rt::BUF_TEXT));
        f.ops([I::Else, I::RefNull(heap(BYTES)), I::End]);
        self.name(f, ty);
        self.name(f, name);
        let rule = self.make_value(f, BROKEN_RULE);
        let array = self.broken_list();
        let list = f.local(rf(array));
        f.ops([
            I::GlobalGet(self.broken_global()),
            I::RefIsNull,
            I::If(BlockType::Result(rf(array))),
            I::ArrayNewFixed {
                array_type_index: array,
                array_size: 0,
            },
            I::Else,
            I::GlobalGet(self.broken_global()),
            I::RefCastNonNull(heap(array)),
            I::End,
        ]);
        f.set(list);
        let new = Self::with(f, array, list, rule);
        f.get(new);
        f.op(I::GlobalSet(self.broken_global()));
    }

    /// The function that checks invariant `rule` of `bodies[k]`.
    fn invariant_fn(&mut self, k: usize, rule: usize) -> u32 {
        if let Some(index) = self.body_rules.get(&(k, rule)) {
            return *index;
        }
        let bodies = &self.program.bodies[k];
        let OwnRule { name, expr, .. } = &bodies.invariants[rule];
        let whole = Field {
            name: String::new(),
            ty: self.whole(&bodies.owner),
        };
        let index = self.tester(format!("rule {}.{name}", bodies.owner), vec![whole], expr);
        self.body_rules.insert((k, rule), index);
        index
    }

    /// The function `(fields...) -> i32` that checks the invariant of a
    /// value with this index among the invariants: `Param k` is field `k`.
    pub(super) fn value_rule_fn(&mut self, rule: usize) -> u32 {
        if let Some(index) = self.rules.get(&rule) {
            return *index;
        }
        let program = self.program;
        let invariant = &program.invariants[rule];
        let fields: Vec<Field> = program.values[invariant.value].fields.clone();
        let function = RunFunction {
            name: invariant.name.clone(),
            params: fields.clone(),
            result: Ty::Bool,
            requires: Vec::new(),
            path: String::new(),
            sites: Vec::new(),
            let_types: Vec::new(),
            body: vec![FnStmt::Return(invariant.expr.clone())],
            commits: Vec::new(),
            fails: Vec::new(),
            pasted: Vec::new(),
            read_names: Default::default(),
            declared: None,
            role: Role::Plain,
            refined: Default::default(),
        };
        let params: Vec<ValType> = fields.iter().map(|f| self.rep(&f.ty)).collect();
        let index = self.funcs.len() as u32;
        self.funcs.push(super::Func {
            name: format!("rule {}", invariant.name),
            params: params.clone(),
            results: vec![ValType::I32],
            body: None,
        });
        self.rules.insert(rule, index);
        let mut f = Fb::new(params.len() as u32);
        self.statements(&mut f, &function, &[], &function.body);
        f.op(I::Unreachable);
        self.funcs[index as usize].body = Some(f);
        index
    }
}
