//! What an operation gives back is checked at the boundary (SPEC.md
//! §7.37): every invariant of its type, at every place inside it. The
//! check follows from the type alone, for every operation of every
//! effect; `Proofs/Entia/Core/Results.lean` states what it lists.

use super::{BUF, BYTES, Fb, Gen, Helper, get, heap, nullable, rf};
use crate::runtime as rt;
use entia_check::core::{Field, Ty};
use entia_check::run::{FnStmt, Function as RunFunction, OwnRule, Role};
use entia_check::standard::{BROKEN_INVARIANT, BROKEN_RULE};
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// The rules a value's type has that the check runs, with the name of the
/// type each belongs to.
type Rules = Vec<(String, usize)>;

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
        let path = f.local(rf(BUF));
        f.ops([I::RefNull(super::ANY), I::GlobalSet(self.broken_global())]);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(path)]);
        f.get(value);
        self.text(f, operation.as_bytes());
        f.op(I::RefNull(heap(BYTES)));
        f.get(path);
        f.op(I::Call(self.helper_fn(Helper::Check(ty.clone()))));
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

    /// The type of a list of broken rules.
    fn broken_list(&mut self) -> u32 {
        let rule = self.rep(&Ty::ValueRef(BROKEN_RULE.to_string()));
        self.array_of(rule)
    }

    /// Whether a value of type `ty` has anything to check.
    pub(super) fn needs_check(&self, ty: &Ty) -> bool {
        let program = self.program;
        match ty {
            Ty::Refined { base, .. } => {
                !program.rule_chain(ty).is_empty() || self.needs_check(base)
            }
            Ty::Identity { base, .. } => self.needs_check(base),
            Ty::Option(inner) => self.needs_check(inner),
            Ty::List(element) => self.needs_check(element),
            Ty::ValueRef(name) => {
                let index = self.value_index(name);
                !self.value_rules(index).is_empty()
                    || self
                        .value_field_types(index)
                        .iter()
                        .any(|t| self.needs_check(t))
            }
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                program.choices[choice]
                    .cases
                    .iter()
                    .any(|c| self.needs_check(c))
            }
            Ty::EntityRef(name) => {
                let index = self.entity_index(name);
                !self.rules_of(name).1.is_empty() || self.members_need_check(false, index)
            }
            Ty::Aggregate(name) => {
                let a = self.aggregate_index(name);
                let aggregate = &self.program.aggregates[a];
                !aggregate.lists.is_empty()
                    || !self.rules_of(name).1.is_empty()
                    || self.members_need_check(true, a)
            }
            _ => false,
        }
    }

    fn members_need_check(&self, aggregate: bool, owner: usize) -> bool {
        let (fields, states) = self.member_types(aggregate, owner);
        fields.iter().any(|t| self.needs_check(t))
            || states
                .iter()
                .flatten()
                .flatten()
                .any(|t| self.needs_check(t))
    }

    /// The fields of an aggregate or an entity and of each of its states,
    /// with their refinements where the checker gave them.
    fn member_types(&self, aggregate: bool, owner: usize) -> (Vec<Ty>, Vec<Vec<Vec<Ty>>>) {
        let program = self.program;
        let (refined, fields, dims) = if aggregate {
            let a = &program.aggregates[owner];
            (program.aggregate_shapes.get(owner), &a.fields, &a.dims)
        } else {
            let e = &program.entities[owner];
            (program.entity_shapes.get(owner), &e.fields, &e.dims)
        };
        let pick = |given: Option<&Option<Ty>>, erased: &Ty| match given {
            Some(Some(ty)) if ty.erased() == *erased => ty.clone(),
            _ => erased.clone(),
        };
        let fields = fields
            .iter()
            .enumerate()
            .map(|(k, field)| pick(refined.and_then(|r| r.fields.get(k)), &field.ty))
            .collect();
        let states = dims
            .iter()
            .enumerate()
            .map(|(d, dim)| {
                dim.states
                    .iter()
                    .enumerate()
                    .map(|(s, state)| {
                        state
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(k, field)| {
                                let given = refined
                                    .and_then(|r| r.states.get(d))
                                    .and_then(|states| states.get(s))
                                    .and_then(|fields| fields.get(k));
                                pick(given, &field.ty)
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        (fields, states)
    }

    /// The fields of a value with their refinements.
    fn value_field_types(&self, index: usize) -> Vec<Ty> {
        let program = self.program;
        let fields = &program.values[index].fields;
        fields
            .iter()
            .enumerate()
            .map(|(k, field)| {
                match program
                    .value_fields
                    .get(index)
                    .and_then(|types| types.get(k))
                {
                    Some(ty) if ty.erased() == field.ty => ty.clone(),
                    _ => field.ty.clone(),
                }
            })
            .collect()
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
            Ty::Refined { .. } => {
                self.check_part(&mut f, value, ty.plain(), operation, identity, path);
                for (name, rule) in self.program.rule_chain(ty) {
                    let owner = self.program.invariants[rule].value;
                    let type_name = self.program.refinements[owner].name.clone();
                    f.get(value);
                    f.ops([I::Call(self.rule_fn(rule)), I::I32Eqz]);
                    f.op(I::If(BlockType::Empty));
                    self.entry(&mut f, operation, identity, path, &type_name, &name);
                    f.op(I::End);
                }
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
                let types = self.value_field_types(index);
                let names: Vec<String> = self.program.values[index]
                    .fields
                    .iter()
                    .map(|field| field.name.clone())
                    .collect();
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
                for (rule_name, rule) in self.value_rules(index) {
                    for k in 0..names.len() {
                        f.ops([I::LocalGet(value), get(struct_ty, k as u32)]);
                    }
                    f.ops([I::Call(self.value_rule_fn(rule)), I::I32Eqz]);
                    f.op(I::If(BlockType::Empty));
                    self.entry(&mut f, operation, identity, path, name, &rule_name);
                    f.op(I::End);
                }
            }
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                let cases = self.program.choices[choice].cases.clone();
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
                self.check_members(&mut f, false, index, value, operation, identity, path);
                self.check_invariants(&mut f, name, value, (operation, identity, path));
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
                self.check_members(&mut f, true, a, value, operation, named, path);
                self.check_identities(&mut f, a, value, operation, named, path);
                self.check_invariants(&mut f, name, value, (operation, named, path));
            }
            _ => {}
        }
        f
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
        let (fields, states) = self.member_types(aggregate, owner);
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
                    match ty {
                        Ty::String | Ty::Date | Ty::Instant | Ty::Decimal => {
                            f.op(I::Call(rt::PUT_BYTES))
                        }
                        Ty::Int => f.op(I::Call(rt::PUT_I64)),
                        other => {
                            let json = self.json_fn(other);
                            f.op(I::Call(json));
                        }
                    }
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
    /// (SPEC.md §7.14.1, §7.37.1): an entity whose identity an entity before
    /// it has, earlier in its list or in an earlier owned list of the same
    /// entity type (the order of §12.3, 4), breaks `uniqueIdentity`, once.
    fn check_identities(
        &mut self,
        f: &mut Fb,
        a: usize,
        value: u32,
        operation: u32,
        identity: u32,
        path: u32,
    ) {
        let program = self.program;
        let aggregate = &program.aggregates[a];
        let shape = self.aggregates[a].clone();
        let lists = self.owned_lists(&shape);
        for (l, &(field, index)) in lists.iter().enumerate() {
            let entity = self.entities[index].clone();
            let list_ty = aggregate.fields[field].ty.clone();
            let Ty::List(element) = &list_ty else {
                unreachable!("an owned list is a list")
            };
            let earlier: Vec<usize> = (lists[..l].iter())
                .filter(|(_, e)| *e == index)
                .map(|(m, _)| *m)
                .collect();
            let key_field = program.entities[index].key;
            let key_ty = entity.fields[key_field].ty.clone();
            let array = self.rep(&list_ty);
            let list = f.local(array);
            let i = f.local(ValType::I32);
            let n = f.local(ValType::I32);
            let key = f.local(self.rep(&key_ty));
            let clash = f.local(ValType::I32);
            let at = f.local(rf(BUF));
            f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(field))]);
            f.set(list);
            let name = aggregate.fields[field].name.clone();
            let entity_name = program.entities[index].name.clone();
            let mut read = Fb::new(0);
            self.element(&mut read, element);
            f.get(list);
            f.ops([
                I::ArrayLen,
                I::LocalSet(n),
                I::I32Const(0),
                I::LocalSet(i),
                I::Block(BlockType::Empty),
                I::Loop(BlockType::Empty),
                I::LocalGet(i),
                I::LocalGet(n),
                I::I32GeU,
                I::BrIf(1),
            ]);
            f.get(list);
            f.op(I::LocalGet(i));
            f.ops(read.code.clone());
            f.op(get(entity.ty, entity.field_slot(key_field)));
            f.set(key);
            // Earlier in its own list: the first with it comes before.
            let found = self.find(f, list, element, Some((&entity, key_field)), key);
            f.ops([
                I::LocalGet(found),
                I::LocalGet(i),
                I::I32LtS,
                I::LocalSet(clash),
            ]);
            for m in &earlier {
                let other = f.local(array);
                f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(*m))]);
                f.set(other);
                let found = self.find(f, other, element, Some((&entity, key_field)), key);
                f.ops([
                    I::LocalGet(found),
                    I::I32Const(0),
                    I::I32GeS,
                    I::LocalGet(clash),
                    I::I32Or,
                    I::LocalSet(clash),
                ]);
            }
            f.ops([I::LocalGet(clash), I::If(BlockType::Empty)]);
            let named = self.path_field(f, path, &name);
            f.ops([I::Call(rt::BUF_NEW), I::LocalSet(at)]);
            f.get(at);
            f.get(named);
            f.op(I::Call(rt::PUT_BUF));
            self.put(f, at, "[");
            f.get(at);
            f.get(key);
            match &key_ty {
                Ty::String | Ty::Date | Ty::Instant | Ty::Decimal => f.op(I::Call(rt::PUT_BYTES)),
                Ty::Int => f.op(I::Call(rt::PUT_I64)),
                other => {
                    let json = self.json_fn(other);
                    f.op(I::Call(json));
                }
            }
            self.put(f, at, "]");
            self.entry(f, operation, identity, at, &entity_name, "uniqueIdentity");
            f.op(I::End);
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
        f.op(I::LocalGet(operation));
        f.op(I::LocalGet(identity));
        f.get(path);
        f.ops([get(BUF, 1), I::If(BlockType::Result(field))]);
        f.get(path);
        f.op(I::Call(rt::BUF_TEXT));
        f.ops([I::Else, I::RefNull(heap(BYTES)), I::End]);
        self.text(f, ty.as_bytes());
        self.text(f, name.as_bytes());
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
