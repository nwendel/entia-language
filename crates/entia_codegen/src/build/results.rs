//! What an operation gives back is checked at the boundary (SPEC.md
//! §7.37): every invariant of its type, at every place inside it. The
//! check follows from the type alone, for every operation of every
//! effect; `Proofs/Entia/Core/Results.lean` states what it lists.

use super::{BUF, Fb, Gen, Helper, get, heap, rf, stores::FAILED_STORE};
use crate::runtime as rt;
use entia_check::core::{Field, Ty};
use entia_check::run::{FnStmt, Function as RunFunction, OwnRule};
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
        let broken = f.local(rf(BUF));
        let head = f.local(rf(BUF));
        let path = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(broken)]);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(head)]);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(path)]);
        self.put(f, head, &format!("{{\"operation\":\"{operation}\""));
        f.get(value);
        f.get(broken);
        f.get(head);
        f.get(path);
        f.op(I::Call(self.helper_fn(Helper::Check(ty.clone()))));
        // A rule that failed to run (`Overflow`, `TooDeep`) fails the
        // command as it is.
        self.unless_failed(f, function, lets);
        f.get(broken);
        f.ops([get(BUF, 1), I::If(BlockType::Empty)]);
        let out = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(out)]);
        self.put(f, out, "\"name\":\"BrokenInvariant\",\"broken\":[");
        f.get(out);
        f.get(broken);
        f.op(I::Call(rt::PUT_BUF));
        self.put(f, out, "]");
        f.get(out);
        f.op(I::GlobalSet(super::FAIL));
        f.ops([I::I32Const(FAILED_STORE), I::GlobalSet(self.overflow())]);
        self.leave(f, function, lets);
        f.op(I::End);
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
                !self.rules_of(name).1.is_empty()
                    || self.members_need_check(false, index)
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
        (broken, head, path): (u32, u32, u32),
    ) {
        let (k, rules) = self.rules_of(name);
        let rules: Vec<String> = rules.iter().map(|rule| rule.name.clone()).collect();
        for (j, rule) in rules.iter().enumerate() {
            f.op(I::LocalGet(value));
            f.ops([I::Call(self.invariant_fn(k, j)), I::I32Eqz]);
            f.op(I::If(BlockType::Empty));
            self.entry(f, broken, head, path, name, rule);
            f.op(I::End);
        }
    }

    /// The type a check helper takes its value as.
    pub(super) fn check_params(&mut self, ty: &Ty) -> Vec<ValType> {
        let buf = rf(BUF);
        vec![self.rep(&ty.erased()), buf, buf, buf]
    }

    /// The body of the helper `(value, broken, head, path)` that adds to
    /// the buffer `broken` an entry for every invariant the value of type
    /// `ty` breaks (SPEC.md §7.37.2): `head` is the start of each entry
    /// (the operation, and the identity of the aggregate it is in), `path`
    /// where the value is inside it. What is inside the value comes first,
    /// then its own rules.
    pub(super) fn check_helper(&mut self, ty: &Ty) -> Fb {
        let mut f = Fb::new(4);
        let (value, broken, head, path) = (0, 1, 2, 3);
        match ty {
            Ty::Refined { .. } => {
                self.check_part(&mut f, value, ty.plain(), broken, head, path);
                for (name, rule) in self.program.rule_chain(ty) {
                    let owner = self.program.invariants[rule].value;
                    let type_name = self.program.refinements[owner].name.clone();
                    f.get(value);
                    f.ops([I::Call(self.rule_fn(rule)), I::I32Eqz]);
                    f.op(I::If(BlockType::Empty));
                    self.entry(&mut f, broken, head, path, &type_name, &name);
                    f.op(I::End);
                }
            }
            Ty::Identity { base, .. } => self.check_part(&mut f, value, base, broken, head, path),
            Ty::Option(inner) => {
                if self.needs_check(inner) {
                    let erased = inner.erased();
                    f.ops([I::LocalGet(value), I::RefIsNull, I::I32Eqz]);
                    f.op(I::If(BlockType::Empty));
                    f.op(I::LocalGet(value));
                    self.unwrap(&mut f, &erased);
                    f.get(broken);
                    f.get(head);
                    f.get(path);
                    f.op(I::Call(self.helper_fn(Helper::Check((**inner).clone()))));
                    f.op(I::End);
                }
            }
            Ty::List(element) => self.check_list(&mut f, element, value, broken, head, path),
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
                    self.check_part(&mut f, inner, ty, broken, head, at);
                }
                for (rule_name, rule) in self.value_rules(index) {
                    for k in 0..names.len() {
                        f.ops([I::LocalGet(value), get(struct_ty, k as u32)]);
                    }
                    f.ops([I::Call(self.value_rule_fn(rule)), I::I32Eqz]);
                    f.op(I::If(BlockType::Empty));
                    self.entry(&mut f, broken, head, path, name, &rule_name);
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
                    self.check_part(&mut f, inner, case, broken, head, path);
                    f.op(I::End);
                }
            }
            Ty::EntityRef(name) => {
                let index = self.entity_index(name);
                self.check_members(&mut f, false, index, value, broken, head, path);
                self.check_invariants(&mut f, name, value, (broken, head, path));
            }
            Ty::Aggregate(name) => {
                let a = self.aggregate_index(name);
                // Every entry names the aggregate by its identity.
                let named = f.local(rf(BUF));
                f.ops([I::Call(rt::BUF_NEW), I::LocalSet(named)]);
                f.get(named);
                f.get(head);
                f.op(I::Call(rt::PUT_BUF));
                self.put(&mut f, named, ",\"identity\":");
                let shape = self.aggregates[a].clone();
                let k = self.program.aggregates[a].key;
                let ty = self.program.aggregates[a].fields[k].ty.clone();
                f.get(named);
                f.ops([I::LocalGet(value), get(shape.ty, shape.field_slot(k))]);
                f.op(I::Call(self.json_fn(&ty)));
                self.check_members(&mut f, true, a, value, broken, named, path);
                self.check_identities(&mut f, a, value, broken, named, path);
                self.check_invariants(&mut f, name, value, (broken, named, path));
            }
            _ => {}
        }
        f
    }

    /// Checks the value in local `value` of type `ty`, when it has
    /// anything to check.
    fn check_part(&mut self, f: &mut Fb, value: u32, ty: &Ty, broken: u32, head: u32, path: u32) {
        if !self.needs_check(ty) {
            return;
        }
        f.get(value);
        f.get(broken);
        f.get(head);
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
        broken: u32,
        head: u32,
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
            self.check_part(f, inner, ty, broken, head, at);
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
                    self.check_part(f, inner, ty, broken, head, at);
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
        broken: u32,
        head: u32,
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
            f.get(broken);
            f.get(head);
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
        broken: u32,
        head: u32,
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
            self.entry(f, broken, head, at, &entity_name, "uniqueIdentity");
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

    /// Adds one entry to `broken`: `head`, the place when there is one,
    /// the type and the invariant.
    fn entry(&mut self, f: &mut Fb, broken: u32, head: u32, path: u32, ty: &str, name: &str) {
        f.get(broken);
        f.ops([get(BUF, 1), I::If(BlockType::Empty)]);
        self.put(f, broken, ",");
        f.op(I::End);
        f.get(broken);
        f.get(head);
        f.op(I::Call(rt::PUT_BUF));
        f.get(path);
        f.ops([get(BUF, 1), I::If(BlockType::Empty)]);
        self.put(f, broken, ",\"field\":");
        f.get(broken);
        f.get(path);
        f.ops([I::Call(rt::BUF_TEXT), I::Call(rt::PUT_STR)]);
        f.op(I::End);
        self.put(
            f,
            broken,
            &format!(",\"type\":\"{ty}\",\"invariant\":\"{name}\"}}"),
        );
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
            pasted: Vec::new(),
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
