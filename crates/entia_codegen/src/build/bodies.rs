//! Constructors, actions and deletions (SPEC.md §7.12.11): each is a body
//! like any function's, that may refuse (`Check`) and gives null, with the
//! failure in `FAIL`, when it does or when a value it works out fails.

use super::{BUF, FAIL, FAILED_TOO_DEEP, Fb, Func, Gen, Shape, get, heap, nullable, rf};
use crate::runtime::{self as rt, count_loop};
use entia_check::core::Ty;
use entia_check::run::{Bodies, CheckedRule, Expr, Function as RunFunction};
use std::collections::HashMap;
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// What a body is of.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Create,
    /// A constructor of an `Unidentified<...>` (SPEC.md §7.34.2).
    Draft,
    Action,
    Delete,
}

/// How the body being made ends.
#[derive(Clone)]
pub(super) struct After {
    kind: Kind,
    /// What it makes or changes, and its owned lists, as (field, entity
    /// index).
    shape: Shape,
    lists: Vec<(usize, usize)>,
}

/// Every body with what it is of.
fn all(bodies: &Bodies) -> impl Iterator<Item = (Kind, &RunFunction)> {
    let of = |kind| move |f| (kind, f);
    // One without a name is no constructor of the program.
    (bodies
        .creates
        .iter()
        .filter(|f| !f.name.is_empty())
        .map(of(Kind::Create)))
    .chain(bodies.drafts.iter().map(of(Kind::Draft)))
    .chain(bodies.actions.iter().map(of(Kind::Action)))
    .chain(bodies.deletions.iter().map(of(Kind::Delete)))
}

impl Gen<'_> {
    /// The aggregate or the entity `name`.
    pub(super) fn shape_of(&self, name: &str) -> &Shape {
        match self.program.entities.iter().position(|e| e.name == name) {
            Some(k) => &self.entities[k],
            None => &self.aggregates[self.aggregate_index(name)],
        }
    }

    /// The function of constructor, action or deletion `name` of `owner`,
    /// and what it is.
    pub(super) fn body_named(&self, owner: &str, name: &str) -> (u32, Kind) {
        self.bodies[&(owner.to_string(), name.to_string())]
    }

    pub(super) fn declare_bodies(&mut self) {
        let program = self.program;
        for bodies in &program.bodies {
            let ty = self.shape_of(&bodies.owner).ty;
            for (kind, function) in all(bodies) {
                let index = self.funcs.len() as u32;
                let params = function.params.iter().map(|p| self.rep(&p.ty)).collect();
                self.funcs.push(Func {
                    name: format!("{}.{}", bodies.owner, function.name),
                    params,
                    results: vec![match kind {
                        Kind::Delete => ValType::I32,
                        _ => nullable(rf(ty)),
                    }],
                    body: None,
                });
                let key = (bodies.owner.clone(), function.name.clone());
                self.bodies.insert(key, (index, kind));
            }
        }
    }

    pub(super) fn define_bodies(&mut self) {
        let program = self.program;
        for bodies in &program.bodies {
            let shape = self.shape_of(&bodies.owner).clone();
            let lists = self.owned_lists(&shape);
            for (kind, function) in all(bodies) {
                self.after = Some(After {
                    kind,
                    shape: shape.clone(),
                    lists: lists.clone(),
                });
                let body = self.function_body(function);
                self.after = None;
                let (index, _) = self.body_named(&bodies.owner, &function.name);
                self.funcs[index as usize].body = Some(body);
            }
        }
    }

    /// Leaves the body with a failure: a deletion gives 0, any other null.
    fn refuse(f: &mut Fb, after: &After) {
        match after.kind {
            Kind::Delete => f.op(I::I32Const(0)),
            _ => f.op(I::RefNull(heap(after.shape.ty))),
        }
        f.op(I::Return);
    }

    /// After a value of a body was worked out: whether that failed. In a
    /// function its callers see it.
    pub(super) fn value_failed(&mut self, f: &mut Fb) {
        if let Some(after) = self.after.clone() {
            f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
            self.failed(f, &after);
            f.op(I::End);
        }
    }

    /// Ends the body with the failure of a value in it.
    pub(super) fn failed(&mut self, f: &mut Fb, after: &After) {
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(FAILED_TOO_DEEP),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        self.put(f, buf, "\"name\":\"TooDeep\"");
        f.op(I::Else);
        self.put(f, buf, "\"name\":\"Overflow\"");
        f.op(I::End);
        f.ops([I::I32Const(0), I::GlobalSet(self.overflow())]);
        f.get(buf);
        f.op(I::GlobalSet(FAIL));
        Self::refuse(f, after);
    }

    /// The end of a body, with the value it gives on the stack: identities
    /// are unique in it (SPEC.md §7.14.1, §12.3, 4).
    pub(super) fn give(&mut self, f: &mut Fb, after: &After) {
        let cur = f.local(rf(after.shape.ty));
        f.set(cur);
        self.value_failed(f);
        match after.kind {
            Kind::Delete => {
                f.op(I::I32Const(1));
                return;
            }
            Kind::Action => {
                self.keys_apart(f, after, cur);
                self.keys_deep(f, after, cur);
            }
            Kind::Create | Kind::Draft if !after.lists.is_empty() => {
                self.keys_unique(f, after, cur)
            }
            _ => {}
        }
        f.get(cur);
    }

    /// `Check` (SPEC.md §7.15): every rule is read, and the ones that are
    /// false are named (§7.15.1).
    pub(super) fn check_statement(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        (failure, fields): (&str, &[(String, Expr)]),
        rules: &[CheckedRule],
    ) {
        let after = self.after.clone().expect("a body refuses");
        let buf = f.local(rf(BUF));
        let broken = f.local(ValType::I32);
        f.ops([I::I32Const(0), I::LocalSet(broken)]);
        let named = rules.iter().any(|r| !r.names.is_empty());
        if named {
            f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        }
        for rule in rules {
            self.expr(f, function, lets, &rule.cond);
            if !matches!(rule.cond, Expr::Equal { .. }) {
                let holds = f.local(ValType::I32);
                f.set(holds);
                self.value_failed(f);
                f.get(holds);
            }
            f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
            if !rule.names.is_empty() {
                f.ops([I::LocalGet(broken), I::If(BlockType::Empty)]);
                self.put(f, buf, ",");
                f.op(I::End);
                self.named_values(f, function, lets, buf, &rule.names);
            }
            f.ops([I::I32Const(1), I::LocalSet(broken), I::End]);
        }
        f.ops([I::LocalGet(broken), I::If(BlockType::Empty)]);
        let out = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(out)]);
        self.put(f, out, &format!("\"name\":\"{failure}\""));
        if !fields.is_empty() {
            self.put(f, out, ",\"fields\":");
            self.named_values(f, function, lets, out, fields);
        }
        if named {
            self.put(f, out, ",\"broken\":[");
            f.get(out);
            f.get(buf);
            f.op(I::Call(rt::PUT_BUF));
            self.put(f, out, "]");
        }
        f.get(out);
        f.op(I::GlobalSet(FAIL));
        Self::refuse(f, &after);
        f.op(I::End);
    }

    /// `{"name":value,...}` at the end of the buffer in local `buf`.
    fn named_values(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        buf: u32,
        members: &[(String, Expr)],
    ) {
        self.put(f, buf, "{");
        for (k, (name, value)) in members.iter().enumerate() {
            self.key(f, buf, name, k == 0);
            let ty = self.expr_ty(function, value);
            let json = self.json_fn(&ty);
            f.get(buf);
            self.expr(f, function, lets, value);
            f.op(I::Call(json));
        }
        self.put(f, buf, "}");
    }

    // ---- the expressions that make and change what a body is of ----------

    /// Pushes the aggregate or entity in local `held` of `shape`, with the
    /// slots `with` (by their places in the struct) from these locals.
    fn rebuilt(f: &mut Fb, shape: &Shape, held: u32, with: &[(u32, u32)]) {
        for k in 0..shape.slots() {
            match with.iter().rev().find(|(slot, _)| *slot == k) {
                Some((_, value)) => f.get(*value),
                None => {
                    f.get(held);
                    f.op(get(shape.ty, k));
                }
            }
        }
        f.op(I::StructNew(shape.ty));
    }

    /// Works `value` out into a new local.
    fn held(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], value: &Expr) -> u32 {
        let ty = self.expr_ty(function, value);
        let rep = self.rep(&ty);
        let local = f.local(rep);
        self.expr(f, function, lets, value);
        f.set(local);
        local
    }

    /// Leaves the value of one of these expressions on the stack.
    pub(super) fn change_expr(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        e: &Expr,
    ) {
        match e {
            Expr::Entity {
                entity,
                fields,
                start,
            } => {
                let shape = self.shape_of(entity).clone();
                for (field, value) in shape.fields.iter().zip(fields) {
                    match (value, &field.ty) {
                        (_, Ty::Option(_)) => self.expr(f, function, lets, value),
                        // The identity of an `Unidentified` (SPEC.md
                        // §7.34.2): nothing reads it.
                        (Expr::None { .. }, ty) => {
                            let none = self.placeholder(ty);
                            self.expr(f, function, lets, &none);
                        }
                        _ => self.expr(f, function, lets, value),
                    }
                }
                for (d, (state, fields)) in start.iter().enumerate() {
                    for value in fields {
                        self.expr(f, function, lets, value);
                    }
                    f.op(I::StructNew(shape.dim_base[d] + 1 + *state as u32));
                }
                f.op(I::StructNew(shape.ty));
            }
            Expr::EntityWith { of, entity, fields } => {
                let shape = self.shape_of(entity).clone();
                let held = self.held(f, function, lets, of);
                let with: Vec<(u32, u32)> = fields
                    .iter()
                    .map(|(k, value)| {
                        let rep = self.rep(&shape.fields[*k].ty);
                        let local = f.local(rep);
                        self.expr(f, function, lets, value);
                        f.set(local);
                        (shape.field_slot(*k), local)
                    })
                    .collect();
                Self::rebuilt(f, &shape, held, &with);
            }
            Expr::EntityMove {
                of,
                entity,
                dim,
                target,
                fields,
            } => {
                let shape = self.shape_of(entity).clone();
                let held = self.held(f, function, lets, of);
                let state = f.local(rf(shape.dim_base[*dim]));
                for value in fields {
                    self.expr(f, function, lets, value);
                }
                f.op(I::StructNew(shape.dim_base[*dim] + 1 + *target as u32));
                f.set(state);
                Self::rebuilt(f, &shape, held, &[(shape.dim_slot(*dim), state)]);
            }
            Expr::StateField {
                of,
                entity,
                dim,
                state,
                index,
            } => {
                let shape = self.shape_of(entity).clone();
                let ty = shape.dim_base[*dim] + 1 + *state as u32;
                self.expr(f, function, lets, of);
                f.ops([
                    get(shape.ty, shape.dim_slot(*dim)),
                    I::RefCastNonNull(heap(ty)),
                    get(ty, *index as u32),
                ]);
            }
            // The item reads the one before it as parameter 0.
            Expr::ListUpdate { of, position, item } => {
                let ty = self.expr_ty(function, of);
                let Ty::List(element) = &ty else {
                    unreachable!("an item of a list")
                };
                let rep = self.rep(element);
                let array = self.array_of(rep);
                let list = self.held(f, function, lets, of);
                let at = f.local(ValType::I32);
                self.expr(f, function, lets, position);
                f.ops([I::I32WrapI64, I::LocalSet(at)]);
                let before = f.local(rep);
                f.get(list);
                f.op(I::LocalGet(at));
                self.element(f, element);
                f.set(before);
                let new = f.local(rf(array));
                f.get(list);
                f.ops([I::ArrayLen, I::ArrayNewDefault(array)]);
                f.set(new);
                f.get(new);
                f.op(I::I32Const(0));
                f.get(list);
                f.op(I::I32Const(0));
                f.get(list);
                f.ops([
                    I::ArrayLen,
                    I::ArrayCopy {
                        array_type_index_dst: array,
                        array_type_index_src: array,
                    },
                ]);
                f.get(new);
                f.op(I::LocalGet(at));
                self.items.push((before, (**element).clone()));
                self.expr(f, function, lets, item);
                self.items.pop();
                f.op(I::ArraySet(array));
                f.get(new);
            }
            Expr::ListRemoveAt { of, position } => {
                let ty = self.expr_ty(function, of);
                let ValType::Ref(_) = self.rep(&ty) else {
                    unreachable!("a list")
                };
                let array = self.array_type(&ty);
                let list = self.held(f, function, lets, of);
                let at = f.local(ValType::I32);
                self.expr(f, function, lets, position);
                f.ops([I::I32WrapI64, I::LocalSet(at)]);
                let new = Self::without(f, array, list, at);
                f.get(new);
            }
            _ => unreachable!("no change of an entity: {e:?}"),
        }
    }

    /// Sets the failure and leaves the body. `key` is the local and type of
    /// the key of `DuplicateKey`.
    fn duplicate_key(&mut self, f: &mut Fb, after: &After, (key, ty): (u32, &Ty)) {
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        self.put(f, buf, "\"name\":\"DuplicateKey\",\"fields\":{\"key\":");
        f.get(buf);
        f.get(key);
        f.op(I::Call(self.json_fn(ty)));
        self.put(f, buf, "}");
        f.get(buf);
        f.op(I::GlobalSet(FAIL));
        Self::refuse(f, after);
    }

    // ---- identities are unique --------------------------------------------

    /// The owned lists of an aggregate or an entity (SPEC.md §7.14.10): its
    /// fields of type `List` of an entity, in field order, as (field, entity
    /// index).
    pub(super) fn owned_lists(&self, shape: &Shape) -> Vec<(usize, usize)> {
        (shape.fields.iter().enumerate())
            .filter_map(|(field, f)| match &f.ty {
                Ty::List(element) => match element.as_ref() {
                    Ty::EntityRef(name) => Some((field, self.entity_index(name))),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// An identity is unique in its aggregate per entity type (SPEC.md
    /// §7.14.1, §12.3, 4): `DuplicateKey` when an entity of an owned list
    /// has the identity of an entity in an earlier owned list of the same
    /// entity type. For each list, each earlier list of its type, then its
    /// entities in order; the first such identity is the failure's key.
    fn keys_apart(&mut self, f: &mut Fb, after: &After, cur: u32) {
        for (later, &(field, index)) in after.lists.iter().enumerate() {
            for &(earlier, other) in &after.lists[..later] {
                if other != index {
                    continue;
                }
                let shape = self.entities[index].clone();
                let key_field = self.program.entities[index].key;
                let key_ty = shape.fields[key_field].ty.clone();
                let element = Ty::EntityRef(self.program.entities[index].name.clone());
                let rep = self.rep(&element);
                let array = self.array_of(rep);
                let first = f.local(rf(array));
                f.get(cur);
                f.op(get(after.shape.ty, after.shape.field_slot(earlier)));
                f.set(first);
                let second = f.local(rf(array));
                f.get(cur);
                f.op(get(after.shape.ty, after.shape.field_slot(field)));
                f.set(second);
                let i = f.local(ValType::I32);
                let n = f.local(ValType::I32);
                f.get(second);
                f.ops([I::ArrayLen, I::LocalSet(n)]);
                let key = f.local(self.rep(&key_ty));
                let mut read = Fb::new(0);
                self.element(&mut read, &element);
                let (entity_ty, key_slot) = (shape.ty, shape.field_slot(key_field));
                count_loop(f, i, n, |f| {
                    f.get(second);
                    f.op(I::LocalGet(i));
                    f.ops(read.code);
                    f.op(get(entity_ty, key_slot));
                    f.set(key);
                    let found = self.find(f, first, &element, Some((&shape, key_field)), key);
                    f.ops([
                        I::LocalGet(found),
                        I::I32Const(0),
                        I::I32GeS,
                        I::If(BlockType::Empty),
                    ]);
                    self.duplicate_key(f, after, (key, &key_ty));
                    f.op(I::End);
                });
            }
        }
    }

    /// An identity is unique in its aggregate per entity type at every
    /// depth (SPEC.md §7.14.10, §12.3, 4): when an entity owns entities,
    /// every entity of the aggregate is visited depth first, the lists in
    /// field order and each list in order; the first one whose identity an
    /// earlier entity of its type has is `DuplicateKey`.
    fn keys_deep(&mut self, f: &mut Fb, after: &After, cur: u32) {
        // Only an aggregate whose entities own entities needs this; the
        // lists of the aggregate itself are `keys_apart`'s.
        if self
            .reachable(&after.lists)
            .iter()
            .all(|e| self.owned_lists(&self.entities[*e]).is_empty())
        {
            return;
        }
        self.keys_unique(f, after, cur);
    }

    /// The entity types reachable through `lists`, at any depth.
    fn reachable(&self, lists: &[(usize, usize)]) -> Vec<usize> {
        let mut types = Vec::new();
        let mut todo: Vec<usize> = lists.iter().map(|(_, e)| *e).collect();
        while let Some(e) = todo.pop() {
            if !types.contains(&e) {
                types.push(e);
                todo.extend(
                    self.owned_lists(&self.entities[e])
                        .into_iter()
                        .map(|(_, c)| c),
                );
            }
        }
        types
    }

    /// Every entity held through the owned lists of what is in local `cur`, visited depth first
    /// in field and list order: the first whose identity an earlier entity
    /// of its type has is `DuplicateKey` (SPEC.md §7.14.1, §12.3, 4).
    fn keys_unique(&mut self, f: &mut Fb, after: &After, cur: u32) {
        let types = self.reachable(&after.lists);
        // Per entity type, the entities seen so far.
        let mut seen = HashMap::new();
        for e in types {
            let ty = Ty::List(Box::new(Ty::EntityRef(
                self.program.entities[e].name.clone(),
            )));
            let array = self.array_type(&ty);
            let local = f.local(rf(array));
            f.ops([I::ArrayNewFixed {
                array_type_index: array,
                array_size: 0,
            }]);
            f.set(local);
            seen.insert(e, (local, array, ty));
        }
        self.walk_keys(f, after, (cur, &after.shape), &after.lists, &seen);
    }

    fn walk_keys(
        &mut self,
        f: &mut Fb,
        after: &After,
        (holder, holder_shape): (u32, &Shape),
        lists: &[(usize, usize)],
        seen: &HashMap<usize, (u32, u32, Ty)>,
    ) {
        for &(field, e) in lists {
            let (seen_local, array, list_ty) = seen[&e].clone();
            let Ty::List(element) = &list_ty else {
                unreachable!()
            };
            let shape = self.entities[e].clone();
            let key_field = self.program.entities[e].key;
            let key_ty = shape.fields[key_field].ty.clone();
            let list = f.local(rf(array));
            f.get(holder);
            f.op(get(holder_shape.ty, holder_shape.field_slot(field)));
            f.set(list);
            let i = f.local(ValType::I32);
            let n = f.local(ValType::I32);
            f.get(list);
            f.ops([I::ArrayLen, I::LocalSet(n)]);
            let item = f.local(self.rep(element));
            let key = f.local(self.rep(&key_ty));
            let mut read = Fb::new(0);
            self.element(&mut read, element);
            let children = self.owned_lists(&self.entities[e]);
            count_loop(f, i, n, |f| {
                f.get(list);
                f.op(I::LocalGet(i));
                f.ops(read.code);
                f.set(item);
                f.get(item);
                f.op(get(shape.ty, shape.field_slot(key_field)));
                f.set(key);
                let found = self.find(f, seen_local, element, Some((&shape, key_field)), key);
                f.ops([
                    I::LocalGet(found),
                    I::I32Const(0),
                    I::I32GeS,
                    I::If(BlockType::Empty),
                ]);
                self.duplicate_key(f, after, (key, &key_ty));
                f.op(I::End);
                let grown = Self::with(f, array, seen_local, item);
                f.get(grown);
                f.set(seen_local);
                if !children.is_empty() {
                    self.walk_keys(f, after, (item, &shape), &children, seen);
                }
            });
        }
    }
}
