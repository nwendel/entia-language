//! Constructors, actions and deletions (SPEC.md §7.12.11): each is a body
//! like any function's, that gives null, with the failure in `FAIL`, when a
//! value it works out fails.

use super::{BUF, FAIL, FAILED_TOO_DEEP, Fb, Func, Gen, Shape, get, heap, nullable, rf};
use crate::runtime::{self as rt};
use entia_check::core::Ty;
use entia_check::run::{Bodies, Expr, Function as RunFunction};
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
    /// What it makes or changes.
    shape: Shape,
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
            for (kind, function) in all(bodies) {
                self.after = Some(After {
                    kind,
                    shape: shape.clone(),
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

    /// The end of a body, with the value it gives on the stack.
    pub(super) fn give(&mut self, f: &mut Fb, after: &After) {
        let cur = f.local(rf(after.shape.ty));
        f.set(cur);
        self.value_failed(f);
        match after.kind {
            Kind::Delete => f.op(I::I32Const(1)),
            _ => f.get(cur),
        }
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
}
