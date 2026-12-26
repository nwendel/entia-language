//! The aggregates a run made (SPEC.md §12.4). A constructor gives each its
//! number where it gives the aggregate, and every change of it keeps the
//! number; what the run holds under each number is what the aggregate is
//! now, or nothing once a store took it or it was deleted. The result writes
//! what is left, wherever the aggregates were made and whatever holds them.

use super::{
    ANY, BUF, Fb, Func, Gen, Helper, MADE, MADE_ALL, MADE_COUNT, MADE_UNDO, MADES, Shape, TRYING,
    UNDO, get, heap, nullable, rf,
};
use crate::runtime as rt;
use entia_check::core::Ty;
use entia_check::run::Function as RunFunction;
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// How the result writes the aggregate with this index: whole, or without
/// the identity it does not have (SPEC.md §7.34).
fn kind(aggregate: usize, unidentified: bool) -> i32 {
    aggregate as i32 * 2 + i32::from(unidentified)
}

impl Gen<'_> {
    /// No aggregate is made yet in this run.
    pub(super) fn nothing_made(f: &mut Fb) {
        f.ops([I::I32Const(0), I::GlobalSet(MADE_COUNT)]);
        f.ops([I::I32Const(0), I::GlobalSet(TRYING)]);
        f.ops([I::RefNull(heap(MADES)), I::GlobalSet(MADE_ALL)]);
        f.ops([I::RefNull(heap(UNDO)), I::GlobalSet(MADE_UNDO)]);
    }

    /// The kind of what the function gives, when it is a constructor of an
    /// aggregate, with the aggregate's index.
    fn gives(&self, function: &RunFunction) -> Option<(usize, i32)> {
        function.makes()?;
        match &function.result {
            Ty::Aggregate(name) => {
                let a = self.aggregate_index(name);
                Some((a, kind(a, false)))
            }
            Ty::Unidentified(name) => {
                let a = self.aggregate_index(name);
                Some((a, kind(a, true)))
            }
            _ => None,
        }
    }

    /// Where a constructor returns: the aggregate on the stack is one the
    /// run made, and stays there. One that another constructor made has its
    /// number.
    pub(super) fn given_new(&mut self, f: &mut Fb, function: &RunFunction) {
        let Some((a, kind)) = self.gives(function) else {
            return;
        };
        let shape = self.aggregates[a].clone();
        let new = f.local(rf(shape.ty));
        f.set(new);
        f.get(new);
        f.ops([
            get(shape.ty, shape.number_slot()),
            I::I32Eqz,
            I::If(BlockType::Empty),
        ]);
        f.get(new);
        f.get(new);
        f.ops([
            I::I32Const(kind),
            I::Call(rt::ADD_MADE),
            I::StructSet {
                struct_type_index: shape.ty,
                field_index: shape.number_slot(),
            },
            I::End,
        ]);
        f.get(new);
    }

    /// The aggregate in local `value` is what the one with its number is
    /// now; it has its identity.
    pub(super) fn made_is_now(f: &mut Fb, a: usize, shape: &Shape, value: u32) {
        f.get(value);
        f.op(get(shape.ty, shape.number_slot()));
        f.get(value);
        f.ops([I::I32Const(kind(a, false)), I::Call(rt::SET_MADE)]);
    }

    /// The result does not name the aggregate in local `value` any more: a
    /// store has it, or it was deleted.
    pub(super) fn made_is_gone(f: &mut Fb, shape: &Shape, value: u32) {
        f.get(value);
        f.ops([
            get(shape.ty, shape.number_slot()),
            I::RefNull(ANY),
            I::I32Const(0),
            I::Call(rt::SET_MADE),
        ]);
    }

    /// `check` works out rules, which make nothing the run holds.
    pub(super) fn making_nothing(&mut self, f: &mut Fb, check: impl FnOnce(&mut Self, &mut Fb)) {
        let before = f.local(ValType::I32);
        f.ops([I::GlobalGet(MADE_COUNT), I::LocalSet(before)]);
        check(self, f);
        f.ops([I::LocalGet(before), I::GlobalSet(MADE_COUNT)]);
    }

    /// `call` calls a command. After a `try`, one that fails made, changed,
    /// stored and deleted nothing (SPEC.md §7.60.5).
    pub(super) fn undoing(&mut self, f: &mut Fb, call: impl FnOnce(&mut Self, &mut Fb)) {
        if f.caught.is_none() {
            return call(self, f);
        }
        let count = f.local(ValType::I32);
        let undo = f.local(nullable(rf(UNDO)));
        let trying = |by: i32| {
            [
                I::GlobalGet(TRYING),
                I::I32Const(by),
                I::I32Add,
                I::GlobalSet(TRYING),
            ]
        };
        f.ops([I::GlobalGet(MADE_COUNT), I::LocalSet(count)]);
        f.ops([I::GlobalGet(MADE_UNDO), I::LocalSet(undo)]);
        f.ops(trying(1));
        call(self, f);
        f.ops(trying(-1));
        f.ops([
            I::GlobalGet(self.overflow()),
            I::If(BlockType::Empty),
            I::LocalGet(count),
            I::LocalGet(undo),
            I::Call(rt::UNDO_MADE),
            I::End,
        ]);
        // Nothing is undone any more where no call after a `try` is around.
        f.ops([
            I::GlobalGet(TRYING),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::RefNull(heap(UNDO)),
            I::GlobalSet(MADE_UNDO),
            I::End,
        ]);
    }

    /// `held() -> buffer`: the aggregates the run made that no store took and
    /// that were not deleted, in the order they were made, as the members of
    /// a JSON array.
    pub(super) fn held_json_fn(&mut self) -> u32 {
        if let Some(index) = self.held_json {
            return index;
        }
        let mut kinds: Vec<(usize, i32)> = (self.program.functions.iter())
            .filter_map(|function| self.gives(function))
            // `withIdentity` and `insert` give one its identity.
            .flat_map(|(a, _)| [(a, kind(a, false)), (a, kind(a, true))])
            .collect();
        kinds.sort_unstable();
        kinds.dedup();
        let mut f = Fb::new(0);
        let buf = f.local(rf(BUF));
        let i = f.local(ValType::I32);
        let n = f.local(ValType::I32);
        let one = f.local(nullable(rf(MADE)));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        if !kinds.is_empty() {
            f.ops([I::GlobalGet(MADE_COUNT), I::LocalSet(n)]);
            rt::count_loop(&mut f, i, n, |f| {
                f.ops([
                    I::GlobalGet(MADE_ALL),
                    I::LocalGet(i),
                    I::ArrayGet(MADES),
                    I::LocalTee(one),
                    I::RefIsNull,
                    I::I32Eqz,
                    I::If(BlockType::Empty),
                ]);
                f.get(buf);
                f.ops([get(BUF, 1), I::If(BlockType::Empty)]);
                self.put(f, buf, ",");
                f.op(I::End);
                for (a, kind) in &kinds {
                    let json = self.helper_fn(match kind % 2 == 1 {
                        true => Helper::JsonUnidentified(*a),
                        false => Helper::JsonAggregate(*a),
                    });
                    f.ops([
                        I::LocalGet(one),
                        get(MADE, 1),
                        I::I32Const(*kind),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                    ]);
                    f.get(buf);
                    f.ops([
                        I::LocalGet(one),
                        get(MADE, 0),
                        I::RefCastNonNull(heap(self.aggregates[*a].ty)),
                        I::Call(json),
                        I::End,
                    ]);
                }
                f.op(I::End);
            });
        }
        f.get(buf);
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name: "held".to_string(),
            params: Vec::new(),
            results: vec![rf(BUF)],
            body: Some(f),
        });
        self.held_json = Some(index);
        index
    }
}
