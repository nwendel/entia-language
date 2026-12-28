//! The failures of a command as values (SPEC.md §7.60): raising one, and
//! `try`, which catches those its call can fail with.

use super::{
    ANY, FAILED_VALUE, Fb, Gen, IMPORT_KEEP, IMPORT_MARK, IMPORT_UNDO, heap, nullable, rf,
};
use entia_check::core::Ty;
use entia_check::run::{Caught, Expr, FnStmt, Function as RunFunction};
use wasm_encoder::{BlockType, Instruction as I, ValType};

pub(super) use entia_check::standard::END_OF_INPUT;

impl Gen<'_> {
    /// The name of the failure `name` of an operation on aggregate `a`: the
    /// value made for its identity (SPEC.md §7.60.3).
    pub(super) fn failure_of(&self, name: &str, a: usize) -> String {
        let aggregate = &self.program.aggregates[a].name;
        format!("{name}<Identity<{aggregate}>>")
    }

    /// The type of the failure `name` where it is kept: it is an object, so
    /// what is none is put in an option.
    fn kept_failure(&mut self, name: &str) -> (Ty, bool) {
        let ty = self.program.failure_type(name).erased();
        match matches!(self.rep(&ty), ValType::Ref(_)) {
            true => (ty, false),
            false => (Ty::Option(Box::new(ty)), true),
        }
    }

    /// The number of the failure `name`: its place among the values, after
    /// them the refinements, and after them the choices.
    fn failure_kind(&self, name: &str) -> i32 {
        let program = self.program;
        let (values, refined) = (program.values.len(), program.refinements.len());
        let state =
            || Some(values + refined + program.choices.iter().position(|c| c.name == name)?);
        let kind = (program.refinements.iter())
            .position(|r| r.name == name)
            .map(|k| values + k)
            .or_else(state);
        kind.unwrap_or_else(|| self.value_index(name)) as i32
    }

    /// The value `e` of the declared type `name` in a new local.
    pub(super) fn failing(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        name: &str,
        e: &Expr,
    ) -> u32 {
        let (kept, wrapped) = self.kept_failure(name);
        let rep = self.rep(&kept);
        let value = f.local(rep);
        self.expr(f, function, lets, e);
        if let (Ty::Option(of), true) = (&kept, wrapped) {
            self.wrap(f, of);
        }
        f.set(value);
        self.unless_failed(f, function, lets);
        value
    }

    /// Makes a value of the declared type `name` from its fields, on the
    /// stack; its local.
    pub(super) fn make_value(&mut self, f: &mut Fb, name: &str) -> u32 {
        let ty = self.values[self.value_index(name)];
        let value = f.local(rf(ty));
        f.op(I::StructNew(ty));
        f.set(value);
        value
    }

    /// Fails with the value of the declared type `name` in local `value`.
    pub(super) fn fail(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        name: &str,
        value: u32,
    ) {
        let kind = self.failure_kind(name);
        f.ops([I::I32Const(kind), I::GlobalSet(self.failure_global())]);
        f.get(value);
        f.op(I::GlobalSet(self.failure_global() + 1));
        f.ops([I::I32Const(FAILED_VALUE), I::GlobalSet(self.overflow())]);
        self.leave(f, function, lets);
    }

    /// Opens an `if` that is entered when the failure is one of the declared
    /// type `name`; its value, in a new local.
    pub(super) fn if_failed_with(&mut self, f: &mut Fb, name: &str) -> u32 {
        let (kept, wrapped) = self.kept_failure(name);
        let ValType::Ref(object) = self.rep(&kept) else {
            unreachable!("a failure is kept as an object");
        };
        let ty = self.rep(&self.program.failure_type(name).erased());
        let value = f.local(ty);
        f.ops([
            I::GlobalGet(self.failure_global()),
            I::I32Const(self.failure_kind(name)),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::GlobalGet(self.failure_global() + 1),
            I::RefCastNonNull(object.heap_type),
        ]);
        if let (Ty::Option(of), true) = (&kept, wrapped) {
            self.unwrap(f, of);
        }
        f.set(value);
        value
    }

    /// `try` (SPEC.md §7.60.5): `body` is the call. When it fails with one
    /// of `failures`, what it stored and what it deferred is undone, the
    /// value goes in that one's slot, and `tag` says which it was; any
    /// other failure goes on as if there were no `try`.
    pub(super) fn tried(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        body: &[FnStmt],
        tag: u32,
        failures: &[Caught],
    ) {
        // A failure of what came before is not one of the call.
        self.unless_failed(f, function, lets);
        // An operation that fails has done nothing to a store. A command may
        // have, also by an action on an aggregate of one that it is given.
        let calls = body.iter().any(|s| matches!(s, FnStmt::Command { .. }));
        let stores = calls
            && self.somewhere(body, &|s| match s {
                FnStmt::Store { .. } => true,
                FnStmt::Act { aggregate, .. } => {
                    !super::stores::that_hold(self.program, aggregate).is_empty()
                }
                _ => false,
            });
        let deferred = self.defers_deep(body).then(|| {
            let array = self.deferred_array();
            let before = f.local(nullable(rf(array)));
            f.ops([I::GlobalGet(self.deferred_global()), I::LocalSet(before)]);
            before
        });
        let around: Vec<(u32, u32)> = [self.depth()]
            .into_iter()
            .map(|global| {
                let before = f.local(ValType::I32);
                f.ops([I::GlobalGet(global), I::LocalSet(before)]);
                (global, before)
            })
            .collect();
        if stores {
            f.op(self.import(IMPORT_MARK));
        }
        f.op(I::Block(BlockType::Empty));
        let outer = f.caught.replace(f.code.len());
        f.op(I::Block(BlockType::Empty));
        self.statements(f, function, lets, body);
        if stores {
            f.op(self.import(IMPORT_KEEP));
        }
        f.ops([I::I64Const(0), I::LocalSet(tag), I::Br(1), I::End]);
        f.caught = outer;
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(FAILED_VALUE),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        for (k, caught) in failures.iter().enumerate() {
            let value = self.if_failed_with(f, &caught.failure);
            f.get(value);
            f.set(lets[caught.slot]);
            f.ops([I::I64Const(k as i64 + 1), I::LocalSet(tag)]);
            f.ops([I::I32Const(0), I::GlobalSet(self.overflow())]);
            f.ops([
                I::RefNull(heap(super::BUF)),
                I::GlobalSet(self.failed_at_global()),
                I::RefNull(ANY),
                I::GlobalSet(self.failure_global() + 1),
            ]);
            for (global, before) in &around {
                f.ops([I::LocalGet(*before), I::GlobalSet(*global)]);
            }
            if let Some(before) = deferred {
                f.ops([I::LocalGet(before), I::GlobalSet(self.deferred_global())]);
            }
            if stores {
                f.op(self.import(IMPORT_UNDO));
            }
            f.ops([I::Br(2), I::End]);
        }
        f.op(I::End);
        self.leave(f, function, lets);
        f.op(I::End);
    }
}
