//! Aggregates and stores in a command (SPEC.md §7.28): the
//! constructors and actions a command calls, the operations of `FileDb` and
//! `MemoryDb`, reading an aggregate back through the host's cursor, and
//! `for each` over a list.

use super::{
    BUF, BYTES, Fb, Gen, Helper, IMPORT_BOOL, IMPORT_BROKEN, IMPORT_COUNT, IMPORT_ENTER,
    IMPORT_INT, IMPORT_IS_NULL, IMPORT_ITEM, IMPORT_LEAVE, IMPORT_TEXT, STORE_IMPORTS, get,
    nullable, rf,
};
use crate::runtime as rt;
use entia_check::core::Ty;
use entia_check::run::{FnStmt, Function as RunFunction};
use entia_check::standard::{STORES, StoreOp};
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// The failure global: the failure is the JSON in `FAIL` (an action's, or
/// a store's).
pub(super) const FAILED_STORE: i32 = 4;

/// What a store's import is for, in the order of `IMPORTS`.
#[derive(Clone, Copy)]
enum StoreImport {
    Insert = 0,
    Save = 1,
    Get = 2,
    All = 3,
    Delete = 4,
}

impl Gen<'_> {
    pub(super) fn aggregate_index(&self, name: &str) -> usize {
        let found = self.program.aggregates.iter().position(|a| a.name == name);
        found.expect("a declared aggregate")
    }

    fn store_import(&mut self, store: &str, which: StoreImport) -> I<'static> {
        let s = STORES
            .iter()
            .position(|s| *s == store)
            .expect("a store of the standard library");
        self.import(STORE_IMPORTS + 5 * s + which as usize)
    }

    /// Copies a constant text to memory from address 0 and leaves its
    /// length.
    fn name_out(&mut self, f: &mut Fb, text: &str) {
        self.text(f, text.as_bytes());
        self.text_out(f);
    }

    /// The cursor goes to the member `name`.
    fn enter(&mut self, f: &mut Fb, name: &str) {
        self.name_out(f, name);
        f.op(self.import(IMPORT_ENTER));
    }

    /// Records the failure in the buffer in local `buf` as the command's and
    /// leaves the command.
    fn store_failure(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], buf: u32) {
        f.get(buf);
        f.op(I::GlobalSet(super::FAIL));
        f.ops([I::I32Const(FAILED_STORE), I::GlobalSet(self.overflow())]);
        self.leave(f, function, lets);
    }

    /// The type of the identity an aggregate declares (SPEC.md §7.33.1,
    /// §7.36), with the field's index.
    fn key_of(&self, a: usize) -> (usize, Ty) {
        let declared = &self.program.aggregates[a];
        (declared.key, declared.fields[declared.key].ty.clone())
    }

    /// What a store is asked for (SPEC.md §7.33.6) into the buffer in local
    /// `buf`: `Order/number/` and the identity in local `key` as JSON.
    fn put_key(&mut self, f: &mut Fb, buf: u32, a: usize, key: u32) {
        let (k, ty) = self.key_of(a);
        let declared = &self.program.aggregates[a];
        let prefix = format!("{}/{}/", declared.name, declared.fields[k].name);
        self.put(f, buf, &prefix);
        f.get(buf);
        f.get(key);
        f.op(I::Call(self.json_fn(&ty)));
    }

    /// A failure of a store about the aggregate whose declared identity is
    /// in local `key`: `NotFound`, `AlreadyStored` (SPEC.md §7.33.4).
    fn key_failure(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        name: &str,
        a: usize,
        key: u32,
    ) {
        let (_, ty) = self.key_of(a);
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        self.put(f, buf, &format!("\"name\":\"{name}\",\"fields\":{{\"id\":"));
        f.get(buf);
        f.get(key);
        f.op(I::Call(self.json_fn(&ty)));
        self.put(f, buf, "}");
        self.store_failure(f, function, lets, buf);
    }

    /// Asks the store for the aggregate whose declared identity is in
    /// local `key`; leaves whether it has one, the cursor on it when so.
    fn ask_store(&mut self, f: &mut Fb, store: &str, a: usize, key: u32) {
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        self.put_key(f, buf, a, key);
        f.get(buf);
        f.op(I::Call(rt::OUT));
        f.op(self.store_import(store, StoreImport::Get));
    }

    /// Gives the aggregate in local `value` to the store: its JSON (SPEC.md
    /// §12.4) crosses in memory.
    fn save(&mut self, f: &mut Fb, store: &str, a: usize, value: u32) {
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        f.get(buf);
        f.get(value);
        f.op(I::Call(self.helper_fn(Helper::JsonKept(a))));
        f.get(buf);
        f.op(I::Call(rt::OUT));
        f.op(self.store_import(store, StoreImport::Save));
    }

    /// Counts a call of a constructor, an action or a deletion: its step,
    /// in a new local (SPEC.md §12.4).
    fn call_step(&mut self, f: &mut Fb) -> u32 {
        let n = f.local(ValType::I32);
        f.ops([
            I::GlobalGet(self.step_global()),
            I::I32Const(1),
            I::I32Add,
            I::LocalTee(n),
            I::GlobalSet(self.step_global()),
        ]);
        n
    }

    /// Records that the run failed in the call with step `n`.
    fn failed_at(&mut self, f: &mut Fb, n: u32, dotted: &str) {
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        self.put(f, buf, "\"step\":");
        f.get(buf);
        f.ops([I::LocalGet(n), I::I64ExtendI32U, I::Call(rt::PUT_I64)]);
        self.put(f, buf, &format!(",\"action\":\"{dotted}\","));
        f.get(buf);
        f.op(I::GlobalSet(self.failed_at_global()));
    }

    /// The arguments of the call with step `n` failed: the run fails
    /// there.
    fn args_failed(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        n: u32,
        dotted: &str,
    ) {
        f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
        self.failed_at(f, n, dotted);
        self.leave(f, function, lets);
        f.op(I::End);
    }

    /// After the call with step `n`: when it failed (`result` is null, or
    /// a number went out of range in it), the run failed there.
    fn call_failed(&mut self, f: &mut Fb, n: u32, dotted: &str, result: I<'static>) {
        f.ops([
            I::GlobalGet(self.overflow()),
            result,
            I::RefIsNull,
            I::I32Or,
            I::If(BlockType::Empty),
        ]);
        self.failed_at(f, n, dotted);
        f.op(I::End);
    }

    /// The trace entry of the call with step `n` when the run is traced:
    /// `{"step":n,"action":"Order.confirm","aggregate":...}`, the value
    /// written by `value` (SPEC.md §12.4).
    fn trace_entry(
        &mut self,
        f: &mut Fb,
        n: u32,
        dotted: &str,
        what: &str,
        value: impl FnOnce(&mut Fb),
    ) {
        let buf = f.local(rf(BUF));
        f.ops([I::GlobalGet(self.tracing_global()), I::If(BlockType::Empty)]);
        f.ops([
            I::GlobalGet(self.trace_global()),
            I::RefAsNonNull,
            I::LocalSet(buf),
        ]);
        f.ops([
            I::LocalGet(n),
            I::I32Const(1),
            I::I32GtU,
            I::If(BlockType::Empty),
        ]);
        self.put(f, buf, ",");
        f.op(I::End);
        self.put(f, buf, "{\"step\":");
        f.get(buf);
        f.ops([I::LocalGet(n), I::I64ExtendI32U, I::Call(rt::PUT_I64)]);
        self.put(f, buf, &format!(",\"action\":\"{dotted}\",\"{what}\":"));
        f.get(buf);
        value(f);
        self.put(f, buf, "}");
        f.op(I::End);
    }

    /// The statements of SPEC.md §7.28 in the body of a command.
    pub(super) fn store_statement(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        statement: &FnStmt,
    ) {
        match statement {
            FnStmt::Create {
                slot,
                aggregate,
                create,
                args,
                ..
            } => {
                let a = self.aggregate_index(aggregate);
                let declared = &self.program.aggregates[a];
                let named =
                    |list: &[entia_check::run::Create]| list.iter().position(|c| c.name == *create);
                // One that makes the aggregate, or an `Unidentified<...>`
                // (SPEC.md §7.34.2).
                let (made, unidentified) = match named(&declared.creates) {
                    Some(k) => (self.creates[a][k], false),
                    None => {
                        let k = named(&declared.drafts).expect("a constructor of the aggregate");
                        (self.drafts[a][k], true)
                    }
                };
                let ty = self.aggregates[a].ty;
                let result = f.local(nullable(rf(ty)));
                let dotted = format!("{aggregate}.{create}");
                let n = self.call_step(f);
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                self.args_failed(f, function, lets, n, &dotted);
                f.ops([I::Call(made), I::LocalSet(result)]);
                self.call_failed(f, n, &dotted, I::LocalGet(result));
                self.unless_failed(f, function, lets);
                // The constructor failed: its failure is in `FAIL` (SPEC.md
                // §7.25.1).
                f.ops([
                    I::LocalGet(result),
                    I::RefIsNull,
                    I::If(BlockType::Empty),
                    I::I32Const(FAILED_STORE),
                    I::GlobalSet(self.overflow()),
                ]);
                self.leave(f, function, lets);
                f.ops([I::End, I::LocalGet(result), I::RefAsNonNull]);
                f.set(lets[*slot]);
                f.ops([I::I32Const(0), I::LocalSet(self.stored(*slot))]);
                // An `Unidentified<...>` is shown without its identity
                // (SPEC.md §12.4): made is 2 for it.
                let made_as = if unidentified { 2 } else { 1 };
                f.ops([I::I32Const(made_as), I::LocalSet(self.made(*slot))]);
                let json = self.helper_fn(match unidentified {
                    true => super::Helper::JsonUnidentified(a),
                    false => super::Helper::JsonAggregate(a),
                });
                self.trace_entry(f, n, &dotted, "aggregate", |f| {
                    f.ops([I::LocalGet(result), I::RefAsNonNull, I::Call(json)]);
                });
            }
            // An entity made by its constructor (SPEC.md §7.54): a failure
            // of the constructor ends the command as an aggregate's does.
            FnStmt::Make {
                slot,
                entity,
                create,
                args,
                ..
            } => {
                let e = self
                    .program
                    .entities
                    .iter()
                    .position(|x| x.name == *entity)
                    .expect("an entity of the program");
                let k = self.program.entity_creates[e]
                    .iter()
                    .position(|c| c.name == *create)
                    .expect("a constructor of the entity");
                let made = self.entity_creates[e][k];
                let ty = self.entities[e].ty;
                let result = f.local(nullable(rf(ty)));
                let dotted = format!("{entity}.{create}");
                let n = self.call_step(f);
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                self.args_failed(f, function, lets, n, &dotted);
                f.ops([I::Call(made), I::LocalSet(result)]);
                self.call_failed(f, n, &dotted, I::LocalGet(result));
                self.unless_failed(f, function, lets);
                f.ops([
                    I::LocalGet(result),
                    I::RefIsNull,
                    I::If(BlockType::Empty),
                    I::I32Const(FAILED_STORE),
                    I::GlobalSet(self.overflow()),
                ]);
                self.leave(f, function, lets);
                f.ops([I::End, I::LocalGet(result), I::RefAsNonNull]);
                f.set(lets[*slot]);
                let json = self.json_fn(&Ty::EntityRef(entity.clone()));
                self.trace_entry(f, n, &dotted, "entity", |f| {
                    f.ops([I::LocalGet(result), I::RefAsNonNull, I::Call(json)]);
                });
            }
            FnStmt::Act {
                slot,
                aggregate,
                action,
                args,
                ..
            } => {
                let a = self.aggregate_index(aggregate);
                let k = self.program.aggregates[a]
                    .actions
                    .iter()
                    .position(|c| c.name == *action)
                    .expect("a public action of the aggregate");
                let dotted = format!("{aggregate}.{action}");
                let n = self.call_step(f);
                // A deletion (SPEC.md §7.25.2): the aggregate is gone when
                // it allows it; its let is not used after it.
                if self.program.aggregates[a].actions[k].delete {
                    let allowed = f.local(ValType::I32);
                    f.get(lets[*slot]);
                    for arg in args {
                        self.expr(f, function, lets, arg);
                    }
                    self.args_failed(f, function, lets, n, &dotted);
                    f.ops([I::Call(self.actions[a][k]), I::LocalSet(allowed)]);
                    f.ops([
                        I::GlobalGet(self.overflow()),
                        I::LocalGet(allowed),
                        I::I32Eqz,
                        I::I32Or,
                        I::If(BlockType::Empty),
                    ]);
                    self.failed_at(f, n, &dotted);
                    f.op(I::End);
                    self.unless_failed(f, function, lets);
                    f.ops([
                        I::LocalGet(allowed),
                        I::I32Eqz,
                        I::If(BlockType::Empty),
                        I::I32Const(FAILED_STORE),
                        I::GlobalSet(self.overflow()),
                    ]);
                    self.leave(f, function, lets);
                    f.op(I::End);
                    // The identity of the one that is gone (SPEC.md §12.4).
                    let (key, key_ty) = self.key_of(a);
                    let shape = self.aggregates[a].clone();
                    let gone = lets[*slot];
                    let json = self.json_fn(&key_ty);
                    self.trace_entry(f, n, &dotted, "deleted", |f| {
                        f.ops([
                            I::LocalGet(gone),
                            I::RefAsNonNull,
                            get(shape.ty, shape.field_slot(key)),
                            I::Call(json),
                        ]);
                    });
                    // One a store holds is taken out of it next, by its
                    // identity (`delete`, SPEC.md §7.28.3); it stays until
                    // then.
                    f.ops([
                        I::LocalGet(self.stored(*slot)),
                        I::I32Eqz,
                        I::If(BlockType::Empty),
                    ]);
                    f.ops([I::RefNull(super::heap(shape.ty)), I::LocalSet(gone)]);
                    f.op(I::End);
                    return;
                }
                let ty = self.aggregates[a].ty;
                let result = f.local(nullable(rf(ty)));
                f.get(lets[*slot]);
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                self.args_failed(f, function, lets, n, &dotted);
                f.ops([I::Call(self.actions[a][k]), I::LocalSet(result)]);
                self.call_failed(f, n, &dotted, I::LocalGet(result));
                self.unless_failed(f, function, lets);
                // The action failed: its failure is in `FAIL`.
                f.ops([
                    I::LocalGet(result),
                    I::RefIsNull,
                    I::If(BlockType::Empty),
                    I::I32Const(FAILED_STORE),
                    I::GlobalSet(self.overflow()),
                ]);
                self.leave(f, function, lets);
                f.ops([I::End, I::LocalGet(result), I::RefAsNonNull]);
                f.set(lets[*slot]);
                let json = self.helper_fn(super::Helper::JsonAggregate(a));
                self.trace_entry(f, n, &dotted, "aggregate", |f| {
                    f.ops([I::LocalGet(result), I::RefAsNonNull, I::Call(json)]);
                });
                // A stored aggregate goes to its store (SPEC.md §7.28.3),
                // which must still have it: a deletion through another
                // let of the same identity is not undone (`NotFound`).
                let stores = self.command_stores.clone();
                if !stores.is_empty() {
                    let (k, key_ty) = self.key_of(a);
                    let key = f.local(self.rep(&key_ty));
                    f.ops([I::LocalGet(self.stored(*slot)), I::If(BlockType::Empty)]);
                    f.get(lets[*slot]);
                    f.op(get(self.aggregates[a].ty, self.aggregates[a].field_slot(k)));
                    f.set(key);
                    for store in &stores {
                        let s = self.store_number(store);
                        f.ops([
                            I::LocalGet(self.store_of(*slot)),
                            I::I32Const(s),
                            I::I32Eq,
                            I::If(BlockType::Empty),
                        ]);
                        self.ask_store(f, store, a, key);
                        f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
                        self.key_failure(f, function, lets, "NotFound", a, key);
                        f.op(I::End);
                        f.op(self.import(IMPORT_LEAVE));
                        self.save(f, store, a, lets[*slot]);
                        f.op(I::End);
                    }
                    f.op(I::End);
                }
            }
            // The `Unidentified<...>` in `source` with its identity (SPEC.md
            // §7.34.7); not stored.
            FnStmt::Identify {
                slot,
                source,
                aggregate,
                identity,
            } => {
                let a = self.aggregate_index(aggregate);
                let (k, key_ty) = self.key_of(a);
                let shape = self.aggregates[a].clone();
                let given = f.local(self.rep(&key_ty));
                self.expr(f, function, lets, identity);
                f.set(given);
                self.unless_failed(f, function, lets);
                for slot_k in 0..shape.slots() {
                    if slot_k == shape.field_slot(k) {
                        f.get(given);
                    } else {
                        f.get(lets[*source]);
                        f.op(get(shape.ty, slot_k));
                    }
                }
                f.op(I::StructNew(shape.ty));
                f.set(lets[*slot]);
                f.ops([I::I32Const(0), I::LocalSet(self.stored(*slot))]);
                f.ops([I::I32Const(1), I::LocalSet(self.made(*slot))]);
                // What it was made from became this one.
                f.ops([I::I32Const(0), I::LocalSet(self.made(*source))]);
            }
            FnStmt::Store {
                store,
                op,
                slot,
                aggregate,
                id,
            } => {
                let a = self.aggregate_index(aggregate);
                let shape = self.aggregates[a].clone();
                let s = self.store_number(store);
                let (k, ty) = self.key_of(a);
                match op {
                    // An aggregate is kept by its identity (SPEC.md
                    // §7.33.4).
                    StoreOp::Insert => {
                        let ty = &ty;
                        let k = &k;
                        let key = f.local(self.rep(ty));
                        let found = f.local(ValType::I32);
                        f.get(lets[*slot]);
                        f.op(get(shape.ty, shape.field_slot(*k)));
                        f.set(key);
                        // A stored aggregate is not inserted again.
                        f.ops([I::LocalGet(self.stored(*slot)), I::If(BlockType::Empty)]);
                        self.key_failure(f, function, lets, "AlreadyStored", a, key);
                        f.op(I::End);
                        // Nor one whose identity the store has.
                        self.ask_store(f, store, a, key);
                        f.ops([I::LocalTee(found), I::If(BlockType::Empty)]);
                        f.op(self.import(IMPORT_LEAVE));
                        self.key_failure(f, function, lets, "AlreadyStored", a, key);
                        f.op(I::End);
                        f.ops([I::I32Const(1), I::LocalSet(self.stored(*slot))]);
                        f.ops([I::I32Const(0), I::LocalSet(self.made(*slot))]);
                        f.ops([I::I32Const(s), I::LocalSet(self.store_of(*slot))]);
                        self.save(f, store, a, lets[*slot]);
                    }
                    StoreOp::Get | StoreOp::Exists => {
                        let ty = &ty;
                        let key = f.local(self.rep(ty));
                        let found = f.local(ValType::I32);
                        self.expr(f, function, lets, id.as_ref().expect("an id"));
                        f.set(key);
                        self.unless_failed(f, function, lets);
                        self.ask_store(f, store, a, key);
                        f.op(I::LocalSet(found));
                        if *op == StoreOp::Exists {
                            f.ops([I::LocalGet(found), I::If(BlockType::Empty)]);
                            f.op(self.import(IMPORT_LEAVE));
                            f.ops([I::End, I::LocalGet(found)]);
                            f.set(lets[*slot]);
                        } else {
                            f.ops([I::LocalGet(found), I::I32Eqz, I::If(BlockType::Empty)]);
                            self.key_failure(f, function, lets, "NotFound", a, key);
                            f.op(I::End);
                            f.op(I::Call(self.helper_fn(Helper::ReadAggregate(a))));
                            f.set(lets[*slot]);
                            f.op(self.import(IMPORT_LEAVE));
                            f.ops([I::I32Const(1), I::LocalSet(self.stored(*slot))]);
                            f.ops([I::I32Const(s), I::LocalSet(self.store_of(*slot))]);
                            // What a store gives comes from outside
                            // (SPEC.md §7.37).
                            let ty = Ty::Aggregate(aggregate.clone());
                            let operation = format!("{store}.get");
                            self.check_result(f, function, lets, lets[*slot], &ty, &operation);
                        }
                    }
                    // An `Unidentified<...>` gets the next number of its
                    // type as its identity (SPEC.md §7.34.3).
                    StoreOp::Assign => {
                        let Some(entia_check::run::Expr::Let(source)) = id else {
                            unreachable!("the let of an `Unidentified<...>`");
                        };
                        let number = f.local(ValType::I64);
                        let asked =
                            format!("{aggregate}/{}", self.program.aggregates[a].fields[k].name);
                        self.name_out(f, &asked);
                        f.op(self.store_import(store, StoreImport::Insert));
                        f.op(I::LocalSet(number));
                        for slot_k in 0..shape.slots() {
                            if slot_k == shape.field_slot(k) {
                                f.op(I::LocalGet(number));
                            } else {
                                f.get(lets[*source]);
                                f.op(get(shape.ty, slot_k));
                            }
                        }
                        f.op(I::StructNew(shape.ty));
                        f.set(lets[*slot]);
                        f.ops([I::I32Const(0), I::LocalSet(self.made(*source))]);
                        f.ops([I::I32Const(1), I::LocalSet(self.stored(*slot))]);
                        f.ops([I::I32Const(s), I::LocalSet(self.store_of(*slot))]);
                        self.save(f, store, a, lets[*slot]);
                    }
                    // The aggregate a deletion gave is taken out of the
                    // store by its identity; `NotFound` when the store has
                    // none with it (SPEC.md §7.28.3).
                    StoreOp::Delete => {
                        let key = f.local(self.rep(&ty));
                        let buf = f.local(rf(BUF));
                        f.get(lets[*slot]);
                        f.op(get(shape.ty, shape.field_slot(k)));
                        f.set(key);
                        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
                        self.put_key(f, buf, a, key);
                        f.get(buf);
                        f.op(I::Call(rt::OUT));
                        f.op(self.store_import(store, StoreImport::Delete));
                        f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
                        self.key_failure(f, function, lets, "NotFound", a, key);
                        f.op(I::End);
                        f.ops([I::RefNull(super::heap(shape.ty)), I::LocalSet(lets[*slot])]);
                        f.ops([I::I32Const(0), I::LocalSet(self.stored(*slot))]);
                    }
                    StoreOp::All => {
                        let n = f.local(ValType::I32);
                        let i = f.local(ValType::I32);
                        let array_ty = self.array_of(rf(shape.ty));
                        let array = f.local(rf(array_ty));
                        // A type is asked for with its identity's field
                        // (SPEC.md §7.33.6).
                        let asked =
                            format!("{aggregate}/{}", self.program.aggregates[a].fields[k].name);
                        self.name_out(f, &asked);
                        f.op(self.store_import(store, StoreImport::All));
                        f.ops([
                            I::LocalTee(n),
                            I::ArrayNewDefault(array_ty),
                            I::LocalSet(array),
                            I::I32Const(0),
                            I::LocalSet(i),
                            I::Block(BlockType::Empty),
                            I::Loop(BlockType::Empty),
                            I::LocalGet(i),
                            I::LocalGet(n),
                            I::I32GeU,
                            I::BrIf(1),
                            I::LocalGet(i),
                        ]);
                        f.op(self.import(IMPORT_ITEM));
                        f.get(array);
                        f.op(I::LocalGet(i));
                        f.op(I::Call(self.helper_fn(Helper::ReadAggregate(a))));
                        f.op(I::ArraySet(array_ty));
                        f.op(self.import(IMPORT_LEAVE));
                        f.ops([
                            I::LocalGet(i),
                            I::I32Const(1),
                            I::I32Add,
                            I::LocalSet(i),
                            I::Br(0),
                            I::End,
                            I::End,
                        ]);
                        f.op(self.import(IMPORT_LEAVE));
                        f.get(array);
                        f.set(lets[*slot]);
                        let ty = Ty::List(Box::new(Ty::Aggregate(aggregate.clone())));
                        let operation = format!("{store}.all");
                        self.check_result(f, function, lets, lets[*slot], &ty, &operation);
                    }
                }
            }
            _ => unreachable!("not a statement of SPEC.md §7.28"),
        }
    }

    /// The number of a store among `STORES`.
    fn store_number(&self, store: &str) -> i32 {
        STORES
            .iter()
            .position(|s| *s == store)
            .expect("a store of the standard library") as i32
    }

    /// The local that says whether the aggregate in let `slot` is stored.
    pub(super) fn stored(&self, slot: usize) -> u32 {
        self.stored_flags[slot].expect("a let of an aggregate").0
    }

    /// The local that says whether the aggregate in let `slot` was made in
    /// this command and given to no store (SPEC.md §12.4).
    pub(super) fn made(&self, slot: usize) -> u32 {
        self.made_flags[slot].expect("a let of an aggregate")
    }

    /// The local that says which store holds the aggregate in let `slot`.
    fn store_of(&self, slot: usize) -> u32 {
        self.stored_flags[slot].expect("a let of an aggregate").1
    }

    // ---- reading back (SPEC.md §7.28.7) -----------------------------------

    /// The body of a helper that reads what the cursor is on.
    pub(super) fn read_helper(&mut self, helper: &Helper) -> Fb {
        let mut f = Fb::new(0);
        match helper {
            Helper::Read(ty) => self.read(&mut f, ty),
            Helper::ReadAggregate(a) => {
                // The identity is among the fields (SPEC.md §7.33.6).
                self.read_members(&mut f, true, *a);
                f.op(I::StructNew(self.aggregates[*a].ty));
            }
            Helper::ReadDim(aggregate, owner, d) => {
                let shape = self.shape(*aggregate, *owner);
                let base = shape.dim_base[*d];
                let state = f.local(rf(BYTES));
                self.enter(&mut f, "state");
                f.op(self.import(IMPORT_TEXT));
                f.op(I::Call(self.mem_in_fn()));
                f.set(state);
                f.op(self.import(IMPORT_LEAVE));
                for (s, st) in shape.dims[*d].states.iter().enumerate() {
                    f.get(state);
                    self.text(&mut f, st.name.as_bytes());
                    f.ops([I::Call(rt::BYTES_EQ), I::If(BlockType::Empty)]);
                    for field in &st.fields {
                        self.enter(&mut f, &field.name);
                        f.op(I::Call(self.helper_fn(Helper::Read(field.ty.clone()))));
                        f.op(self.import(IMPORT_LEAVE));
                    }
                    f.ops([I::StructNew(base + 1 + s as u32), I::Return, I::End]);
                }
                // A state the declaration does not have.
                f.op(self.import(IMPORT_BROKEN));
                f.op(I::Unreachable);
            }
            _ => unreachable!("a helper that reads"),
        }
        f
    }

    /// The fields and dimensions of an aggregate or an entity, in order,
    /// each read from its member.
    fn read_members(&mut self, f: &mut Fb, aggregate: bool, owner: usize) {
        let shape = self.shape(aggregate, owner);
        for field in &shape.fields {
            self.enter(f, &field.name);
            f.op(I::Call(self.helper_fn(Helper::Read(field.ty.clone()))));
            f.op(self.import(IMPORT_LEAVE));
        }
        for (d, dim) in shape.dims.iter().enumerate() {
            self.enter(f, &dim.name);
            f.op(I::Call(
                self.helper_fn(Helper::ReadDim(aggregate, owner, d)),
            ));
            f.op(self.import(IMPORT_LEAVE));
        }
    }

    /// Leaves the value of type `ty` the cursor is on.
    fn read(&mut self, f: &mut Fb, ty: &Ty) {
        match ty {
            Ty::Int => f.op(self.import(IMPORT_INT)),
            Ty::Bool => f.op(self.import(IMPORT_BOOL)),
            // A choice is not in an aggregate (SPEC.md §7.29.3).
            Ty::Choice(_) | Ty::Function { .. } => {
                unreachable!("a store holds no choice or function")
            }
            Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => {
                f.op(self.import(IMPORT_TEXT));
                f.op(I::Call(self.mem_in_fn()));
            }
            Ty::Option(inner) => {
                let rep = self.rep(ty);
                f.op(self.import(IMPORT_IS_NULL));
                f.op(I::If(BlockType::Result(rep)));
                f.op(I::RefNull(super::heap_of(rep)));
                f.op(I::Else);
                f.op(I::Call(self.helper_fn(Helper::Read((**inner).clone()))));
                self.wrap(f, inner);
                f.op(I::End);
            }
            Ty::List(element) => {
                let rep = self.rep(element);
                let array_ty = self.array_of(rep);
                let n = f.local(ValType::I32);
                let i = f.local(ValType::I32);
                let array = f.local(rf(array_ty));
                f.op(self.import(IMPORT_COUNT));
                f.ops([
                    I::LocalTee(n),
                    I::ArrayNewDefault(array_ty),
                    I::LocalSet(array),
                    I::I32Const(0),
                    I::LocalSet(i),
                    I::Block(BlockType::Empty),
                    I::Loop(BlockType::Empty),
                    I::LocalGet(i),
                    I::LocalGet(n),
                    I::I32GeU,
                    I::BrIf(1),
                    I::LocalGet(i),
                ]);
                f.op(self.import(IMPORT_ITEM));
                f.get(array);
                f.op(I::LocalGet(i));
                f.op(I::Call(self.helper_fn(Helper::Read((**element).clone()))));
                f.op(I::ArraySet(array_ty));
                f.op(self.import(IMPORT_LEAVE));
                f.ops([
                    I::LocalGet(i),
                    I::I32Const(1),
                    I::I32Add,
                    I::LocalSet(i),
                    I::Br(0),
                    I::End,
                    I::End,
                ]);
                f.get(array);
            }
            Ty::ValueRef(name) => {
                let index = self.value_index(name);
                let fields = self.program.values[index].fields.clone();
                for field in &fields {
                    self.enter(f, &field.name);
                    f.op(I::Call(self.helper_fn(Helper::Read(field.ty.clone()))));
                    f.op(self.import(IMPORT_LEAVE));
                }
                f.op(I::StructNew(self.values[index]));
            }
            Ty::EntityRef(name) => {
                let index = self.entity_index(name);
                self.read_members(f, false, index);
                f.op(I::StructNew(self.entities[index].ty));
            }
            Ty::Aggregate(_) | Ty::Unidentified(_) | Ty::Refined { .. } | Ty::Identity { .. } => {
                unreachable!("not a field of an aggregate: {ty:?}")
            }
        }
    }
}

/// The stores a body calls, in the order of `STORES`.
pub(super) fn stores_in(body: &[FnStmt]) -> Vec<String> {
    fn walk(body: &[FnStmt], out: &mut Vec<String>) {
        for statement in body {
            match statement {
                FnStmt::Store { store, .. } => out.push(store.clone()),
                FnStmt::If {
                    then, otherwise, ..
                } => {
                    walk(then, out);
                    walk(otherwise, out);
                }
                FnStmt::For { body, .. } | FnStmt::Repeat { body } => walk(body, out),
                _ => {}
            }
        }
    }
    let mut found = Vec::new();
    walk(body, &mut found);
    STORES
        .iter()
        .filter(|s| found.iter().any(|f| f == *s))
        .map(|s| s.to_string())
        .collect()
}
