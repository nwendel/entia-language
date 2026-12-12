//! Aggregates and stores in a command with effects (SPEC.md §7.28): the
//! constructors and actions a command calls, the operations of `FileDb` and
//! `MemoryDb`, reading an aggregate back through the host's cursor, and
//! `for each` over a list.

use super::{
    BUF, BYTES, Fb, Gen, Helper, IMPORT_BOOL, IMPORT_BROKEN, IMPORT_COUNT, IMPORT_ENTER, IMPORT_ID,
    IMPORT_INT, IMPORT_IS_NULL, IMPORT_ITEM, IMPORT_LEAVE, IMPORT_REFERENCE, IMPORT_TEXT,
    STORE_IMPORTS, get, nullable, rf,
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
        self.import(STORE_IMPORTS + 4 * s + which as usize)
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

    /// `"Order/7"` into the buffer in local `buf`, for the id on the stack.
    pub(super) fn put_id(&mut self, f: &mut Fb, buf: u32, aggregate: &str, quoted: bool) {
        let id = f.local(ValType::I64);
        f.op(I::LocalSet(id));
        let quote = if quoted { "\"" } else { "" };
        self.put(f, buf, &format!("{quote}{aggregate}/"));
        f.get(buf);
        f.ops([I::LocalGet(id), I::Call(rt::PUT_I64)]);
        if quoted {
            self.put(f, buf, "\"");
        }
    }

    /// A failure of a store with the id on the stack: `NotFound`,
    /// `AlreadyStored` (SPEC.md §7.28.3).
    fn id_failure(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        name: &str,
        aggregate: &str,
    ) {
        let buf = f.local(rf(BUF));
        let id = f.local(ValType::I64);
        f.op(I::LocalSet(id));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        self.put(f, buf, &format!("\"name\":\"{name}\",\"fields\":{{\"id\":"));
        f.op(I::LocalGet(id));
        self.put_id(f, buf, aggregate, true);
        self.put(f, buf, "}");
        self.store_failure(f, function, lets, buf);
    }

    /// The type of the identity an aggregate declares (SPEC.md §7.33.1),
    /// with the field's index; `None` when a store gives its id.
    fn key_of(&self, a: usize) -> Option<(usize, Ty)> {
        let declared = &self.program.aggregates[a];
        declared.key.map(|k| (k, declared.fields[k].ty.clone()))
    }

    /// What a store is asked for (SPEC.md §7.33.6) into the buffer in local
    /// `buf`: `Order/number/` and the identity in local `key` as JSON.
    fn put_key(&mut self, f: &mut Fb, buf: u32, a: usize, key: u32) {
        let (k, ty) = self.key_of(a).expect("a declared identity");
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
        let (_, ty) = self.key_of(a).expect("a declared identity");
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
        let helper = match self.key_of(a) {
            Some(_) => Helper::JsonKept(a),
            None => Helper::JsonAggregate(a),
        };
        f.op(I::Call(self.helper_fn(helper)));
        f.get(buf);
        f.op(I::Call(rt::OUT));
        f.op(self.store_import(store, StoreImport::Save));
    }

    /// The statements of SPEC.md §7.28 in the body of a command with
    /// effects.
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
            } => {
                let a = self.aggregate_index(aggregate);
                let declared = &self.program.aggregates[a];
                let named =
                    |list: &[entia_check::run::Create]| list.iter().position(|c| c.name == *create);
                // One that makes the aggregate, or an `Unidentified<...>`
                // (SPEC.md §7.34.2).
                let made = match named(&declared.creates) {
                    Some(k) => self.creates[a][k],
                    None => {
                        let k = named(&declared.drafts).expect("a constructor of the aggregate");
                        self.drafts[a][k]
                    }
                };
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                f.op(I::Call(made));
                f.set(lets[*slot]);
                self.unless_failed(f, function, lets);
                f.ops([I::I32Const(0), I::LocalSet(self.stored(*slot))]);
            }
            FnStmt::Act {
                slot,
                aggregate,
                action,
                args,
            } => {
                let a = self.aggregate_index(aggregate);
                let k = self.program.aggregates[a]
                    .actions
                    .iter()
                    .position(|c| c.name == *action)
                    .expect("a public action of the aggregate");
                let ty = self.aggregates[a].ty;
                let result = f.local(nullable(rf(ty)));
                f.get(lets[*slot]);
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                f.ops([I::Call(self.actions[a][k]), I::LocalSet(result)]);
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
                // A stored aggregate goes to its store (SPEC.md §7.28.3).
                let stores = self.command_stores.clone();
                if !stores.is_empty() {
                    f.ops([I::LocalGet(self.stored(*slot)), I::If(BlockType::Empty)]);
                    for store in &stores {
                        let s = self.store_number(store);
                        f.ops([
                            I::LocalGet(self.store_of(*slot)),
                            I::I32Const(s),
                            I::I32Eq,
                            I::If(BlockType::Empty),
                        ]);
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
                let (k, key_ty) = self.key_of(a).expect("a generated identity");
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
                let keyed = self.key_of(a);
                match op {
                    // An aggregate that declares its identity is kept by
                    // it (SPEC.md §7.33.4).
                    StoreOp::Insert if let Some((k, ty)) = &keyed => {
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
                        f.ops([I::I32Const(s), I::LocalSet(self.store_of(*slot))]);
                        self.save(f, store, a, lets[*slot]);
                    }
                    StoreOp::Get | StoreOp::Exists if let Some((_, ty)) = &keyed => {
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
                        let (k, _) = keyed.clone().expect("a generated identity");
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
                        f.ops([I::I32Const(1), I::LocalSet(self.stored(*slot))]);
                        f.ops([I::I32Const(s), I::LocalSet(self.store_of(*slot))]);
                        self.save(f, store, a, lets[*slot]);
                    }
                    StoreOp::Insert => {
                        // A stored aggregate is not inserted again.
                        f.ops([I::LocalGet(self.stored(*slot)), I::If(BlockType::Empty)]);
                        f.get(lets[*slot]);
                        f.op(get(shape.ty, 0));
                        self.id_failure(f, function, lets, "AlreadyStored", aggregate);
                        f.op(I::End);
                        let number = f.local(ValType::I64);
                        self.name_out(f, aggregate);
                        f.op(self.store_import(store, StoreImport::Insert));
                        f.op(I::LocalSet(number));
                        // The aggregate with its id.
                        f.op(I::LocalGet(number));
                        for k in 1..shape.slots() {
                            f.get(lets[*slot]);
                            f.op(get(shape.ty, k));
                        }
                        f.op(I::StructNew(shape.ty));
                        f.set(lets[*slot]);
                        f.ops([I::I32Const(1), I::LocalSet(self.stored(*slot))]);
                        f.ops([I::I32Const(s), I::LocalSet(self.store_of(*slot))]);
                        self.save(f, store, a, lets[*slot]);
                    }
                    StoreOp::Get | StoreOp::Exists => {
                        let number = f.local(ValType::I64);
                        let buf = f.local(rf(BUF));
                        let found = f.local(ValType::I32);
                        self.expr(f, function, lets, id.as_ref().expect("an id"));
                        f.op(I::LocalSet(number));
                        self.unless_failed(f, function, lets);
                        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
                        f.op(I::LocalGet(number));
                        self.put_id(f, buf, aggregate, false);
                        f.get(buf);
                        f.op(I::Call(rt::OUT));
                        f.op(self.store_import(store, StoreImport::Get));
                        f.op(I::LocalSet(found));
                        if *op == StoreOp::Exists {
                            f.ops([I::LocalGet(found), I::If(BlockType::Empty)]);
                            f.op(self.import(IMPORT_LEAVE));
                            f.ops([I::End, I::LocalGet(found)]);
                            f.set(lets[*slot]);
                        } else {
                            f.ops([I::LocalGet(found), I::I32Eqz, I::If(BlockType::Empty)]);
                            f.op(I::LocalGet(number));
                            self.id_failure(f, function, lets, "NotFound", aggregate);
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
                    StoreOp::All => {
                        let n = f.local(ValType::I32);
                        let i = f.local(ValType::I32);
                        let array_ty = self.array_of(rf(shape.ty));
                        let array = f.local(rf(array_ty));
                        // A type that declares its identity is asked for
                        // with the field (SPEC.md §7.33.6).
                        let asked = match &keyed {
                            Some((k, _)) => format!(
                                "{aggregate}/{}",
                                self.program.aggregates[a].fields[*k].name
                            ),
                            None => aggregate.clone(),
                        };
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
            FnStmt::ForList {
                slot, list, body, ..
            } => {
                let Ty::List(element) = self.expr_ty(function, list) else {
                    unreachable!("`for each` over a list");
                };
                let rep = self.rep(&Ty::List(element.clone()));
                let array = f.local(rep);
                let n = f.local(ValType::I32);
                let i = f.local(ValType::I32);
                self.expr(f, function, lets, list);
                f.set(array);
                self.unless_failed(f, function, lets);
                f.get(array);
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
                f.get(array);
                f.op(I::LocalGet(i));
                self.element(f, &element);
                f.set(lets[*slot]);
                self.statements(f, function, lets, body);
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
    fn stored(&self, slot: usize) -> u32 {
        self.stored_flags[slot].expect("a let of an aggregate").0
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
                // The id a store gave; an aggregate that declares its
                // identity has it among its fields (SPEC.md §7.33.6).
                match self.key_of(*a) {
                    Some(_) => f.op(I::I64Const(0)),
                    None => f.op(self.import(IMPORT_ID)),
                }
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
            Ty::Choice(_) => unreachable!("a store holds no choice"),
            Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => {
                f.op(self.import(IMPORT_TEXT));
                f.op(I::Call(self.mem_in_fn()));
            }
            Ty::AggregateRef(name) => {
                self.name_out(f, name);
                f.op(self.import(IMPORT_REFERENCE));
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

    /// Reads the text in local `line` as the id of an aggregate (SPEC.md
    /// §7.28.7): `Order/` and a number from 1 on, without a sign or a
    /// leading zero. Leaves the number and whether it was one.
    pub(super) fn parse_id(&mut self, f: &mut Fb, line: u32, aggregate: &str) {
        let prefix = format!("{aggregate}/");
        let p = prefix.len() as i32;
        let rest = f.local(rf(BYTES));
        let n = f.local(ValType::I32);
        let ok = f.local(ValType::I32);
        let value = f.local(ValType::I64);
        f.get(line);
        f.ops([I::ArrayLen, I::LocalSet(n)]);
        f.ops([
            I::I64Const(0),
            I::LocalSet(value),
            I::I32Const(0),
            I::LocalSet(ok),
        ]);
        // Longer than the prefix, which it starts with.
        f.ops([
            I::LocalGet(n),
            I::I32Const(p),
            I::I32GtU,
            I::If(BlockType::Empty),
        ]);
        f.get(line);
        f.op(I::I32Const(p));
        self.text(f, prefix.as_bytes());
        f.ops([
            I::I32Const(p),
            I::Call(rt::PREFIX_EQ),
            I::If(BlockType::Empty),
        ]);
        // The first digit is 1 to 9.
        f.get(line);
        f.ops([
            I::I32Const(p),
            I::ArrayGetU(BYTES),
            I::I32Const(49),
            I::I32Sub,
            I::I32Const(9),
            I::I32LtU,
            I::If(BlockType::Empty),
            I::LocalGet(n),
            I::I32Const(p),
            I::I32Sub,
            I::ArrayNewDefault(BYTES),
            I::LocalSet(rest),
        ]);
        f.get(rest);
        f.op(I::I32Const(0));
        f.get(line);
        f.ops([
            I::I32Const(p),
            I::LocalGet(n),
            I::I32Const(p),
            I::I32Sub,
            I::ArrayCopy {
                array_type_index_dst: BYTES,
                array_type_index_src: BYTES,
            },
        ]);
        f.get(rest);
        f.ops([
            I::Call(self.parse_int_fn()),
            I::LocalSet(ok),
            I::LocalSet(value),
            I::End,
            I::End,
            I::End,
            I::LocalGet(value),
            I::LocalGet(ok),
        ]);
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
                FnStmt::For { body, .. } | FnStmt::ForList { body, .. } => walk(body, out),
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
